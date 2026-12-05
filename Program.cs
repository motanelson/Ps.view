// PS2HTML - PostScript Level 2 subset to HTML5/SVG
// Usage: PS2HTML input.ps output.html
// Comments and identifiers are in English.

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.RegularExpressions;


internal sealed class PsException : Exception
{
    public PsException(string message) : base(message) { }
}

internal sealed class Token
{
    public string Type;
    public object Value;
    public int Line;
    public Token(string type, object value, int line)
    {
        Type = type;
        Value = value;
        Line = line;
    }
}

internal sealed class Point
{
    public double X, Y;
    public Point(double x, double y) { X = x; Y = y; }
}

internal sealed class Segment
{
    public string Command;
    public List<Point> Points;
    public Segment(string command, params Point[] points)
    {
        Command = command;
        Points = points.ToList();
    }
}

internal sealed class FontInfo
{
    public string Family = "Helvetica, Arial, sans-serif";
    public string Weight = "normal";
    public string Style = "normal";
    public double Size = 1;
}

internal sealed class GraphicsState
{
    public double[] Matrix = new double[] { 1, 0, 0, 1, 0, 0 };
    public string Color = "#000000";
    public double LineWidth = 1;
    public string LineCap = "butt", LineJoin = "miter";
    public double MiterLimit = 10, DashOffset = 0;
    public List<double> Dash = new List<double>();
    public string FontFamily = "Helvetica, Arial, sans-serif";
    public string FontWeight = "normal", FontStyle = "normal";
    public double FontSize = 12;
    public List<Segment> Path = new List<Segment>();
    public Point Current, Subpath;

    public GraphicsState Copy()
    {
        var g = (GraphicsState)MemberwiseClone();
        g.Matrix = (double[])Matrix.Clone();
        g.Dash = new List<double>(Dash);
        g.Path = Path.Select(s => new Segment(s.Command,
            s.Points.Select(p => new Point(p.X, p.Y)).ToArray())).ToList();
        g.Current = Current == null ? null : new Point(Current.X, Current.Y);
        g.Subpath = Subpath == null ? null : new Point(Subpath.X, Subpath.Y);
        return g;
    }
}

internal sealed class ConversionResult
{
    public string Html;
    public int Width, Height, Elements;
    public List<string> Logs;
}

internal sealed class PostScriptConverter
{
    private const int MaxOperations = 250000;
    private readonly List<object> stack = new List<object>();
    private readonly List<Dictionary<string, object>> dictionaries =
        new List<Dictionary<string, object>>();
    private readonly List<GraphicsState> graphicsStack = new List<GraphicsState>();
    private readonly List<string> svg = new List<string>();
    private readonly List<string> logs = new List<string>();
    private GraphicsState gs;
    private int width = 600, height = 600, llx, lly, operations;
    private static readonly CultureInfo Inv = CultureInfo.InvariantCulture;
    
    private static string F(double n)
    {
        if (double.IsNaN(n) || double.IsInfinity(n)) return "0";
        return Math.Round(n, 3).ToString("0.###", Inv);
    }

    private static string Xml(string s)
    {
        return s.Replace("&", "&amp;").Replace("<", "&lt;")
                .Replace(">", "&gt;").Replace("\"", "&quot;");
    }

    private static double Number(object o)
    {
        if (o is double) return (double)o;
        if (o is int) return (int)o;
        throw new PsException("Expected number");
    }

    private object Pop()
    {
        if (stack.Count == 0) throw new PsException("Stack underflow");
        object v = stack[stack.Count - 1];
        stack.RemoveAt(stack.Count - 1);
        return v;
    }

    private double PopNumber() { return Number(Pop()); }

    private Point Transform(double x, double y)
    {
        double[] m = gs.Matrix;
        return new Point(x * m[0] + y * m[2] + m[4],
                         x * m[1] + y * m[3] + m[5]);
    }

    private static double[] Multiply(double[] a, double[] b)
    {
        return new double[] {
            a[0]*b[0]+a[1]*b[2], a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2], a[2]*b[1]+a[3]*b[3],
            a[4]*b[0]+a[5]*b[2]+b[4], a[4]*b[1]+a[5]*b[3]+b[5]
        };
    }

    private static string Rgb(double r, double g, double b)
    {
        Func<double, int> c = x => Math.Max(0, Math.Min(255, (int)Math.Round(x * 255)));
        return "#" + c(r).ToString("x2") + c(g).ToString("x2") + c(b).ToString("x2");
    }

    private static double[] Hsb(double h, double s, double v)
    {
        h = ((h % 1) + 1) % 1;
        s = Math.Max(0, Math.Min(1, s));
        v = Math.Max(0, Math.Min(1, v));
        double z = h * 6, f = z - Math.Floor(z);
        int i = (int)Math.Floor(z) % 6;
        double p = v * (1 - s), q = v * (1 - f * s), t = v * (1 - (1 - f) * s);
        switch (i)
        {
            case 0: return new[] { v, t, p };
            case 1: return new[] { q, v, p };
            case 2: return new[] { p, v, t };
            case 3: return new[] { p, q, v };
            case 4: return new[] { t, p, v };
            default: return new[] { v, p, q };
        }
    }

    private static string PathData(List<Segment> path, int pageHeight)
    {
        var b = new StringBuilder();
        foreach (Segment s in path)
        {
            if (s.Command == "Z") { b.Append(" Z"); continue; }
            b.Append(" ").Append(s.Command).Append(" ");
            for (int i = 0; i < s.Points.Count; i++)
            {
                if (i > 0) b.Append(" ");
                b.Append(F(s.Points[i].X)).Append(" ").Append(F(pageHeight - s.Points[i].Y));
                if (s.Command == "C" && i < 2) b.Append(",");
            }
        }
        return b.ToString().Trim();
    }

    private static List<Token> Tokenize(string source)
    {
        var raw = new List<Token>();
        int i = 0, line = 1;
        while (i < source.Length)
        {
            char ch = source[i];
            if (char.IsWhiteSpace(ch))
            {
                if (ch == '\n') line++;
                i++; continue;
            }
            if (ch == '%')
            {
                while (i < source.Length && source[i] != '\n' && source[i] != '\r') i++;
                continue;
            }
            if (ch == '(')
            {
                i++; int depth = 1; var b = new StringBuilder();
                while (i < source.Length && depth > 0)
                {
                    char c = source[i++];
                    if (c == '\\' && i < source.Length)
                    {
                        char e = source[i++];
                        if (e == 'n') b.Append('\n');
                        else if (e == 'r') b.Append('\r');
                        else if (e == 't') b.Append('\t');
                        else if (e >= '0' && e <= '7')
                        {
                            string oct = e.ToString();
                            for (int k = 0; k < 2 && i < source.Length && source[i] >= '0' && source[i] <= '7'; k++)
                                oct += source[i++];
                            b.Append((char)System.Convert.ToInt32(oct, 8));
                        }
                        else b.Append(e);
                    }
                    else if (c == '(') { depth++; b.Append(c); }
                    else if (c == ')') { depth--; if (depth > 0) b.Append(c); }
                    else { if (c == '\n') line++; b.Append(c); }
                }
                raw.Add(new Token("string", b.ToString(), line)); continue;
            }
            if (ch == '<' && i + 1 < source.Length && source[i + 1] == '<')
            {
                raw.Add(new Token("mark", "<<", line)); i += 2; continue;
            }
            if (ch == '>')
            {
                if (i + 1 < source.Length && source[i + 1] == '>') { raw.Add(new Token("name", ">>", line)); i += 2; continue; }
            }
            if (ch == '<')
            {
                i++; var hex = new StringBuilder();
                while (i < source.Length && source[i] != '>')
                {
                    if (!char.IsWhiteSpace(source[i])) hex.Append(source[i]);
                    if (source[i] == '\n') line++;
                    i++;
                }
                if (i < source.Length) i++;
                if (hex.Length % 2 == 1) hex.Append('0');
                var bytes = new List<byte>();
                for (int h = 0; h + 1 < hex.Length; h += 2)
                {
                    byte v;
                    if (byte.TryParse(hex.ToString(h, 2), NumberStyles.HexNumber, Inv, out v)) bytes.Add(v);
                    else bytes.Add(0);
                }
                raw.Add(new Token("string", Encoding.Latin1.GetString(bytes.ToArray()), line)); continue;
            }
            if ("{}[]".IndexOf(ch) >= 0)
            {
                raw.Add(new Token("delimiter", ch.ToString(), line)); i++; continue;
            }
            if (ch == '/')
            {
                i++; int start = i;
                while (i < source.Length && !char.IsWhiteSpace(source[i]) &&
                    "()<>[]{}/%".IndexOf(source[i]) < 0) i++;
                raw.Add(new Token("literalName", source.Substring(start, i - start), line)); continue;
            }
            int begin = i;
            while (i < source.Length && !char.IsWhiteSpace(source[i]) &&
                "()<>[]{}/%".IndexOf(source[i]) < 0) i++;
            if (i == begin) { i++; continue; }
            string word = source.Substring(begin, i - begin);
            double number;
            if (double.TryParse(word, NumberStyles.Float, Inv, out number))
                raw.Add(new Token("number", number, line));
            else if (Regex.IsMatch(word, @"^\d+#[0-9a-zA-Z]+$"))
            {
                string[] p = word.Split('#');
                int radix = int.Parse(p[0], Inv);
                raw.Add(new Token("number", (double)System.Convert.ToInt64(p[1], radix), line));
            }
            else if (word == "true" || word == "false")
                raw.Add(new Token("boolean", word == "true", line));
            else if (word == "null") raw.Add(new Token("null", null, line));
            else raw.Add(new Token("name", word, line));
        }

        int index = 0;
        List<Token> Parse(bool stop)
        {
            var list = new List<Token>();
            while (index < raw.Count)
            {
                Token t = raw[index++];
                if (t.Type == "delimiter" && (string)t.Value == "{")
                    list.Add(new Token("procedure", Parse(true), t.Line));
                else if (t.Type == "delimiter" && (string)t.Value == "}")
                {
                    if (!stop) throw new PsException("Unexpected '}' on line " + t.Line);
                    return list;
                }
                else list.Add(t);
            }
            if (stop) throw new PsException("Unclosed procedure '{'");
            return list;
        }
        return Parse(false);
    }

    private object Lookup(string name)
    {
        for (int i = dictionaries.Count - 1; i >= 0; i--)
            if (dictionaries[i].ContainsKey(name)) return dictionaries[i][name];
        return null;
    }

    private void AddPath(string command, params Point[] points)
    {
        gs.Path.Add(new Segment(command, points));
    }

    private void Arc(double cx, double cy, double r, double a1d, double a2d, bool ccw)
    {
        double a1 = a1d * Math.PI / 180, a2 = a2d * Math.PI / 180;
        if (ccw) { while (a2 < a1) a2 += 2 * Math.PI; if (a2d - a1d >= 360) a2 = a1 + 2 * Math.PI; }
        else { while (a2 > a1) a2 -= 2 * Math.PI; if (a1d - a2d >= 360) a2 = a1 - 2 * Math.PI; }
        double sweep = a2 - a1;
        int count = Math.Max(1, (int)Math.Ceiling(Math.Abs(sweep) / (Math.PI / 2)));
        double step = sweep / count;
        Point start = Transform(cx + r * Math.Cos(a1), cy + r * Math.Sin(a1));
        if (gs.Current == null) { AddPath("M", start); gs.Subpath = start; }
        else AddPath("L", start);
        for (int s = 0; s < count; s++)
        {
            double t1 = a1 + s * step, t2 = t1 + step, alpha = 4.0 / 3.0 * Math.Tan((t2 - t1) / 4);
            double x1 = cx + r * Math.Cos(t1), y1 = cy + r * Math.Sin(t1);
            double x4 = cx + r * Math.Cos(t2), y4 = cy + r * Math.Sin(t2);
            Point p2 = Transform(x1 - alpha * r * Math.Sin(t1), y1 + alpha * r * Math.Cos(t1));
            Point p3 = Transform(x4 + alpha * r * Math.Sin(t2), y4 - alpha * r * Math.Cos(t2));
            Point p4 = Transform(x4, y4);
            AddPath("C", p2, p3, p4); gs.Current = p4;
        }
    }

    private double EffectiveWidth()
    {
        double[] m = gs.Matrix;
        double sx = Math.Sqrt(m[0] * m[0] + m[1] * m[1]);
        double sy = Math.Sqrt(m[2] * m[2] + m[3] * m[3]);
        return gs.LineWidth * ((sx + sy) / 2 == 0 ? 1 : (sx + sy) / 2);
    }

    private string DashAttribute()
    {
        return gs.Dash.Count == 0 ? "" :
            " stroke-dasharray=\"" + string.Join(" ", gs.Dash.Select(F)) +
            "\" stroke-dashoffset=\"" + F(gs.DashOffset) + "\"";
    }

    private void Paint(string mode)
    {
        if (gs.Path.Count == 0) return;
        string d = PathData(gs.Path, height);
        if (mode == "stroke")
            svg.Add("<path d=\"" + d + "\" fill=\"none\" stroke=\"" + gs.Color +
                "\" stroke-width=\"" + F(EffectiveWidth()) + "\" stroke-linecap=\"" +
                gs.LineCap + "\" stroke-linejoin=\"" + gs.LineJoin +
                "\" stroke-miterlimit=\"" + F(gs.MiterLimit) + "\"" + DashAttribute() + " />");
        else
            svg.Add("<path d=\"" + d + "\" fill=\"" + gs.Color + "\"" +
                (mode == "eofill" ? " fill-rule=\"evenodd\"" : "") + " stroke=\"none\" />");
        gs.Path.Clear(); gs.Current = null; gs.Subpath = null;
    }

    private void Rectangle(double x, double y, double w, double h, bool fill)
    {
        Point p1 = Transform(x, y), p2 = Transform(x + w, y), p3 = Transform(x + w, y + h), p4 = Transform(x, y + h);
        string d = "M " + F(p1.X) + " " + F(height - p1.Y) + " L " + F(p2.X) + " " + F(height - p2.Y) +
            " L " + F(p3.X) + " " + F(height - p3.Y) + " L " + F(p4.X) + " " + F(height - p4.Y) + " Z";
        if (fill) svg.Add("<path d=\"" + d + "\" fill=\"" + gs.Color + "\" stroke=\"none\" />");
        else svg.Add("<path d=\"" + d + "\" fill=\"none\" stroke=\"" + gs.Color +
            "\" stroke-width=\"" + F(EffectiveWidth()) + "\" stroke-linejoin=\"" + gs.LineJoin + "\"" + DashAttribute() + " />");
    }

    private void ExecuteProcedure(object obj)
    {
        List<Token> proc = obj as List<Token>;
        if (proc == null) { stack.Add(obj); return; }
        foreach (Token t in proc) ExecuteToken(t);
    }

    private void ExecuteToken(Token t)
    {
        if (++operations > MaxOperations) throw new PsException("Execution limit exceeded (possible infinite loop)");
        if (t.Type == "number" || t.Type == "string" || t.Type == "boolean" ||
            t.Type == "null" || t.Type == "literalName")
        { stack.Add(t.Value); return; }
        if (t.Type == "procedure") { stack.Add(t.Value); return; }
        if (t.Type == "delimiter")
        {
            string d = (string)t.Value;
            if (d == "[") stack.Add("§PS_MARK§");
            else if (d == "]")
            {
                var a = new List<object>();
                while (stack.Count > 0)
                {
                    object v = Pop();
                    if (v is string && (string)v == "§PS_MARK§") { a.Reverse(); stack.Add(a); return; }
                    a.Add(v);
                }
                throw new PsException("Unmatched ']'");
            }
            return;
        }
        if (t.Type != "name") return;
        string n = (string)t.Value;
        object user = Lookup(n);
        if (user != null) { ExecuteProcedure(user); return; }
        ExecuteOperator(n, t.Line);
    }

    private void ExecuteOperator(string n, int line)
    {
        double a, b, c, d;
        switch (n)
        {
            case "dup": if (stack.Count < 1) throw new PsException("dup: stack underflow"); stack.Add(stack[stack.Count - 1]); return;
            case "exch": b = PopNumber(); a = PopNumber(); stack.Add(b); stack.Add(a); return;
            case "pop": Pop(); return;
            case "clear": stack.Clear(); return;
            case "count": stack.Add((double)stack.Count); return;
            case "copy":
                int cp = (int)PopNumber(); if (cp < 0 || stack.Count < cp) throw new PsException("copy: invalid count");
                stack.AddRange(stack.Skip(stack.Count - cp).ToList()); return;
            case "index":
                int ix = (int)PopNumber(); if (ix < 0 || ix >= stack.Count) throw new PsException("index: out of range");
                stack.Add(stack[stack.Count - 1 - ix]); return;
            case "roll":
                int j = (int)PopNumber(), count = (int)PopNumber();
                if (count < 0 || stack.Count < count) throw new PsException("roll: out of range");
                if (count > 0)
                {
                    int start = stack.Count - count, shift = ((j % count) + count) % count;
                    var part = stack.Skip(start).ToList(); stack.RemoveRange(start, count);
                    stack.AddRange(part.Skip(count - shift).Concat(part.Take(count - shift)));
                }
                return;
            case "add": b = PopNumber(); a = PopNumber(); stack.Add(a + b); return;
            case "sub": b = PopNumber(); a = PopNumber(); stack.Add(a - b); return;
            case "mul": b = PopNumber(); a = PopNumber(); stack.Add(a * b); return;
            case "div": b = PopNumber(); a = PopNumber(); if (b == 0) throw new PsException("Division by zero"); stack.Add(a / b); return;
            case "idiv": b = PopNumber(); a = PopNumber(); if (b == 0) throw new PsException("Division by zero"); stack.Add((double)(int)(a / b)); return;
            case "mod": b = PopNumber(); a = PopNumber(); stack.Add(a % b); return;
            case "neg": stack.Add(-PopNumber()); return;
            case "abs": stack.Add(Math.Abs(PopNumber())); return;
            case "sqrt": stack.Add(Math.Sqrt(PopNumber())); return;
            case "sin": stack.Add(Math.Sin(PopNumber() * Math.PI / 180)); return;
            case "cos": stack.Add(Math.Cos(PopNumber() * Math.PI / 180)); return;
            case "atan": b = PopNumber(); a = PopNumber(); c = Math.Atan2(a, b) * 180 / Math.PI; if (c < 0) c += 360; stack.Add(c); return;
            case "floor": stack.Add(Math.Floor(PopNumber())); return;
            case "ceiling": stack.Add(Math.Ceiling(PopNumber())); return;
            case "round": stack.Add(Math.Floor(PopNumber() + 0.5)); return;
            case "truncate": stack.Add(Math.Truncate(PopNumber())); return;
            case "ln": stack.Add(Math.Log(PopNumber())); return;
            case "exp": b = PopNumber(); a = PopNumber(); stack.Add(Math.Pow(a, b)); return;
            case "rand": stack.Add((double)new Random().Next()); return;
            case "eq": b = NumberOrZero(Pop()); a = NumberOrZero(Pop()); stack.Add(a == b); return;
            case "ne": b = NumberOrZero(Pop()); a = NumberOrZero(Pop()); stack.Add(a != b); return;
            case "lt": b = PopNumber(); a = PopNumber(); stack.Add(a < b); return;
            case "le": b = PopNumber(); a = PopNumber(); stack.Add(a <= b); return;
            case "gt": b = PopNumber(); a = PopNumber(); stack.Add(a > b); return;
            case "ge": b = PopNumber(); a = PopNumber(); stack.Add(a >= b); return;
            case "and": b = PopNumber(); a = PopNumber(); stack.Add((double)((int)a & (int)b)); return;
            case "or": b = PopNumber(); a = PopNumber(); stack.Add((double)((int)a | (int)b)); return;
            case "not": stack.Add((double)~(int)PopNumber()); return;
            case "def": object value = Pop(), key = Pop(); dictionaries[dictionaries.Count - 1][System.Convert.ToString(key, Inv)] = value; return;
            case "dict": PopNumber(); stack.Add(new Dictionary<string, object>()); return;
            case "begin": var dict = Pop() as Dictionary<string, object>; if (dict == null) throw new PsException("begin: expected dictionary"); dictionaries.Add(dict); return;
            case "end": if (dictionaries.Count <= 1) throw new PsException("end: dictionary stack underflow"); dictionaries.RemoveAt(dictionaries.Count - 1); return;
            case "length": object lv = Pop(); stack.Add(lv is string ? (double)((string)lv).Length : lv is List<object> ? (double)((List<object>)lv).Count : 0.0); return;
            case "if": object ip = Pop(); object cond = Pop(); if (ToBool(cond)) ExecuteProcedure(ip); return;
            case "ifelse": object fp = Pop(), tp = Pop(), co = Pop(); ExecuteProcedure(ToBool(co) ? tp : fp); return;
            case "repeat":
                object rp = Pop(); int reps = (int)PopNumber();
                for (int kk = 0; kk < reps; kk++) ExecuteProcedure(rp); return;
            case "for":
                object proc = Pop(); double limit = PopNumber(), inc = PopNumber(), init = PopNumber();
                if (inc == 0) throw new PsException("for: increment cannot be 0");
                for (double v = init; inc > 0 ? v <= limit + 1e-9 : v >= limit - 1e-9; v += inc) { stack.Add(v); ExecuteProcedure(proc); }
                return;
            case "loop": throw new PsException("loop requires exit; use bounded 'for' or 'repeat' in this converter");
            case "exit": throw new PsException("exit outside supported loop");
            case "gsave": graphicsStack.Add(gs.Copy()); return;
            case "grestore": if (graphicsStack.Count > 0) { gs = graphicsStack[graphicsStack.Count - 1]; graphicsStack.RemoveAt(graphicsStack.Count - 1); } return;
            case "setrgbcolor": b = PopNumber(); a = PopNumber(); c = PopNumber(); gs.Color = Rgb(c, a, b); return;
            case "setgray": a = PopNumber(); gs.Color = Rgb(a, a, a); return;
            case "setcmykcolor": double k = PopNumber(), y = PopNumber(), m = PopNumber(), cyan = PopNumber(); gs.Color = Rgb((1 - cyan) * (1 - k), (1 - m) * (1 - k), (1 - y) * (1 - k)); return;
            case "sethsbcolor": b = PopNumber(); a = PopNumber(); c = PopNumber(); double[] rgb = Hsb(c, a, b); gs.Color = Rgb(rgb[0], rgb[1], rgb[2]); return;
            case "setlinewidth": gs.LineWidth = Math.Max(0.1, PopNumber()); return;
            case "setlinecap": a = PopNumber(); gs.LineCap = a == 1 ? "round" : a == 2 ? "square" : "butt"; return;
            case "setlinejoin": a = PopNumber(); gs.LineJoin = a == 1 ? "round" : a == 2 ? "bevel" : "miter"; return;
            case "setmiterlimit": gs.MiterLimit = Math.Max(1, PopNumber()); return;
            case "setdash": gs.DashOffset = PopNumber(); var dash = Pop() as List<object>; gs.Dash = dash == null ? new List<double>() : dash.Select(Number).ToList(); return;
            case "translate": b = PopNumber(); a = PopNumber(); gs.Matrix = Multiply(new[] { 1.0, 0, 0, 1, a, b }, gs.Matrix); return;
            case "scale": b = PopNumber(); a = PopNumber(); gs.Matrix = Multiply(new[] { a, 0, 0, b, 0, 0 }, gs.Matrix); return;
            case "rotate": a = PopNumber() * Math.PI / 180; gs.Matrix = Multiply(new[] { Math.Cos(a), Math.Sin(a), -Math.Sin(a), Math.Cos(a), 0, 0 }, gs.Matrix); return;
            case "newpath": gs.Path.Clear(); gs.Current = null; gs.Subpath = null; return;
            case "moveto": b = PopNumber(); a = PopNumber(); gs.Current = Transform(a, b); gs.Subpath = gs.Current; AddPath("M", gs.Current); return;
            case "rmoveto": b = PopNumber(); a = PopNumber(); if (gs.Current == null) throw new PsException("rmoveto: no currentpoint"); gs.Current = new Point(gs.Current.X + a * gs.Matrix[0] + b * gs.Matrix[2], gs.Current.Y + a * gs.Matrix[1] + b * gs.Matrix[3]); gs.Subpath = gs.Current; AddPath("M", gs.Current); return;
            case "lineto": b = PopNumber(); a = PopNumber(); Point lp = Transform(a, b); if (gs.Current == null) { AddPath("M", lp); gs.Subpath = lp; } else AddPath("L", lp); gs.Current = lp; return;
            case "rlineto": b = PopNumber(); a = PopNumber(); if (gs.Current == null) throw new PsException("rlineto: no currentpoint"); gs.Current = new Point(gs.Current.X + a * gs.Matrix[0] + b * gs.Matrix[2], gs.Current.Y + a * gs.Matrix[1] + b * gs.Matrix[3]); AddPath("L", gs.Current); return;
            case "curveto":
                double y3 = PopNumber(), x3 = PopNumber(), y2 = PopNumber(), x2 = PopNumber(), y1 = PopNumber(), x1 = PopNumber();
                Point cp1 = Transform(x1, y1), cp2 = Transform(x2, y2), cp3 = Transform(x3, y3);
                if (gs.Current == null) { AddPath("M", cp1); gs.Subpath = cp1; }
                AddPath("C", cp1, cp2, cp3); gs.Current = cp3; return;
            case "arc": b = PopNumber(); a = PopNumber(); c = PopNumber(); d = PopNumber(); double cx = PopNumber(); Arc(cx, d, c, a, b, true); return;
            case "arcn": b = PopNumber(); a = PopNumber(); c = PopNumber(); d = PopNumber(); cx = PopNumber(); Arc(cx, d, c, a, b, false); return;
            case "closepath": if (gs.Current != null && gs.Subpath != null) { AddPath("Z"); gs.Current = gs.Subpath; } return;
            case "stroke": Paint("stroke"); return;
            case "fill": Paint("fill"); return;
            case "eofill": Paint("eofill"); return;
            case "rectfill": double rh = PopNumber(), rw = PopNumber(), ry = PopNumber(), rx = PopNumber(); Rectangle(rx, ry, rw, rh, true); return;
            case "rectstroke": rh = PopNumber(); rw = PopNumber(); ry = PopNumber(); rx = PopNumber(); Rectangle(rx, ry, rw, rh, false); return;
            case "findfont":
                string fn = System.Convert.ToString(Pop(), Inv) ?? "Helvetica"; string low = fn.ToLowerInvariant();
                var font = new FontInfo();
                if (low.Contains("times")) font.Family = "'Times New Roman', Times, serif";
                else if (low.Contains("courier")) font.Family = "'Courier New', Courier, monospace";
                font.Weight = low.Contains("bold") ? "bold" : "normal";
                font.Style = low.Contains("oblique") || low.Contains("italic") ? "italic" : "normal";
                stack.Add(font); return;
            case "scalefont": a = PopNumber(); FontInfo sf = Pop() as FontInfo; if (sf == null) throw new PsException("scalefont: expected font"); sf.Size *= a; stack.Add(sf); return;
            case "setfont": FontInfo setf = Pop() as FontInfo; if (setf != null) { gs.FontFamily = setf.Family; gs.FontWeight = setf.Weight; gs.FontStyle = setf.Style; gs.FontSize = setf.Size; } return;
            case "selectfont": a = PopNumber(); ExecuteOperator("findfont", line); stack.Add(a); ExecuteOperator("scalefont", line); ExecuteOperator("setfont", line); return;
            case "show":
                string text = System.Convert.ToString(Pop(), Inv) ?? "";
                if (gs.Current == null) throw new PsException("show: no currentpoint");
                double[] mm = gs.Matrix; double xx = gs.Current.X, yy = height - gs.Current.Y;
                string transform = "matrix(" + F(mm[0]) + " " + F(-mm[1]) + " " + F(-mm[2]) + " " + F(mm[3]) + " " + F(xx) + " " + F(yy) + ")";
                svg.Add("<text transform=\"" + transform + "\" fill=\"" + gs.Color + "\" font-family=\"" + Xml(gs.FontFamily) +
                    "\" font-size=\"" + F(gs.FontSize) + "\" font-weight=\"" + gs.FontWeight + "\" font-style=\"" + gs.FontStyle +
                    "\" xml:space=\"preserve\">" + Xml(text) + "</text>");
                double advance = text.Length * gs.FontSize * 0.55; gs.Current = new Point(gs.Current.X + advance * mm[0], gs.Current.Y + advance * mm[1]); return;
            case "ashow":
                object at = Pop(); double ay = PopNumber(), ax = PopNumber(); stack.Add(at); ExecuteOperator("show", line);
                if (gs.Current != null) { string st = System.Convert.ToString(at, Inv) ?? ""; gs.Current.X += ax * st.Length; gs.Current.Y += ay * st.Length; }
                return;
            case "=": logs.Add(System.Convert.ToString(Pop(), Inv)); return;
            case "==": logs.Add(FormatObject(Pop())); return;
            case "pstack": logs.Add("Stack: " + FormatStack()); return;
            case "showpage": return;
            case "initgraphics": gs = NewGraphicsState(); return;
            default: throw new PsException("Undefined operator or name '" + n + "' (line " + line + ")");
        }
    }

    private static double NumberOrZero(object o)
    {
        if (o is double) return (double)o;
        if (o is int) return (int)o;
        return 0;
    }
    private static bool ToBool(object o) { return o is bool && (bool)o; }
    private static string FormatObject(object o)
    {
        if (o == null) return "null";
        if (o is bool) return (bool)o ? "true" : "false";
        if (o is double) return F((double)o);
        if (o is List<object>) return "[" + string.Join(" ", ((List<object>)o).Select(FormatObject)) + "]";
        if (o is List<Token>) return "{procedure}";
        return o.ToString();
    }
    private string FormatStack() { return "[" + string.Join(", ", stack.Select(FormatObject)) + "]"; }

    private GraphicsState NewGraphicsState()
    {
        return new GraphicsState { Matrix = new[] { 1.0, 0, 0, 1, -(double)llx, -(double)lly } };
    }

    public ConversionResult Convert(string source, string pageConfig)
    {
        var match = Regex.Match(source, @"%%BoundingBox:\s*(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)");
        if (pageConfig == "letter") { width = 612; height = 792; }
        else if (pageConfig == "a4") { width = 595; height = 842; }
        else if (pageConfig == "square") { width = 500; height = 500; }
        else if (match.Success)
        {
            llx = int.Parse(match.Groups[1].Value, Inv); lly = int.Parse(match.Groups[2].Value, Inv);
            int urx = int.Parse(match.Groups[3].Value, Inv), ury = int.Parse(match.Groups[4].Value, Inv);
            if (urx > llx && ury > lly) { width = urx - llx; height = ury - lly; }
        }
        dictionaries.Add(new Dictionary<string, object>());
        gs = NewGraphicsState();
        List<Token> program = Tokenize(source);
        foreach (Token t in program) ExecuteToken(t);

        string svgText = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 " + width + " " + height +
            "\" width=\"" + width + "\" height=\"" + height + "\" style=\"max-width:100%;height:auto;display:block;background:#ffffff;\">\n" +
            string.Join("\n", svg.Select(x => "  " + x)) + "\n</svg>";
        string indented = string.Join("\n", svgText.Split('\n').Select(x => "    " + x));
        string html = "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n" +
            "  <meta charset=\"UTF-8\" />\n  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1.0\" />\n" +
            "  <title>Converted PostScript Output</title>\n  <style>\n" +
            "    body { margin:0; padding:24px; min-height:100vh; display:flex; align-items:center; justify-content:center; background:#f8fafc; font-family:system-ui,-apple-system,sans-serif; box-sizing:border-box; }\n" +
            "    .page-sheet { background:#fff; border:1px solid #e2e8f0; border-radius:6px; box-shadow:0 6px 24px rgba(15,23,42,.08); overflow:hidden; max-width:100%; }\n" +
            "  </style>\n</head>\n<body>\n  <div class=\"page-sheet\">\n" + indented + "\n  </div>\n</body>\n</html>\n";
        return new ConversionResult { Html = html, Width = width, Height = height, Elements = svg.Count, Logs = logs };
    }
}

internal static class Program
{
    private static int Main(string[] args)
    {
        Console.BackgroundColor = ConsoleColor.White;
        Console.ForegroundColor= ConsoleColor.Black;
        Console.Clear();
        Console.OutputEncoding = Encoding.UTF8;
        if (args.Length != 2)
        {
            Console.WriteLine("PS2HTML - PostScript to HTML converter");
            Console.WriteLine("Usage: PS2HTML input.ps output.html");
            return 1;
        }
        string input = args[0], output = args[1];
        if (!File.Exists(input))
        {
            Console.Error.WriteLine("Error: input file not found: " + input);
            return 2;
        }
        Stopwatch timer = Stopwatch.StartNew();
        try
        {
            string source = File.ReadAllText(input, Encoding.UTF8);
            var converter = new PostScriptConverter();
            ConversionResult result = converter.Convert(source, "auto");
            File.WriteAllText(output, result.Html, new UTF8Encoding(false));
            timer.Stop();
            Console.WriteLine("PS2HTML - PostScript to HTML");
            Console.WriteLine("--------------------------------");
            Console.WriteLine("Input:       " + input);
            Console.WriteLine("Output:      " + output);
            Console.WriteLine("Page size:   " + result.Width + " x " + result.Height + " pt");
            Console.WriteLine("SVG elements:" + result.Elements);
            Console.WriteLine("Time:        " + timer.ElapsedMilliseconds + " ms");
            foreach (string log in result.Logs) Console.WriteLine("> " + log);
            Console.WriteLine("Conversion completed successfully.");
            return 0;
        }
        catch (Exception ex)
        {
            Console.Error.WriteLine("Conversion failed: " + ex.GetType().Name + ": " + ex.Message);
            return 3;
        }
    }
}
