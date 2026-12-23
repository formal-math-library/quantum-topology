import Canon.Data.Int.GCD.Algorithm

namespace Int

/-- `QuoRem(x, y) = (⌊x / y⌋, x mod y)`, the floor quotient and the remainder `x - y ⌊x / y⌋`, which
has the sign of `y`. This is `Int.fdiv`/`Int.fmod`, not core's `/`, `%` (Euclidean division), which
differ from it when `y < 0`. The source requires `y ≠ 0`; here `QuoRem(x, 0) = (0, x)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3, unnumbered.
Catalogue: nt-not-quorem-x-y. -/
def quoRem (x y : ℤ) : ℤ × ℤ := (x.fdiv y, x.fmod y)

/-- The base-`B` representation of an integer `a`: a sign bit (`true` for `a < 0`) and the digit
vector `[a_0, …, a_{k-1}]` of `|a|`, with `|a| = ∑ a_i B^i`, `0 ≤ a_i < B` and, for uniqueness, a
non-zero high-order digit. Zero is represented by the sign bit `false` and the empty vector.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3, unnumbered.
Catalogue: nt-def-radix-base-b-representation-of-an-integer. -/
def radixRepr (B : ℕ) (a : ℤ) : Bool × List ℕ := (decide (a < 0), Nat.digits B a.natAbs)

/-- The integer `± ∑ a_i B^i` represented by a sign bit and a base-`B` digit vector
`[a_0, …, a_{k-1}]`: the evaluation map inverse to `Int.radixRepr`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3, unnumbered.
Catalogue: nt-def-radix-base-b-representation-of-an-integer. -/
def ofRadixRepr (B : ℕ) (r : Bool × List ℕ) : ℤ :=
  (if r.1 then -1 else 1) * ((Nat.ofDigits B r.2 : ℕ) : ℤ)

end Int

namespace Nat

/-- Schoolbook addition of digit vectors `a = (a_{k-1} ⋯ a_0)_B`, `b = (b_{l-1} ⋯ b_0)_B`. Start
with `carry = 0`. For `i` from `0` to `max k l - 1`, form `a_i + b_i + carry`, take its remainder
mod `B` as the digit `c_i` and its quotient by `B` as the new carry. Finally, `c_{max k l}` is the
last carry. The output `(c_{max k l} ⋯ c_0)_B` has `max k l + 1` digits. The source's two loops
(`i < l`, then `l ≤ i < k`, after swapping so that `k ≥ l`) are this loop with `b_i = 0` for
`i ≥ l`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3.1, unnumbered.
Catalogue: nt-con-schoolbook-addition-algorithm. -/
def schoolbookAdd (B : ℕ) (a b : List ℕ) : List ℕ :=
  let s := (List.range (max a.length b.length)).foldl
    (fun (s : ℕ × List ℕ) i =>
      let tmp := a.getD i 0 + b.getD i 0 + s.1
      (tmp / B, s.2 ++ [tmp % B])) (0, [])
  s.2 ++ [s.1]

/-- Schoolbook subtraction: the addition loop with `a_i + b_i` replaced by `a_i - b_i`, so that
`tmp ∈ [-B, B - 1]`, `(carry, c_i) ← QuoRem(tmp, B)` with the floor convention, and
`carry ∈ {0, -1}`. The output is the digit vector `[c_0, …, c_{n-1}]` (`n = max k l`) and the
final carry `c_n`; then `a - b = (c_{n-1} ⋯ c_0)_B + c_n B^n`, so `c_n = 0` iff `a ≥ b`, and
otherwise `b - a = B^n - (c_{n-1} ⋯ c_0)_B`. The source assumes `k ≥ l`; for `k < l`, `a` is
padded with zeros.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3.2, unnumbered.
Catalogue: nt-con-schoolbook-subtraction-algorithm. -/
def schoolbookSub (B : ℕ) (a b : List ℕ) : List ℕ × ℤ :=
  let s := (List.range (max a.length b.length)).foldl
    (fun (s : ℤ × List ℕ) i =>
      let qr := Int.quoRem ((a.getD i 0 : ℤ) - b.getD i 0 + s.1) B
      (qr.1, s.2 ++ [qr.2.toNat])) (0, [])
  (s.2, s.1)

/-- Schoolbook multiplication. Start with `c_i = 0` for `i < k + l`. For each `i` from `0` to
`k - 1`, start with `carry = 0`. For `j` from `0` to `l - 1`, form `a_i b_j + c_{i+j} + carry`,
store its remainder mod `B` in `c_{i+j}` and take its quotient by `B` as the new carry. After the
inner loop, set `c_{i+l}` to the carry. The output `(c_{k+l-1} ⋯ c_0)_B` has `k + l` digits.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3.3, unnumbered.
Catalogue: nt-con-schoolbook-multiplication-algorithm. -/
def schoolbookMul (B : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range a.length).foldl (fun c i =>
    let s := (List.range b.length).foldl (fun (s : ℕ × List ℕ) j =>
      let tmp := a.getD i 0 * b.getD j 0 + s.2.getD (i + j) 0 + s.1
      (tmp / B, s.2.set (i + j) (tmp % B))) (0, c)
    s.2.set (i + b.length) s.1) (List.replicate (a.length + b.length) 0)

/-- Division with remainder by a single digit `b₀`: `hi ← 0`; for `i` from `k - 1` down to `0` set
`tmp ← hi · B + a_i` and `(q_i, hi) ← QuoRem(tmp, b₀)`. The output is the quotient digit vector
`(q_{k-1} ⋯ q_0)_B` and the remainder `hi`; for `0 < b₀ < B` they are `⌊a / b₀⌋` and `a mod b₀`.
At `b₀ = 0` (outside the source's range) the quotient is zero and the remainder is `a`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3.4, unnumbered.
Catalogue: nt-con-division-with-remainder-algorithm-for-a-single-digit-base-b. -/
def schoolbookDivDigit (B b₀ : ℕ) (a : List ℕ) : List ℕ × ℕ :=
  a.foldr (fun aᵢ (s : List ℕ × ℕ) =>
    let tmp := s.2 * B + aᵢ
    (tmp / b₀ :: s.1, tmp % b₀)) ([], 0)

/-- Long division with a normalised divisor (Fig. 3.1): for `a = (a_{k-1} ⋯ a_0)_B` and
`b = (b_{l-1} ⋯ b_0)_B` with `k ≥ l`, for `i` from `k - l` down to `0`, with window
`w = (r_{i+l} ⋯ r_i)_B` (initially `(0 a_{k-1} ⋯ a_{k-l})_B`), the digit estimate
`q_i ← min(⌊(r_{i+l} B + r_{i+l-1}) / b_{l-1}⌋, B - 1)`, then `w ← w - q_i b`, and while `w < 0`,
`w ← w + b` and `q_i ← q_i - 1`. The output is `(q_{k-l} ⋯ q_0)_B` and the final remainder. If
`k < l` the output is `q = 0` (the empty vector), `r = a`. The digit loops of steps (6)–(17),
which subtract `q_i b` and add back `b`, are performed on the window's value; the while loop is
bounded by `q_i` iterations, since `w - 0 · b ≥ 0`. Normalisation (`b_{l-1} ≥ B / 2`) bounds the
number of corrections by two; the output does not depend on it.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3.4, Fig. 3.1.
Catalogue: nt-con-long-division-algorithm. -/
def longDivNormalized (B : ℕ) (a b : List ℕ) : List ℕ × ℕ :=
  if a.length < b.length then ([], Nat.ofDigits B a) else
    let m := a.length - b.length + 1
    let bv : ℤ := (Nat.ofDigits B b : ℕ)
    (a.take m).foldr (fun aᵢ (s : List ℕ × ℕ) =>
      let w := s.2 * B + aᵢ
      let qhat := min (w / B ^ (b.length - 1) / b.getLastD 0) (B - 1)
      let qr := (List.range qhat).foldl (fun (qr : ℕ × ℤ) _ =>
        if qr.2 < 0 then (qr.1 - 1, qr.2 + bv) else qr) (qhat, (w : ℤ) - qhat * bv)
      (qr.1 :: s.1, qr.2.toNat)) ([], Nat.ofDigits B (a.drop m))

/-- Long division with remainder in base `B = 2 ^ w` for a divisor whose leading digit `b_{l-1}` is
non-zero: choose the least `w'' < w` with `b_{l-1} 2^{w''} ≥ 2^{w-1}`, multiply `a` and `b` by
`2^{w''}` with the schoolbook multiplication (`b'' = b 2^{w''}` keeps `l` digits), run
`Nat.longDivNormalized` on `a''`, `b''` to get `q = ⌊a / b⌋` and `r''`, and return `q` and
`r = r'' / 2^{w''} = a mod b`. A variant of the division algorithm `(a / b, a % b)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.3.4, Fig. 3.1.
Catalogue: nt-con-long-division-algorithm. -/
def longDiv (w : ℕ) (a b : List ℕ) : List ℕ × ℕ :=
  let s := ((List.range w).find? fun s => 2 ^ (w - 1) ≤ b.getLastD 0 * 2 ^ s).getD 0
  let r := longDivNormalized (2 ^ w) (schoolbookMul (2 ^ w) a [2 ^ s])
    ((schoolbookMul (2 ^ w) b [2 ^ s]).take b.length)
  (r.1, r.2 / 2 ^ s)

/-- The base-27 encoding of a phrase of capital letters and spaces: space `↦ 0`, `A ↦ 1`, …,
`Z ↦ 26`, read as a base-27 numeral with the first character most significant. A phrase with any
other character has no encoding (`none`). Leading spaces, excluded by the source, are leading
zero digits and do not change the value.
See more: Stein, Elementary Number Theory, §3.3.2, unnumbered.
Catalogue: nt-con-base-27-encoding-of-a-phrase-as-a-number. -/
def base27Encode? (s : List Char) : Option ℕ :=
  (s.reverse.mapM fun c => if c = ' ' then some 0
    else if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat + 1) else none).map
    (Nat.ofDigits (27 : ℕ))

end Nat
