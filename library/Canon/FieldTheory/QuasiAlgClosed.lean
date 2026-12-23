import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open NNReal

namespace Algebra

variable {k L ι : Type*} [CommRing k] [Ring L] [Algebra k L] [Fintype ι] [DecidableEq ι]

/-- The *norm form* of `L` over `k` attached to a basis `b = (e_1, …, e_n)`: the polynomial
`N_{L'/k'}(x_1 e_1 + ⋯ + x_n e_n) ∈ k[x_1, …, x_n]`, computed as the determinant of the matrix
`∑ i, x_i · [e_i]_b` of multiplication by `∑ x_i e_i`. It is a form of degree `n = [L : k]`, and its
value at `(b_1, …, b_n) ∈ k^n` is `N_{L/k}(b_1 e_1 + ⋯ + b_n e_n)`.
Original citation: Poonen (2017), Rational points on varieties, Definition 1.2.2.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 17 (2025), Definition 17.3; Sutherland, 18.783
Elliptic Curves, Lecture 17 (2022), Definition 17.3.
Catalogue: nt-def-norm-form. -/
noncomputable def normForm (b : Module.Basis ι k L) : MvPolynomial ι k :=
  (∑ i, (MvPolynomial.X i : MvPolynomial ι k) •
    (Algebra.leftMulMatrix b (b i)).map (MvPolynomial.C : k →+* MvPolynomial ι k)).det

end Algebra

namespace MvPolynomial

/-- A form `f ∈ k[x_i : i ∈ ι]` in `n = |ι|` variables is *normic* if it is homogeneous of degree
`n` (in particular nonzero) and its only zero in `k^n` is the trivial one.
Original citation: Poonen (2017), Rational points on varieties, Definition 1.2.4.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-normic-form. -/
structure IsNormic {k ι : Type*} [Field k] [Fintype ι] (f : MvPolynomial ι k) : Prop where
  /-- `f` is homogeneous of degree equal to the number of variables. -/
  isHomogeneous : f.IsHomogeneous (Fintype.card ι)
  /-- `f` is nonzero, so that its degree is the number of variables. -/
  ne_zero : f ≠ 0
  /-- The only zero of `f` in `k^n` is `0`. -/
  eq_zero_of_eval_eq_zero : ∀ x : ι → k, eval x f = 0 → x = 0

/-- The form `f(g|g|⋯|g)`: substitute for the `i`-th variable of `f` a copy of `g` in the fresh
variables `y_{(i, j)}`, `j` running over the variables of `g`. If `f` has degree `d` in `n`
variables and `g` degree `e` in `m` variables, the result has degree `de` in `nm` variables, and it
is normic if `f` and `g` are.
Original citation: Poonen (2017), Rational points on varieties, §1.2.1.
See more: Gambardella and Shaw, Stability of the Kato–Kuzumaki's properties under field extensions,
arXiv:2511.05201, §3.1.
Catalogue: nt-con-substitution-construction-f-g-g-g-on-homogeneous-forms. -/
noncomputable def blockComp {R ι κ : Type*} [CommSemiring R] (f : MvPolynomial ι R)
    (g : MvPolynomial κ R) : MvPolynomial (ι × κ) R :=
  bind₁ (fun i => rename (fun j => (i, j)) g) f

end MvPolynomial

/-- A field `k` is *`C_r`* (`r ≥ 0` real) if every form of degree `d > 0` in `n` variables with
`d ^ r < n` has a nontrivial zero in `k^n`. `C_1` is quasi-algebraically closed
(`IsQuasiAlgClosed`).
Original citation: Poonen, Rational Points on Varieties, Definition 1.2.1.
See more: Stacks Project, Tag 03R9; Debarre, Rational curves on algebraic varieties, Definition 3.1.
Catalogue: nt-def-c-r-field. -/
def IsCr (r : ℝ≥0) (k : Type*) [Field k] : Prop :=
  ∀ (n d : ℕ) (f : MvPolynomial (Fin n) k), 0 < d → f.IsHomogeneous d → (d : ℝ) ^ (r : ℝ) < n →
    ∃ x : Fin n → k, x ≠ 0 ∧ MvPolynomial.eval x f = 0

/-- A field `k` is *`C_r^0`* if any forms `f_1, …, f_s` in `n` common variables, of positive
degrees `d_1, …, d_s` with `n > d_1^r + ⋯ + d_s^r`, have a nontrivial common zero in `k^n`.
Original citation: Poonen (2017), Rational points on varieties, Definition 1.2.10.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (2019 draft), Definition
1.2.9.
Catalogue: nt-def-c-r-0-field. -/
def IsCrZero (r : ℝ≥0) (k : Type*) [Field k] : Prop :=
  ∀ (s n : ℕ) (d : Fin s → ℕ) (f : Fin s → MvPolynomial (Fin n) k), (∀ i, 0 < d i) →
    (∀ i, (f i).IsHomogeneous (d i)) → ∑ i, (d i : ℝ) ^ (r : ℝ) < n →
    ∃ x : Fin n → k, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0

/-- A field `k` is *quasi-algebraically closed* (`C_1`) if every nonconstant form of degree `d` in
`n > d` variables has a nontrivial zero in `k^n`. It is `IsCr 1 k`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §13.
See more: Stacks Project, Tag 03R9, r = 1; Debarre, Rational curves on algebraic varieties, Definition
3.1.
Catalogue: nt-def-quasi-algebraically-closed-field. -/
class IsQuasiAlgClosed (k : Type*) [Field k] : Prop where
  /-- A form of degree `0 < d < n` in `n` variables has a nontrivial zero. -/
  exists_ne_zero_eval_eq_zero : ∀ (n d : ℕ) (f : MvPolynomial (Fin n) k), 0 < d →
    f.IsHomogeneous d → d < n → ∃ x : Fin n → k, x ≠ 0 ∧ MvPolynomial.eval x f = 0
