/-
The polynomial algebra on the nontrivial free homotopy classes of loops.
-/
import Canon.Goldman.LoopBracket
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Polynomials in free loops

Turaev's Poisson algebra of loops is the polynomial algebra over `ℚ` with one variable for each
nontrivial free homotopy class.  A trivial class stands for the number `N`.

## Main definitions

* `Goldman.FreeLoopClass.IsTrivial c`: `c` is the class of a constant loop.
* `Goldman.LoopAlgebra S`: the polynomial algebra on the nontrivial classes.
* `Goldman.loopValue N c`: the variable of a nontrivial class, `N` for a trivial one.
-/

noncomputable section

namespace Goldman

variable {S : Type*} [TopologicalSpace S]

/-- A free homotopy class is trivial when it is the class of a constant loop.

See more: goldman-invariant-functions p.28
Convention: a space with several path components has several trivial classes. -/
def FreeLoopClass.IsTrivial (c : FreeLoopClass S) : Prop :=
  ∃ p : S, c = FreeLoopClass.mk (ContinuousMap.const Circle p)

variable (S) in
/-- The polynomial algebra over `ℚ` with one variable for each nontrivial free homotopy class of
loops in `S`.

See more: standard textbooks -/
abbrev LoopAlgebra : Type _ :=
  MvPolynomial {c : FreeLoopClass S // ¬ c.IsTrivial} ℚ

open Classical in
/-- The value `⟨c⟩` of a free homotopy class in the polynomial algebra on nontrivial classes: the
variable of `c` for a nontrivial `c`, the constant `N` for a trivial one.

See more: standard textbooks
Convention: `N` is any natural number; the variables are indexed by classes of oriented loops, so that a class and its reverse are different variables unless they are equal. -/
def loopValue (N : ℕ) (c : FreeLoopClass S) : LoopAlgebra S :=
  if h : c.IsTrivial then MvPolynomial.C (N : ℚ) else MvPolynomial.X ⟨c, h⟩

end Goldman
