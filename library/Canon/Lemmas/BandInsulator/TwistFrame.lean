import Canon.KTheory.TwistedBundle
import Canon.Lemmas.FreeFermion.RangeBundle

/-!
# Twisted bundles given by matrices

An action of a twisting on a trivial bundle by unitary matrices, and the matrix fields which are
even or of parity `c` for it.

## Main definitions

* `KTheory.TwistFrame`: an action on a trivial bundle.
* `KTheory.TwistFrame.IsEven`, `KTheory.TwistFrame.IsOdd`: the symmetries of matrix fields.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer

namespace KTheory

variable (τ : EquivariantTwist)

namespace EquivariantTwist

/-- Whether a lift acts conjugate-linearly. -/
def antiFlag (e : τ.extension.carrier) : Bool :=
  decide (τ.antilinearSign (τ.extension.ext.rightHom e) = -1)

/-- The parity of a lift. -/
def parity (e : τ.extension.carrier) : ℤˣ := τ.paritySign (τ.extension.ext.rightHom e)

/-- The action of a lift on the space. -/
abbrev liftAct (e : τ.extension.carrier) : C(τ.space, τ.space) :=
  τ.act (τ.extension.ext.rightHom e)

/-- The flags of a product. -/
lemma antiFlag_mul (e e' : τ.extension.carrier) :
    τ.antiFlag (e * e') = (τ.antiFlag e ^^ τ.antiFlag e') := by
  simp only [antiFlag, map_mul]
  rcases Int.units_eq_one_or (τ.antilinearSign (τ.extension.ext.rightHom e)) with h | h <;>
    rcases Int.units_eq_one_or (τ.antilinearSign (τ.extension.ext.rightHom e')) with h' | h' <;>
      simp [h, h']

/-- The actions of a product. -/
lemma liftAct_mul (e e' : τ.extension.carrier) (x : τ.space) :
    τ.liftAct (e * e') x = τ.liftAct e (τ.liftAct e' x) := by
  simp only [liftAct, map_mul, τ.act_mul]

/-- The circle does not move points. -/
lemma liftAct_inl (z : Circle) (x : τ.space) : τ.liftAct (τ.extension.ext.inl z) x = x := by
  simp [liftAct, τ.act_one]

/-- The circle acts linearly. -/
lemma antiFlag_inl (z : Circle) : τ.antiFlag (τ.extension.ext.inl z) = false := by
  simp [antiFlag]

/-- The distinguished lifts do not move points. -/
lemma liftAct_lift (n : τ.kernel) (x : τ.space) : τ.liftAct (τ.lift n) x = x := by
  simp [liftAct, τ.rightHom_lift, τ.act_kernel _ n.2]

/-- The distinguished lifts act linearly. -/
lemma antiFlag_lift (n : τ.kernel) : τ.antiFlag (τ.lift n) = false := by
  simp [antiFlag, τ.rightHom_lift, τ.antilinearSign_kernel _ n.2]

/-- A sign acts on numbers by the flag of conjugation. -/
lemma signConj_apply (e : τ.extension.carrier) (z : ℂ) :
    signConj (τ.antilinearSign (τ.extension.ext.rightHom e)) z =
      bif τ.antiFlag e then (starRingEnd ℂ) z else z := by
  rcases Int.units_eq_one_or (τ.antilinearSign (τ.extension.ext.rightHom e)) with h | h <;>
    simp [signConj, antiFlag, h]

end EquivariantTwist

open FreeFermion (cj cjVec sgn)

/-- An action of a twisting on the trivial bundle with fibre `ℂ^n` by unitary matrices: a lift `e`
takes `v` over `x` to `U e x` times `v`, conjugated where `e` is antilinear. -/
structure TwistFrame (n : Type) [Fintype n] [DecidableEq n] where
  /-- The matrices. -/
  U : τ.extension.carrier → C(τ.space, Matrix n n ℂ)
  /-- They are unitary. -/
  unitary : ∀ e x, (U e x)ᴴ * U e x = 1
  /-- They multiply like the lifts. -/
  mul : ∀ e e' x, U (e * e') x = U e (τ.liftAct e' x) * cj (τ.antiFlag e) (U e' x)
  /-- The circle acts by scalars. -/
  inl : ∀ z x, U (τ.extension.ext.inl z) x = (z : ℂ) • 1
  /-- The distinguished lifts act by their phases. -/
  lift : ∀ k x, U (τ.lift k) x = (τ.scalar k x : ℂ) • 1

namespace TwistFrame

variable {τ} {n : Type} [Fintype n] [DecidableEq n] (M : TwistFrame τ n)

/-- A continuous matrix field which commutes with the action. -/
def IsEven (A : τ.space → Matrix n n ℂ) : Prop :=
  Continuous A ∧
    ∀ e x, M.U e x * cj (τ.antiFlag e) (A x) = A (τ.liftAct e x) * M.U e x

/-- A continuous matrix field which each lift preserves or negates by its parity. -/
def IsOdd (A : τ.space → Matrix n n ℂ) : Prop :=
  Continuous A ∧ ∀ e x, M.U e x * cj (τ.antiFlag e) (A x) =
    sgn (τ.parity e) • (A (τ.liftAct e x) * M.U e x)

end TwistFrame

end KTheory

end
