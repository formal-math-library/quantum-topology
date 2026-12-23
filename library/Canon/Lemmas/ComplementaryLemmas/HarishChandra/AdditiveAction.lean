/-
The additive group acting on the line by translations.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.AbelianPair
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Additive
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.RingTheory.Derivation.Lie

/-!
# The additive group acting on the line

The additive group acts on the polynomials in one variable by translations.  The action is algebraic
and its derivative is `d/dX`.

## Main definitions

All names are in `ComplementaryLemmas`.

* `additivePair`: the pair `(Lie 𝔾ₐ, 𝔾ₐ)` over an infinite field.
* `translations`: the action by translations.
* `constantFields`: the vector fields `c · d/dX`.
-/

noncomputable section

open CategoryTheory HopfAlgebra LieAlgebra Polynomial TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

universe u

variable (k : Type u) [Field k]

/-- The Harish-Chandra pair of the additive group and its Lie algebra, over an infinite field. -/
def additivePair [Infinite k] : HarishChandraPair k k (Multiplicative k) :=
  abelianPair (RegularFunctions.additive k) (RegularFunctions.additiveLieEquiv k)

/-- The additive group acting on the functions on the line by translations, `r f = f(X + r)`. -/
def translations : Action (CommAlgCat.{u} k) (Multiplicative k) where
  V := CommAlgCat.of k k[X]
  ρ :=
    { toFun r := CommAlgCat.ofHom (taylorAlgHom r.toAdd)
      map_one' := CommAlgCat.hom_ext (AlgHom.ext fun f ↦ taylor_zero f)
      map_mul' r s := CommAlgCat.hom_ext (AlgHom.ext fun f ↦
        (taylor_taylor f r.toAdd s.toAdd).symm) }

/-- The vector fields `c · d/dX` on the line. -/
def constantFields : k →ₗ⁅k⁆ Derivation k k[X] k[X] where
  toLinearMap := LinearMap.toSpanSingleton k _ derivative'
  map_lie' {c d} := by
    simp [Ring.lie_def, mul_comm, smul_lie, lie_smul]

variable {k}

/-- The values of the vector fields. -/
theorem constantFields_apply (c : k) (f : k[X]) : constantFields k c f = c • derivative f :=
  rfl

/-- Translations commute with the vector fields. -/
theorem taylor_constantFields (r c : k) (f : k[X]) :
    taylor r (constantFields k c f) = constantFields k c (taylor r f) := by
  rw [constantFields_apply, constantFields_apply, map_smul, taylor_apply, taylor_apply,
    derivative_comp]
  simp

/-- **Taylor's theorem for the additive group.**  The action by translations is algebraic, and its
derivative is `d/dX`. -/
theorem isAlgebraic_translations [Infinite k] {ρ : Representation k (Multiplicative k) k[X]}
    (hρ : ∀ r f, ρ r f = taylor r.toAdd f) : (RegularFunctions.additive k).IsAlgebraic ρ fun ξ ↦
      (constantFields k (RegularFunctions.additiveLieEquiv k ξ) : k[X] →ₗ[k] k[X]) := by
  set a : PointDerivation k (RegularFunctions.additive k).Ring → Module.End k k[X] := fun ξ ↦
    (constantFields k (RegularFunctions.additiveLieEquiv k ξ) : k[X] →ₗ[k] k[X])
  have haf (ξ f) : a ξ f = RegularFunctions.additiveLieEquiv k ξ • derivative f := rfl
  have hX : (RegularFunctions.additive k).IsExpansion ρ a X
      (X ⊗ₜ 1 + 1 ⊗ₜ RegularFunctions.additiveCoordinate k) := by
    refine ⟨fun r ↦ ?_, fun ξ ↦ ?_⟩
    · have h : (RegularFunctions.additive k).eval r (RegularFunctions.additiveCoordinate k) =
        r.toAdd := rfl
      simp [hρ, h, taylor_X, smul_eq_C_mul]
    · simp [haf, PointDerivation.toForm_one, RegularFunctions.additiveLieEquiv_apply]
  refine RegularFunctions.isAlgebraic_of_forall_exists fun f ↦ ?_
  induction f using Polynomial.induction_on with
  | C c => exact ⟨C c ⊗ₜ 1, fun x ↦ by simp [hρ], fun ξ ↦ by simp [PointDerivation.toForm_one, haf]⟩
  | add f g hf hg =>
    exact (RegularFunctions.expandable (S := RegularFunctions.additive k) ρ a).add_mem hf hg
  | monomial n c h =>
    obtain ⟨t, ht⟩ := h
    rw [pow_succ, ← mul_assoc]
    exact ht.bilinear (LinearMap.mul k k[X]) hX (fun r ↦ by simp [hρ]) fun ξ ↦ by
      simp [haf]

end ComplementaryLemmas
