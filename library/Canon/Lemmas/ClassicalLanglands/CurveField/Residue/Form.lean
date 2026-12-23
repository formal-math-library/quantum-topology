/-
Tate's residue as a linear form on differentials.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Abstract
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The residue of a differential

At a nearly stable subspace the residue is a derivation in its second variable, so it descends to
the Kähler differentials of the algebra acting: the form `f • D g` has residue `residue A f g`.

## Main definitions

* `CurveField.residueForm`.

## Main results

* `CurveField.residueForm_smul_D`.
-/

open KaehlerDifferential

namespace CurveField

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {V : Type*} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
  {A : Submodule k V}

/-- The residue is additive in the second variable. -/
theorem residue_add_right (hA : IsNearlyStable R A) (f g g' : R) :
    residue A f (g + g') = residue A f g + residue A f g' := by
  rw [residue_swap hA, residue_add_left hA, residue_swap hA g, residue_swap hA g']
  ring

/-- The residue commutes with scalars in the second variable. -/
theorem residue_smul_right (hA : IsNearlyStable R A) (c : k) (f g : R) :
    residue A f (c • g) = c * residue A f g := by
  rw [residue_swap hA, residue_smul_left hA, residue_swap hA g]
  ring

variable (k R) in
/-- The functionals on an algebra as a module over it, by multiplication in the argument. -/
abbrev dualModule : Module R (R →ₗ[k] k) where
  smul a φ := φ ∘ₗ LinearMap.mulRight k a
  one_smul φ := LinearMap.ext fun r => congrArg φ (mul_one r)
  mul_smul a b φ := LinearMap.ext fun r => congrArg φ (mul_assoc r a b).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b φ := LinearMap.ext fun r => (congrArg φ (mul_add r a b)).trans (map_add φ _ _)
  zero_smul φ := LinearMap.ext fun r => (congrArg φ (mul_zero r)).trans (map_zero φ)

variable (k R) in
/-- The functionals are compatible with the constants. -/
theorem isScalarTower_dualModule :
    letI := dualModule k R
    IsScalarTower k R (R →ₗ[k] k) :=
  letI := dualModule k R
  ⟨fun c a φ => LinearMap.ext fun r => by
    change φ (r * c • a) = c • φ (r * a)
    rw [mul_smul_comm, map_smul]⟩

/-- **The residue of a differential.** -/
noncomputable def residueForm (hA : IsNearlyStable R A) : Ω[R⁄k] →ₗ[k] k :=
  letI := dualModule k R
  haveI := isScalarTower_dualModule k R
  LinearMap.applyₗ 1 ∘ₗ
    (Derivation.mk'
      (LinearMap.mk₂ k (fun g f => residue A f g) (fun g g' f => residue_add_right hA f g g')
        (fun c g f => residue_smul_right hA c f g) (fun g f f' => residue_add_left hA f f' g)
        (fun c g f => residue_smul_left hA c f g))
      fun g h => LinearMap.ext fun f => by
        change residue A f (g * h) = residue A (f * g) h + residue A (f * h) g
        rw [residue_mul_right hA, mul_comm f h]).liftKaehlerDifferential.restrictScalars k

/-- **The residue of `f • D g`.** -/
@[simp]
theorem residueForm_smul_D (hA : IsNearlyStable R A) (f g : R) :
    residueForm hA (f • D k R g) = residue A f g := by
  let := dualModule k R
  have := isScalarTower_dualModule k R
  simp only [residueForm, LinearMap.comp_apply, LinearMap.coe_restrictScalars, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, LinearMap.applyₗ_apply_apply]
  change residue A (1 * f) g = _
  rw [one_mul]

/-- The residue of an exact differential is zero. -/
theorem residueForm_D (hA : IsNearlyStable R A) (g : R) : residueForm hA (D k R g) = 0 := by
  have h := residueForm_smul_D hA 1 g
  rw [one_smul] at h
  have h1 := residue_mul_right hA g 1 1
  rw [h, residue_swap hA, neg_eq_zero]
  simpa using h1

end CurveField
