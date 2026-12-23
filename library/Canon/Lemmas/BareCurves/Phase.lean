/-
Almost complex structures and Lagrangians in the cotangent bundle of three-space.
-/
import Canon.KnotContact.CylindricalStructure
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.Geometry.Conifold.StandardForm

/-!
# The cotangent bundle of three-space

Holomorphic curves in `T*ℝ³` with boundary on the zero section and on the shifted conormal of a knot
are counted for almost complex structures that turn the fibres into the base, with a slope.

## Main definitions

* `BareCurves.phaseForm`, `BareCurves.phase`: the symplectic form.
* `BareCurves.slopeStructure f`: the structure `∂_x ↦ -f ∂_y`.
* `BareCurves.knotConormal K b`: the shifted conormal of a knot.
* `BareCurves.IsSlopeFamily J f r R m κ`: families of structures with slopes.

This file contains definitions for lemmas only.
-/

open ConifoldTransition.ResolvedConifoldTest (antisymm antisymm_apply)
open KnotContact Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The symplectic form `dy ∧ dx` of the cotangent bundle of three-space. -/
def phaseForm : Phase [⋀^Fin 2]→L[ℝ] ℝ :=
  antisymm ((innerSL ℝ).bilinearComp (.snd ℝ Space Space) (.fst ℝ Space Space))

/-- The values of the symplectic form. -/
theorem phaseForm_apply (u v : Phase) : phaseForm ![u, v] = liouvillePairing u v :=
  antisymm_apply _ u v

/-- The form is nondegenerate. -/
private theorem eq_zero_of_phaseForm (v : Phase) (h : ∀ w, phaseForm ![v, w] = 0) : v = 0 := by
  have h1 := h (0, v.1)
  have h2 := h (v.2, 0)
  rw [phaseForm_apply, liouvillePairing] at h1 h2
  refine Prod.ext ?_ ?_
  · simpa using h1
  · simpa using h2

/-- In coordinates the form is constant. -/
private theorem localTwoForm_phaseForm (x y : Phase) :
    Manifold.localTwoForm 𝓘(ℝ, Phase) Phase (fun _ => phaseForm) x y = phaseForm := by
  ext v
  simp [Manifold.localTwoForm, chartAt_self_eq]
  rfl

/-- The cotangent bundle of three-space as a symplectic manifold. -/
def phase : SymplecticForm 𝓘(ℝ, Phase) Phase where
  toFun _ := phaseForm
  contDiffWithinAt _ := (contDiffWithinAt_const (c := phaseForm)).congr_of_mem
    (fun _ _ => localTwoForm_phaseForm _ _) (by simp)
  closed _ := by
    rw [funext (localTwoForm_phaseForm _), modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  nondegenerate _ := eq_zero_of_phaseForm

/-- The complex structure `∂_x ↦ -f ∂_y` of the cotangent bundle of three-space. -/
def slopeStructure (f : ℝ) : Phase →L[ℝ] Phase :=
  (f⁻¹ • ContinuousLinearMap.snd ℝ Space Space).prod (-(f • ContinuousLinearMap.fst ℝ Space Space))

/-- The conormal of the knot `K`, shifted by the one-form `b dt` of the knot. -/
def knotConormal (K : SpaceKnot) (b : ℝ → ℝ) : Set Phase :=
  {q | ∃ t, K 0 t = q.1 ∧ ⟪q.2, deriv (K 0) t⟫ = b t}

/-- The structures `J t` are tamed, and outside the part `|x| ≤ r`, `|y| ≤ R` they are
`∂_x ↦ -f ∂_y` for functions `f t` that are at least `m` and grow with `|y|`, with slopes between
`κ / 2` and `κ`. -/
structure IsSlopeFamily (J : ℝ → EndoField Phase Phase) (f : ℝ → Phase → ℝ) (r R m κ : ℝ) :
    Prop where
  isSmoothFamily : ∀ t, IsSmoothFamily J t
  isTamed : ∀ t, phase.IsTamed (J t)
  apply_eq : ∀ t q, r ≤ ‖q.1‖ ∨ R ≤ ‖q.2‖ → J t q = slopeStructure (f t q)
  le_apply : ∀ t q, m ≤ f t q
  abs_sub_le : ∀ t q q', |f t q - f t q'| ≤ κ * ‖q.2 - q'.2‖
  mul_norm_le : ∀ t q, R ≤ ‖q.2‖ → κ / 2 * ‖q.2‖ ≤ f t q

end BareCurves
