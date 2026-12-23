/-
Maps of a normed space which move every point along its ray from the origin.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Maps along the rays from the origin

For a real function `g` on a real normed space `V` the map `x ↦ (1 + g x) • x` moves every point
along its ray from the origin.  Along the ray through `x` it is the function
`s ↦ s * (1 + g (s • x))` of the parameter `s` of the ray.  If, for every `x`, this function has
a positive derivative at `s = 1`, then it is strictly increasing on every ray, so the map is
injective, and its derivative at every point is invertible: the derivative is a perturbation of
rank one of a multiple of the identity.  Radial maps `x ↦ (φ ‖x‖ / ‖x‖) • x` and maps pushing a
star-shaped region outwards are of this kind, and no flow of a vector field is needed to see that
they are local diffeomorphisms.

## Main definitions

* `RayMap.rayMap g`: the map `x ↦ (1 + g x) • x`.
* `RayMap.IsRayIncreasing g`: for every `x` the function `s ↦ s * (1 + g (s • x))` has a positive
  derivative at `1`.

## Main results

* `RayMap.IsRayIncreasing.injective`: the map is injective.
* `RayMap.IsRayIncreasing.exists_hasFDerivAt`: its derivative at every point is a continuous
  linear equivalence.
-/

open Set Function
open scoped Topology

noncomputable section

namespace RayMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `x ↦ (1 + g x) • x`, which moves every point along its ray from the origin. -/
def rayMap (g : V → ℝ) (x : V) : V :=
  (1 + g x) • x

/-- The map `x ↦ (1 + g x) • x` increases along the rays at unit time: for every `x` the function
`s ↦ s * (1 + g (s • x))`, which is the map read along the ray through `x`, has a positive
derivative at `s = 1`. -/
def IsRayIncreasing (g : V → ℝ) : Prop :=
  ∀ x, ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s : ℝ => s * (1 + g (s • x))) d 1

@[simp]
theorem rayMap_zero (g : V → ℝ) : rayMap g 0 = 0 := by
  simp [rayMap]

/-- Where `g` vanishes the map `x ↦ (1 + g x) • x` fixes the point. -/
theorem rayMap_of_eq_zero {g : V → ℝ} {x : V} (h : g x = 0) : rayMap g x = x := by
  simp [rayMap, h]

/-- A continuous linear map of the form `a • id + φ ⊗ x` with `a ≠ 0` and `a + φ x ≠ 0` is
invertible. -/
theorem exists_continuousLinearEquiv_smul_id_add_smulRight {a : ℝ} (ha : a ≠ 0) (φ : V →L[ℝ] ℝ)
    (x : V) (h : a + φ x ≠ 0) :
    ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = a • ContinuousLinearMap.id ℝ V + φ.smulRight x := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    (a • ContinuousLinearMap.id ℝ V + φ.smulRight x)
    (a⁻¹ • (ContinuousLinearMap.id ℝ V - ((a + φ x)⁻¹ • φ).smulRight x)) (fun v => ?_)
    (fun w => ?_), rfl⟩
  · simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      sub_apply, smul_eq_mul, map_add, map_smul]
    match_scalars
    · field_simp
    · field_simp
      ring
  · simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      sub_apply, smul_eq_mul, map_sub, map_smul]
    match_scalars
    · field_simp
    · field_simp
      ring

namespace IsRayIncreasing

variable {g : V → ℝ}

/-- Along the ray through `x` the map has a positive derivative at every positive time. -/
theorem exists_hasDerivAt (hg : IsRayIncreasing g) (x : V) {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s : ℝ => s * (1 + g (s • x))) d t := by
  obtain ⟨d, hd, h⟩ := hg (t • x)
  refine ⟨d, hd, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => s / t) (1 / t) t := (hasDerivAt_id t).div_const t
  have h2 : HasDerivAt (fun s : ℝ => s * (1 + g (s • t • x))) d (t / t) := by
    rwa [div_self ht.ne']
  have h3 := (HasDerivAt.comp (h₂ := fun s : ℝ => s * (1 + g (s • t • x))) (h := fun s : ℝ => s / t)
    t h2 h1).const_mul t
  have e : t * (d * (1 / t)) = d := by
    field_simp
  rw [e] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [comp_apply]
  rw [smul_smul, div_mul_cancel₀ _ ht.ne', ← mul_assoc, mul_div_cancel₀ _ ht.ne']

/-- Along the ray through `x` the map is strictly increasing. -/
theorem strictMonoOn (hg : IsRayIncreasing g) (hc : Continuous g) (x : V) :
    StrictMonoOn (fun s : ℝ => s * (1 + g (s • x))) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun t ht => ?_
  · exact (continuous_id.mul (continuous_const.add
      (hc.comp (continuous_id.smul continuous_const)))).continuousOn
  · rw [interior_Ici] at ht
    obtain ⟨d, hd, h⟩ := hg.exists_hasDerivAt x ht
    rwa [h.deriv]

/-- The factor `1 + g x` is positive. -/
theorem one_add_pos (hg : IsRayIncreasing g) (hc : Continuous g) (x : V) : 0 < 1 + g x := by
  have h := hg.strictMonoOn hc x (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  simpa using h

/-- **A map increasing along the rays is injective.** -/
theorem injective (hg : IsRayIncreasing g) (hc : Continuous g) : Injective (rayMap g) := by
  intro x y hxy
  have hx := hg.one_add_pos hc x
  have hy := hg.one_add_pos hc y
  simp only [rayMap] at hxy
  -- `y` is a positive multiple of `x`
  set c : ℝ := (1 + g x) / (1 + g y) with hcdef
  have hcpos : 0 < c := div_pos hx hy
  have hyc : y = c • x := by
    rw [hcdef, div_eq_inv_mul, ← smul_smul, hxy, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
  by_cases hx0 : x = 0
  · rw [hyc, hx0, smul_zero]
  · have h1 : (c * (1 + g (c • x))) • x = ((1 : ℝ) * (1 + g ((1 : ℝ) • x))) • x := by
      rw [one_mul, one_smul, hxy]
      conv_rhs => rw [hyc]
      rw [smul_smul, mul_comm]
    have h2 : c * (1 + g (c • x)) = 1 * (1 + g ((1 : ℝ) • x)) := by
      by_contra hne
      have h3 : (c * (1 + g (c • x)) - 1 * (1 + g ((1 : ℝ) • x))) • x = 0 := by
        rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.1 h3 with h4 | h4
      · exact hne (sub_eq_zero.1 h4)
      · exact hx0 h4
    have h5 : c = 1 :=
      (hg.strictMonoOn hc x).injOn (mem_Ici.2 hcpos.le) (mem_Ici.2 zero_le_one) h2
    rw [hyc, h5, one_smul]

/-- **A map increasing along the rays is a local diffeomorphism.**  At a point where `g` is
differentiable, the derivative of `x ↦ (1 + g x) • x` is a continuous linear equivalence. -/
theorem exists_hasFDerivAt (hg : IsRayIncreasing g) (hc : Continuous g) {x : V}
    (hd : DifferentiableAt ℝ g x) :
    ∃ L : V ≃L[ℝ] V, HasFDerivAt (rayMap g) (L : V →L[ℝ] V) x := by
  set g' : V →L[ℝ] ℝ := fderiv ℝ g x with hg'
  have hgd : HasFDerivAt g g' x := hd.hasFDerivAt
  have hpos := hg.one_add_pos hc x
  -- the derivative along the ray
  obtain ⟨d, hdpos, hder⟩ := hg x
  have h1 : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hgd' : HasFDerivAt g g' ((1 : ℝ) • x) := by rwa [one_smul]
  have h2 : HasDerivAt (fun s : ℝ => g (s • x)) (g' x) 1 := hgd'.comp_hasDerivAt 1 h1
  have h3 : HasDerivAt (fun s : ℝ => s * (1 + g (s • x)))
      (1 * (1 + g ((1 : ℝ) • x)) + 1 * g' x) 1 :=
    (hasDerivAt_id (1 : ℝ)).mul (h2.const_add 1)
  have hdeq : d = 1 + g x + g' x := by
    have := hder.unique h3
    rw [this, one_smul]
    ring
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_smul_id_add_smulRight hpos.ne' g' x
    (by rw [← hdeq]; exact hdpos.ne')
  refine ⟨L, ?_⟩
  rw [hL]
  have h4 : HasFDerivAt (fun y : V => (1 + g y) • y)
      ((1 + g x) • ContinuousLinearMap.id ℝ V + g'.smulRight x) x := by
    exact (hgd.const_add 1).smul (hasFDerivAt_id x)
  exact h4

end IsRayIncreasing

end RayMap
