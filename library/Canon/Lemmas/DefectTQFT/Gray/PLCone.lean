import Canon.PL.Groupoid
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Coning a piecewise linear map of a sphere

Let `ℓ i` be finitely many linear functionals whose maximum `N` is positive away from the origin,
so that `N ≤ 1` is a convex polyhedral ball.  A piecewise linear map of its boundary sphere extends
over the whole space by coning from the origin, and the extension is again piecewise linear: where
`f` is the affine map `a`, the extension is `x ↦ a.linear x + N x • a 0`, and `N` is a selection
among the `ℓ i`.  Hence two identifications of a ball that agree on the boundary differ by a
piecewise linear homeomorphism of the ball that fixes the boundary (the Alexander trick).

## Main definitions and results

* `DefectTQFT.polyGauge ℓ`: the maximum of the functionals.
* `DefectTQFT.coneExtend ℓ f`: the coned map.
-/

open Filter Topology Set

namespace DefectTQFT

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The maximum of finitely many linear functionals. -/
noncomputable def polyGauge (ℓ : ι → E →L[ℝ] ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ℓ i x

variable {ℓ : ι → E →L[ℝ] ℝ}

/-- The maximum is the value of one of the functionals. -/
theorem exists_polyGauge_eq (ℓ : ι → E →L[ℝ] ℝ) (x : E) : ∃ i, polyGauge ℓ x = ℓ i x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => ℓ i x
  exact ⟨i, hi⟩

/-- The maximum vanishes at the origin. -/
theorem polyGauge_zero (ℓ : ι → E →L[ℝ] ℝ) : polyGauge ℓ 0 = 0 := by simp [polyGauge]

/-- The maximum is continuous. -/
theorem continuous_polyGauge (ℓ : ι → E →L[ℝ] ℝ) : Continuous (polyGauge ℓ) :=
  Continuous.finset_sup'_apply _ fun i _ => (ℓ i).continuous

/-- The maximum is positively homogeneous. -/
theorem polyGauge_smul (ℓ : ι → E →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    polyGauge ℓ (c • x) = c * polyGauge ℓ x := by
  simp [polyGauge, Finset.mul₀_sup' hc]

open scoped Classical in
/-- A map of the sphere `polyGauge ℓ = 1`, coned from the origin. -/
noncomputable def coneExtend (ℓ : ι → E →L[ℝ] ℝ)
    (f : {x // polyGauge ℓ x = 1} → {x // polyGauge ℓ x = 1}) (x : E) : E :=
  if h : polyGauge ℓ ((polyGauge ℓ x)⁻¹ • x) = 1 then polyGauge ℓ x • (f ⟨_, h⟩).1 else 0

variable {f g : {x // polyGauge ℓ x = 1} → {x // polyGauge ℓ x = 1}}

/-- The point of the sphere below a point other than the origin. -/
theorem polyGauge_normalize (hℓ : ∀ x ≠ 0, 0 < polyGauge ℓ x) {x : E} (hx : x ≠ 0) :
    polyGauge ℓ ((polyGauge ℓ x)⁻¹ • x) = 1 := by
  rw [polyGauge_smul ℓ (inv_nonneg.2 (hℓ x hx).le), inv_mul_cancel₀ (hℓ x hx).ne']

/-- The coned map away from the origin. -/
theorem coneExtend_of_ne (hℓ : ∀ x ≠ 0, 0 < polyGauge ℓ x) {x : E} (hx : x ≠ 0) :
    coneExtend ℓ f x = polyGauge ℓ x • (f ⟨_, polyGauge_normalize hℓ hx⟩).1 := by
  rw [coneExtend, dif_pos]

/-- The coned map fixes the origin. -/
theorem coneExtend_zero : coneExtend ℓ f 0 = 0 := by
  simp [coneExtend, polyGauge_zero]

/-- The coned map extends the map of the sphere. -/
theorem coneExtend_coe (x : {x // polyGauge ℓ x = 1}) : coneExtend ℓ f x.1 = (f x).1 := by
  simp [coneExtend, x.2]

/-- The coned map keeps the gauge. -/
theorem polyGauge_coneExtend (hℓ : ∀ x ≠ 0, 0 < polyGauge ℓ x) (x : E) :
    polyGauge ℓ (coneExtend ℓ f x) = polyGauge ℓ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [coneExtend_zero]
  · rw [coneExtend_of_ne hℓ hx, polyGauge_smul ℓ (hℓ x hx).le,
      (f ⟨_, polyGauge_normalize hℓ hx⟩).2, mul_one]

/-- Coning respects composition. -/
theorem coneExtend_coneExtend (hℓ : ∀ x ≠ 0, 0 < polyGauge ℓ x) (hgf : ∀ s, g (f s) = s) (x : E) :
    coneExtend ℓ g (coneExtend ℓ f x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [coneExtend_zero, coneExtend_zero]
  · have hN : polyGauge ℓ (coneExtend ℓ f x) = polyGauge ℓ x := polyGauge_coneExtend hℓ x
    have hy : coneExtend ℓ f x ≠ 0 := by
      intro h
      rw [h, polyGauge_zero] at hN
      exact (hℓ x hx).ne hN
    have : (⟨_, polyGauge_normalize hℓ hy⟩ : {x // polyGauge ℓ x = 1}) =
        f ⟨_, polyGauge_normalize hℓ hx⟩ := by
      refine Subtype.ext ?_
      change (polyGauge ℓ (coneExtend ℓ f x))⁻¹ • coneExtend ℓ f x = _
      rw [hN, coneExtend_of_ne hℓ hx, inv_smul_smul₀ (hℓ x hx).ne']
    rw [coneExtend_of_ne hℓ hy, this, hgf, hN]
    exact smul_inv_smul₀ (hℓ x hx).ne' x

/-- The coned map is one of finitely many linear maps at every point, if the map of the sphere is
one of finitely many affine maps at every point. -/
theorem exists_finset_coneExtend (hℓ : ∀ x ≠ 0, 0 < polyGauge ℓ x) (A : Finset (E →ᵃ[ℝ] E))
    (hA : ∀ s, ∃ a ∈ A, (f s).1 = a s.1) :
    ∃ B : Finset (E →ₗ[ℝ] E), ∀ x, ∃ b ∈ B, coneExtend ℓ f x = b x := by
  classical
  refine ⟨insert 0 (Finset.image₂ (fun a i =>
    a.linear + (ℓ i).toLinearMap.smulRight (a 0)) A Finset.univ), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨_, Finset.mem_insert_self _ _, by rw [coneExtend_zero]; rfl⟩
  · obtain ⟨a, ha, hfa⟩ := hA ⟨_, polyGauge_normalize hℓ hx⟩
    obtain ⟨i, hi⟩ := exists_polyGauge_eq ℓ x
    refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image₂_of_mem ha (Finset.mem_univ i)), ?_⟩
    rw [coneExtend_of_ne hℓ hx, hfa, congrFun a.decomp]
    simp [smul_smul, mul_inv_cancel₀ (hi ▸ (hℓ x hx).ne'), hi]

variable [FiniteDimensional ℝ E]

/-- The coned map of a continuous map is continuous. -/
theorem continuous_coneExtend (hℓ : ∀ x ≠ 0, 0 < polyGauge ℓ x) (A : Finset (E →ᵃ[ℝ] E))
    (hA : ∀ s, ∃ a ∈ A, (f s).1 = a s.1) (hf : Continuous f) : Continuous (coneExtend ℓ f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨B, hB⟩ := exists_finset_coneExtend hℓ A hA
    obtain ⟨D, hD⟩ := (B.finite_toSet.image fun b : E →ₗ[ℝ] E => ‖b.toContinuousLinearMap‖).bddAbove
    rw [ContinuousAt, coneExtend_zero]
    refine squeeze_zero_norm (a := fun y => D * ‖y‖) (fun y => ?_) ?_
    · obtain ⟨b, hb, h⟩ := hB y
      rw [h]
      exact (b.toContinuousLinearMap.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hD ⟨b, hb, rfl⟩) (norm_nonneg y))
    · simpa using (tendsto_norm_zero (E := E)).const_mul D
  · have hne : ∀ y : {y : E // y ≠ 0}, polyGauge ℓ y.1 ≠ 0 := fun y => (hℓ y.1 y.2).ne'
    have hg : Continuous fun y : {y : E // y ≠ 0} => polyGauge ℓ y.1 :=
      (continuous_polyGauge ℓ).comp continuous_subtype_val
    have hn : Continuous fun y : {y : E // y ≠ 0} =>
        (⟨_, polyGauge_normalize hℓ y.2⟩ : {z // polyGauge ℓ z = 1}) :=
      ((hg.inv₀ hne).smul continuous_subtype_val).subtype_mk _
    have hc : ContinuousOn (coneExtend ℓ f) {y | y ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hg.smul (continuous_subtype_val.comp (hf.comp hn))).congr fun y =>
        (coneExtend_of_ne hℓ y.2).symm
    exact hc.continuousAt (isOpen_ne.mem_nhds hx)

end DefectTQFT
