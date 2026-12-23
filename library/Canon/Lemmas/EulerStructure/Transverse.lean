/-
Outward vectors are transverse to curves in the boundary.
-/
import Canon.EulerStructure.RelativeVectorField
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Transversality of outward vectors to the boundary

Let `c` be a map of a normed space into the boundary of a `C¹` manifold, differentiable at `p`,
and let `Z` be a vector at `c p` directed strictly out of the manifold.  The image of the
differential of `c` at `p` meets the line through `Z` in zero only.

* `SmoothEulerStructure.eq_zero_of_mfderiv_eq_smul_outward`: the statement.
* `SmoothEulerStructure.smul_outward_add_smul_mfderiv_ne_zero`: nontrivial combinations of `Z`
  and of a nonzero vector of the image do not vanish.
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold I 1 M] in
/-- Read in the preferred chart at `c p`, a map `c` of a normed space has at `p` the differential
`mfderiv c p`. -/
theorem hasFDerivAt_extChartAt_comp {c : F → M} {p : F} (hc : MDifferentiableAt 𝓘(ℝ, F) I c p) :
    HasFDerivAt (fun q => extChartAt I (c p) (c q))
      (mfderiv 𝓘(ℝ, F) I c p : F →L[ℝ] E) p := by
  have h1 := hc.hasMFDerivAt.2
  simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at h1
  exact h1.hasFDerivAt Filter.univ_mem

/-- A vector of the form `dc(a)`, for a map `c` into the boundary, is not a nonzero multiple of
a vector directed strictly out of the manifold: the curve `s ↦ c (p + s a)` would enter the
interior. -/
theorem eq_zero_of_mfderiv_eq_smul_outward {c : F → M} {p : F}
    (hc : MDifferentiableAt 𝓘(ℝ, F) I c p) (hb : ∀ q, c q ∈ I.boundary M)
    {Z : E} (hZ : IsOutward I (c p) Z) {a : F} {l : ℝ}
    (h : mfderiv 𝓘(ℝ, F) I c p a = l • Z) : l = 0 := by
  by_contra hl
  set x₀ : E := extChartAt I (c p) (c p)
  set ψ : F → E := fun q => extChartAt I (c p) (c q)
  let D : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) I c p
  have hD : HasFDerivAt ψ D p := hasFDerivAt_extChartAt_comp hc
  have hγ : HasDerivAt (fun s : ℝ => ψ (p + s • a)) (l • Z) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p + s • a) a 0 := by
      simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) a).const_add p
    have h2 : HasFDerivAt ψ D (p + (0 : ℝ) • a) := by
      simpa using hD
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : D a = l • Z := h
    rw [h4] at h3
    exact h3
  obtain ⟨t₀, ht₀, ht₀pos⟩ := (Eventually.and hZ self_mem_nhdsWithin).exists
  have ht₀' : (0 : ℝ) < t₀ := ht₀pos
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ ht₀
  -- the point of the curve at the parameter `-τ / l`, for small `τ > 0`
  have hT : Tendsto (fun τ : ℝ => -τ / l) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using ((continuous_neg.div_const l).tendsto (0 : ℝ))
  have hrem : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ‖ψ (p + (-τ / l) • a) - x₀ + τ • Z‖ ≤ r / (2 * t₀) * τ := by
    have hlo := (hasDerivAt_iff_isLittleO.1 hγ).def
      (show 0 < r / (2 * t₀) * |l| by positivity)
    filter_upwards [hT.eventually hlo, self_mem_nhdsWithin] with τ hτ hτpos
    have hτpos' : (0 : ℝ) < τ := hτpos
    have e1 : (-τ / l - 0) • l • Z = -(τ • Z) := by
      rw [smul_smul, sub_zero, div_mul_cancel₀ _ hl, neg_smul]
    rw [e1, sub_neg_eq_add, sub_zero, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos hτpos'] at hτ
    calc ‖ψ (p + (-τ / l) • a) - x₀ + τ • Z‖ ≤ r / (2 * t₀) * |l| * (τ / |l|) := by
          simpa [ψ, x₀] using hτ
      _ = r / (2 * t₀) * τ := by
          have : |l| ≠ 0 := abs_ne_zero.2 hl
          field_simp
  have hmem : ∀ᶠ τ in 𝓝[>] (0 : ℝ), c (p + (-τ / l) • a) ∈ (chartAt H (c p)).source := by
    have h1 : ContinuousAt (fun s : ℝ => c (p + s • a)) 0 := by
      refine ContinuousAt.comp ?_ (by fun_prop)
      simpa using hc.continuousAt
    exact hT.eventually (h1.eventually_mem ((chartAt H (c p)).open_source.mem_nhds
      (by simp)))
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ≤ t₀ :=
    nhdsWithin_le_nhds (Iic_mem_nhds ht₀')
  obtain ⟨τ, hτr, hτm, hτle, hτpos⟩ :=
    (hrem.and (hmem.and (hsmall.and self_mem_nhdsWithin))).exists
  have hτpos' : (0 : ℝ) < τ := hτpos
  set y : E := ψ (p + (-τ / l) • a)
  have hy : y ∈ interior (range I) := by
    have hz : x₀ + (t₀ / τ) • (y - x₀) ∈ interior (range I) := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have e2 : x₀ + (t₀ / τ) • (y - x₀) - (x₀ - t₀ • Z) = (t₀ / τ) • (y - x₀ + τ • Z) := by
        match_scalars <;> field_simp
        all_goals ring
      rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc t₀ / τ * ‖y - x₀ + τ • Z‖ ≤ t₀ / τ * (r / (2 * t₀) * τ) := by gcongr
        _ = r / 2 := by field_simp
        _ < r := by linarith
    have hx₀ : x₀ ∈ range I := extChartAt_target_subset_range (c p) (mem_extChartAt_target (c p))
    have h3 := I.convex_range.add_smul_sub_mem_interior hx₀ hz
      (t := τ / t₀) ⟨by positivity, (div_le_one ht₀').2 hτle⟩
    convert h3 using 1
    match_scalars <;> field_simp
    all_goals ring
  have hfront : y ∈ frontier ((chartAt H (c p)).extend I).target := by
    have h1 := (I.isBoundaryPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas H (c p)) hτm).1 (hb (p + (-τ / l) • a))
    simpa [y, ψ, extChartAt] using h1
  apply hfront.2
  rw [OpenPartialHomeomorph.extend_target, interior_inter]
  refine ⟨?_, hy⟩
  rw [((chartAt H (c p)).open_target.preimage I.continuous_symm).interior_eq]
  have hs : (chartAt H (c p)) (c (p + (-τ / l) • a)) ∈ (chartAt H (c p)).target :=
    (chartAt H (c p)).map_source hτm
  simpa [y, ψ] using hs

/-- A combination of a vector `Z` directed strictly out of the manifold and of a vector
`dc(a)`, for a map `c` into the boundary with injective differential at `p` and `a ≠ 0`, vanishes
only when both coefficients are zero. -/
theorem smul_outward_add_smul_mfderiv_ne_zero {c : F → M} {p : F}
    (hc : MDifferentiableAt 𝓘(ℝ, F) I c p) (hb : ∀ q, c q ∈ I.boundary M)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, F) I c p))
    {Z : TangentSpace I (c p)} (hZ : IsOutward I (c p) Z) {a : F} (ha : a ≠ 0) {s t : ℝ}
    (hst : s ≠ 0 ∨ t ≠ 0) : s • Z + t • mfderiv 𝓘(ℝ, F) I c p a ≠ 0 := by
  intro h0
  let D : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) I c p
  have h1 : D (t • a) = (-s) • (Z : E) := by
    rw [map_smul, neg_smul]
    exact eq_neg_of_add_eq_zero_right h0
  have hs : s = 0 := by simpa using eq_zero_of_mfderiv_eq_smul_outward hc hb hZ h1
  have ht : t ≠ 0 := hst.resolve_left (not_not.2 hs)
  rw [hs, neg_zero, zero_smul] at h1
  exact smul_ne_zero ht ha (hinj (h1.trans (map_zero D).symm))

end SmoothEulerStructure
