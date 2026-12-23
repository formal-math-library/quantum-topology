/-
Shifts of the points of a chart along one direction, cut off.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Shifts in a chart

In a chart a point is shifted along one vector by a cut-off amount, gradually in time.  If the
amount falls slower than at unit rate along the vector, the derivative of the shift is onto at every
time and every point is shifted to.

## Main definitions

* `Canon.chartShift`, `Canon.IsChartShift`

## Main results

* `Canon.exists_smoothLevelChart`: a smooth chart whose first component is a given submersion.
* `Canon.IsChartShift.surjective_mfderiv`, `Canon.IsChartShift.exists_preimage`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Where a smooth map is a submersion there is a chart, smooth both ways, whose first component
is that map. -/
theorem exists_smoothLevelChart [IsManifold (𝓡 3) ∞ N] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G)
    {p : N} (hp : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G p)) {k : ℕ}
    (hk : 3 - finrank ℝ V = k) :
    ∃ e : OpenPartialHomeomorph N (V × EuclideanSpace ℝ (Fin k)), p ∈ e.source ∧
      (∀ x ∈ e.source, (e x).1 = G x) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, V × EuclideanSpace ℝ (Fin k)) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, V × EuclideanSpace ℝ (Fin k)) (𝓡 3) ∞ e.symm e.target := by
  obtain ⟨L, e, hpe, -, -, hev, he, hei⟩ := Manifold.exists_submersionChart hG hp
  obtain ⟨B⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)) - finrank ℝ V))) =
      finrank ℝ (EuclideanSpace ℝ (Fin k)) by simp [← hk])
  set A := (ContinuousLinearEquiv.prodComm ℝ _ V).trans
    ((ContinuousLinearEquiv.refl ℝ V).prodCongr B)
  refine ⟨e.transHomeomorph A.toHomeomorph, hpe, fun x hx => ?_,
    A.contDiff.contMDiff.comp_contMDiffOn he, ?_⟩
  · show (A (e x)).1 = G x
    rw [hev x hx]
    simp [A, extChartAt, chartAt_self_eq]
  · exact hei.comp A.symm.contDiff.contMDiff.contMDiffOn fun v hv => hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The points of the source of a chart shifted along `d` by the amount `χ`, gradually in time. -/
def chartShift (e : OpenPartialHomeomorph N E) (χ : E → ℝ) (d : E) (t : ℝ) (x : N) : N :=
  if x ∈ e.source then e.symm (e x + (Real.smoothTransition t * χ (e x)) • d) else x

/-- A chart, smooth both ways, an amount with values in the unit interval and compact support in
its target and a vector such that the shift stays in the target and does not fold. -/
structure IsChartShift (e : OpenPartialHomeomorph N E) (χ : E → ℝ) (d : E) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, E) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ e.symm e.target
  contDiff : ContDiff ℝ ∞ χ
  mem_Icc : ∀ p, χ p ∈ Icc (0 : ℝ) 1
  hasCompactSupport : HasCompactSupport χ
  tsupport_subset : tsupport χ ⊆ e.target
  stays : ∀ p ∈ tsupport χ, ∀ r ∈ Icc (0 : ℝ) 1, p + r • d ∈ e.target
  slope : ∀ p, -1 < fderiv ℝ χ p d

namespace IsChartShift

variable {e : OpenPartialHomeomorph N E} {χ : E → ℝ} {d : E} (H : IsChartShift e χ d)
include H

/-- The shifted coordinates stay in the target. -/
theorem add_mem_target {p : E} (hp : p ∈ e.target) (t : ℝ) :
    p + (Real.smoothTransition t * χ p) • d ∈ e.target := by
  by_cases hs : p ∈ tsupport χ
  · exact H.stays p hs _ ⟨mul_nonneg (Real.smoothTransition.nonneg t) (H.mem_Icc p).1,
      mul_le_one₀ (Real.smoothTransition.le_one t) (H.mem_Icc p).1 (H.mem_Icc p).2⟩
  · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_smul, add_zero]
    exact hp

/-- In the source the shift is read in the chart. -/
theorem map_mem_source {x : N} (hx : x ∈ e.source) (t : ℝ) :
    chartShift e χ d t x ∈ e.source ∧
      e (chartShift e χ d t x) = e x + (Real.smoothTransition t * χ (e x)) • d := by
  rw [chartShift, if_pos hx]
  exact ⟨e.map_target (H.add_mem_target (e.map_source hx) t),
    e.right_inv (H.add_mem_target (e.map_source hx) t)⟩

omit H [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The shift is the identity up to the time zero. -/
theorem apply_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : N) : chartShift e χ d t x = x := by
  by_cases hx : x ∈ e.source
  · rw [chartShift, if_pos hx, Real.smoothTransition.zero_of_nonpos ht, zero_mul, zero_smul,
      add_zero, e.left_inv hx]
  · rw [chartShift, if_neg hx]

omit H [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The shift is constant from the time one on. -/
theorem apply_of_one_le {t : ℝ} (ht : 1 ≤ t) (x : N) :
    chartShift e χ d t x = chartShift e χ d 1 x := by
  simp only [chartShift, Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]

/-- The part of the manifold that is moved is closed. -/
theorem isClosed_image [T2Space N] : IsClosed (e.symm '' tsupport χ) :=
  (H.hasCompactSupport.isCompact.image_of_continuousOn
    (e.continuousOn_symm.mono H.tsupport_subset)).isClosed

omit H [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Outside the image of the support nothing moves. -/
theorem apply_eq_self {x : N} (hx : x ∉ e.symm '' tsupport χ) (t : ℝ) :
    chartShift e χ d t x = x := by
  by_cases hxs : x ∈ e.source
  · have h0 : χ (e x) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx ⟨e x, h, e.left_inv hxs⟩
    rw [chartShift, if_pos hxs, h0, mul_zero, zero_smul, add_zero, e.left_inv hxs]
  · rw [chartShift, if_neg hxs]

/-- Near a point outside the image of the support nothing moves. -/
theorem eventuallyEq_id [T2Space N] {x : N} (hx : x ∉ e.symm '' tsupport χ) (t : ℝ) :
    chartShift e χ d t =ᶠ[𝓝 x] id :=
  mem_of_superset (H.isClosed_image.isOpen_compl.mem_nhds hx) fun _ hy => apply_eq_self hy t

/-- The shift is smooth in time and point together. -/
theorem contMDiff [T2Space N] : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun p : ℝ × N => chartShift e χ d p.1 p.2 := by
  intro p
  by_cases hp : p.2 ∈ e.source
  · have hsrc : (univ : Set ℝ) ×ˢ e.source ∈ 𝓝 p :=
      (isOpen_univ.prod e.open_source).mem_nhds ⟨mem_univ _, hp⟩
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞ (fun q : ℝ × N => e q.2) p :=
      (H.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)).comp p contMDiffAt_snd
    have h2 : ContDiff ℝ ∞ fun z : ℝ × E => z.2 + (Real.smoothTransition z.1 * χ z.2) • d :=
      contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (H.contDiff.comp contDiff_snd)).smul contDiff_const)
    have h3 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × N => e q.2 + (Real.smoothTransition q.1 * χ (e q.2)) • d) p :=
      h2.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk_space h1)
    refine ((H.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds
      (H.add_mem_target (e.map_source hp) p.1))).comp p h3).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with q hq
    rw [chartShift, if_pos hq.2]
    rfl
  · have hx : p.2 ∉ e.symm '' tsupport χ := fun ⟨w, hw, h⟩ =>
      hp (h ▸ e.map_target (H.tsupport_subset hw))
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod H.isClosed_image.isOpen_compl).mem_nhds
      (⟨mem_univ _, hx⟩ : p ∈ univ ×ˢ (e.symm '' tsupport χ)ᶜ)] with q hq
    exact apply_eq_self hq.2 q.1

/-- Every point is shifted to, from a point on the line through it along the vector. -/
theorem exists_preimage (t : ℝ) (y : N) : ∃ x, chartShift e χ d t x = y ∧ (x = y ∨
    x ∈ e.source ∧ y ∈ e.source ∧ ∃ r ∈ Icc (0 : ℝ) 1, e x ∈ tsupport χ ∧ e y = e x + r • d) := by
  by_cases hy : y ∈ e.source
  swap
  · exact ⟨y, by rw [chartShift, if_neg hy], Or.inl rfl⟩
  set τ := Real.smoothTransition t
  set g : ℝ → ℝ := fun r => τ * χ (e y - r • d) - r
  have hg : Continuous g := (continuous_const.mul (H.contDiff.continuous.comp
    (continuous_const.sub (Continuous.smul (continuous_id : Continuous fun r : ℝ => r)
      continuous_const)))).sub continuous_id
  have hle : ∀ r : ℝ, τ * χ (e y - r • d) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg t) (H.mem_Icc _).1,
      mul_le_one₀ (Real.smoothTransition.le_one t) (H.mem_Icc _).1 (H.mem_Icc _).2⟩
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g 1) (g 0) from
      ⟨sub_nonpos.2 (hle 1).2, sub_nonneg.2 (hle 0).1⟩)
  have hr' : τ * χ (e y - r • d) = r := sub_eq_zero.1 hr0
  by_cases hs : e y - r • d ∈ tsupport χ
  · have ht : e y - r • d ∈ e.target := H.tsupport_subset hs
    refine ⟨e.symm (e y - r • d), ?_, Or.inr ⟨e.map_target ht, hy, r, hr, ?_⟩⟩
    · rw [chartShift, if_pos (e.map_target ht), e.right_inv ht, hr', sub_add_cancel,
        e.left_inv hy]
    · rw [e.right_inv ht]
      exact ⟨hs, (sub_add_cancel _ _).symm⟩
  · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero] at hr'
    rw [← hr', zero_smul, sub_zero] at hs
    refine ⟨y, apply_eq_self (fun ⟨w, hw, h⟩ => hs ?_) t, Or.inl rfl⟩
    rwa [← h, e.right_inv (H.tsupport_subset hw)]

/-- The derivative of the shift in the coordinates. -/
theorem fderiv_apply (t : ℝ) (p u : E) :
    fderiv ℝ (fun z => z + (Real.smoothTransition t * χ z) • d) p u =
      u + (Real.smoothTransition t * fderiv ℝ χ p u) • d := by
  have h : HasFDerivAt (fun z => z + (Real.smoothTransition t * χ z) • d)
      (ContinuousLinearMap.id ℝ E + (Real.smoothTransition t • fderiv ℝ χ p).smulRight d) p :=
    (hasFDerivAt_id p).add
      (((H.contDiff.differentiable (by simp) p).hasFDerivAt.const_mul _).smul_const d)
  rw [h.fderiv]
  rfl

/-- At no time does the shift fold. -/
theorem surjective_mfderiv [T2Space N] [IsManifold (𝓡 3) ∞ N] (t : ℝ) (x : N) :
    Surjective (mfderiv (𝓡 3) (𝓡 3) (chartShift e χ d t) x) := by
  by_cases hx : x ∈ e.source
  swap
  · rw [(H.eventuallyEq_id (fun ⟨w, hw, h⟩ =>
      hx (h ▸ e.map_target (H.tsupport_subset hw))) t).mfderiv_eq, mfderiv_id]
    exact surjective_id
  have hmd : e.MDifferentiable (𝓡 3) 𝓘(ℝ, E) :=
    ⟨H.contMDiffOn.mdifferentiableOn (by simp), H.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  set g : E → E := fun z => z + (Real.smoothTransition t * χ z) • d with hg
  have hgd : Differentiable ℝ g := differentiable_id.add
    (((H.contDiff.differentiable (by simp)).const_mul _).smul_const d)
  have ht : g (e x) ∈ e.target := H.add_mem_target (e.map_source hx) t
  have heq : chartShift e χ d t =ᶠ[𝓝 x] e.symm ∘ (g ∘ e) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [chartShift, if_pos hy]
    rfl
  have hge : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) (g ∘ e) x :=
    hgd.mdifferentiable.mdifferentiableAt.comp x (hmd.mdifferentiableAt hx)
  have hsur : Surjective (fderiv ℝ g (e x)) := by
    intro u
    set c := Real.smoothTransition t * fderiv ℝ χ (e x) d with hcd
    set b := Real.smoothTransition t * fderiv ℝ χ (e x) u with hbd
    have hc : (1 : ℝ) + c ≠ 0 := by
      rcases le_or_gt 0 (fderiv ℝ χ (e x) d) with h | h
      · linarith [mul_nonneg (Real.smoothTransition.nonneg t) h]
      · nlinarith [H.slope (e x), Real.smoothTransition.le_one t]
    refine ⟨u - (b / (1 + c)) • d, ?_⟩
    rw [hg, H.fderiv_apply t, map_sub, map_smul, smul_eq_mul, mul_sub, mul_left_comm, ← hcd, ← hbd,
      sub_add, ← sub_smul, sub_eq_self, smul_eq_zero]
    left
    field_simp
    ring
  rw [heq.mfderiv_eq, mfderiv_comp x (hmd.mdifferentiableAt_symm ht) hge]
  refine ((hmd.symm).mfderiv_surjective ht).comp ?_
  rw [mfderiv_comp x hgd.mdifferentiable.mdifferentiableAt (hmd.mdifferentiableAt hx)]
  rw [mfderiv_eq_fderiv]
  exact hsur.comp (hmd.mfderiv_surjective hx)

end IsChartShift

end Canon
