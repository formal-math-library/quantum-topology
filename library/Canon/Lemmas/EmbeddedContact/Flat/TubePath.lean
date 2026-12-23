/-
Paths between orthonormal frames of contact forms, in the coordinates of narrow tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.NarrowBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.AdjustedFrame

/-!
# Paths of frames in tubes

Two contact forms have orthonormal frames that agree on the axis of a narrow tube.  The frames on
the segment between them can be adjusted.  The bounds for the adjusted frames depend only on those
for the two frames.

## Main results

* `EmbeddedContact.Flat.exists_tubePath`: the path in a tube.
-/

open Complex Filter Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Matrix

noncomputable section

namespace EmbeddedContact.Flat

/-- The data of a tube: the coordinate fields, the Reeb field and the form in the given frame; and
the frame, the Reeb field and the form of another contact form. -/
private abbrev TubeData : Type :=
  ((ℝ × ℂ →L[ℝ] Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) ×
    (Fin 3 → ℝ × ℂ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

private def oldData (q : TubeData) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  (q.1.2.1, q.1.2.2, fun i j => if i = j then 1 else 0)

private def newData (q : TubeData) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  frameData (fun i => q.1.1 (q.2.1 i)) q.2.2.1 q.2.2.2

/-- The standard values. -/
private def axisData : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  (![1, 0, 0], ![1, 0, 0], fun i j => if i = j then 1 else 0)

private theorem areaField_axisData : areaField axisData.1 axisData.2.2 = ![1, 0, 0] := by
  ext i
  fin_cases i <;> simp [areaField, axisData, cross_apply, dotProduct, Fin.sum_univ_three]

private theorem adjust_axisData :
    adjust axisData = (![1, 0, 0], fun i j => if i = j then 1 else 0) := by
  have h1 := adjustedFrame_eq (N := axisData.1) (B := axisData.2.1) (u := axisData.2.2)
    (by rw [areaField_axisData]; simp)
    (by simp [axisData, cross_apply, dotProduct, Fin.sum_univ_three])
  exact Prod.ext (h1.1.trans areaField_axisData) h1.2

private theorem eventually_isNearFrame :
    ∀ᶠ w in 𝓝 axisData, IsNearFrame w ∧ ContDiffAt ℝ ∞ adjust w := by
  have h1 : ∀ᶠ w in 𝓝 axisData, areaField w.1 w.2.2 ≠ 0 ∧ w.2.1 ⬝ᵥ w.1 ≠ 0 := by
    refine ((contDiff_areaField.continuous.comp (continuous_fst.prodMk (continuous_snd.comp
      continuous_snd))).continuousAt.eventually_ne (y := 0) ?_).and
        (ContinuousAt.eventually_ne (y := 0) ?_ ?_)
    · exact fun h => by simpa using congrFun (areaField_axisData.symm.trans h) 0
    · simp only [Matrix.vec3_dotProduct]
      fun_prop
    · simp [axisData]
  have h2 := (contDiffAt_adjust h1.self_of_nhds.1 h1.self_of_nhds.2).continuousAt
  have h3 : ∀ᶠ w in 𝓝 axisData, 1 / 2 < (Matrix.of (adjust w).2).det := by
    have h4 : Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) => (Matrix.of q.2).det :=
      continuous_snd.matrix_det
    refine (h4.continuousAt.comp h2).eventually_const_lt ?_
    rw [Function.comp_apply, adjust_axisData]
    exact one_half_lt_one.trans_eq (Matrix.det_one (n := Fin 3)).symm
  have h4 : ∀ᶠ w in 𝓝 axisData, ‖adjust w‖ < 2 := by
    refine h2.norm.eventually_lt_const ((congrArg norm adjust_axisData).trans_lt
      ((norm_prod_le_iff.2 ⟨?_, ?_⟩).trans_lt one_lt_two))
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      fin_cases i <;> simp
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      change ‖if i = j then (1 : ℝ) else 0‖ ≤ 1
      split_ifs <;> simp
  filter_upwards [h1, h3, h4] with w hw h3 h4
  exact ⟨⟨hw.1, hw.2, h3.le, h4.le⟩, contDiffAt_adjust hw.1 hw.2⟩

variable {q₀ : TubeData}

private theorem eventually_contDiffAt_newData (h2 : newData q₀ = axisData) :
    ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ newData q := by
  let X (q : TubeData) : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    (fun i => q.1.1 (q.2.1 i), q.2.2.1, q.2.2.2)
  have h3 : ContDiff ℝ ∞ X := by fun_prop
  have h4 : ContinuousAt (fun q => (X q).1 0 ⬝ᵥ ((X q).1 1 ⨯₃ (X q).1 2)) q₀ := by
    simp only [cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fun_prop
  have h5 : (X q₀).1 = axisData.2.2 := congrArg (fun w => w.2.2) h2
  filter_upwards [h4.eventually_ne (y := 0) (by
    rw [h5]
    simp [axisData, cross_apply, dotProduct])] with q hq
  exact (contDiffAt_frameData hq).comp q h3.contDiffAt

/-- The path in the data. -/
private def pathData (q : TubeData × ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  oldData q.1 + q.2 • (newData q.1 - oldData q.1)

private theorem contDiff_oldData : ContDiff ℝ ∞ oldData := by
  unfold oldData
  fun_prop

private theorem eventually_contDiffAt_pathData (h1 : oldData q₀ = axisData)
    (h2 : newData q₀ = axisData) (χ : ℝ) : ∀ᶠ q in 𝓝 (q₀, χ), IsNearFrame (pathData q) ∧
      ContDiffAt ℝ ∞ pathData q ∧ ContDiffAt ℝ ∞ adjust (pathData q) := by
  have h3 : ∀ᶠ q in 𝓝 (q₀, χ), ContDiffAt ℝ ∞ pathData q := by
    filter_upwards [continuousAt_fst.eventually (eventually_contDiffAt_newData h2)] with q hq
    have h4 : ContDiffAt ℝ ∞ (fun q : TubeData × ℝ => oldData q.1) q :=
      contDiff_oldData.contDiffAt.comp q contDiffAt_fst
    exact h4.add (contDiffAt_snd.smul ((hq.comp q contDiffAt_fst).sub h4))
  have h4 : pathData (q₀, χ) = axisData := by simp [pathData, h1, h2]
  filter_upwards [h3, h3.self_of_nhds.continuousAt.eventually (h4 ▸ eventually_isNearFrame)]
    with q hq h5
  exact ⟨h5.1, hq, h5.2⟩

private theorem eventually_tubeData (h1 : oldData q₀ = axisData)
    (h2 : newData q₀ = axisData) {c : ℝ} (hc : 0 < c) : ∀ᶠ q in 𝓝 q₀, ∀ χ ∈ Icc (0 : ℝ) 1,
      IsNearFrame (pathData (q, χ)) ∧ ‖newData q - oldData q‖ ≤ c ∧
        ‖fderiv ℝ adjust (pathData (q, χ)) (newData q - oldData q)‖ ≤ c := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun χ _ => ?_
  have h3 := eventually_contDiffAt_pathData h1 h2 χ
  have h4 : ContinuousAt (fun q : TubeData × ℝ => newData q.1 - oldData q.1) (q₀, χ) :=
    ContinuousAt.comp (g := fun q => newData q - oldData q) (f := Prod.fst)
      ((eventually_contDiffAt_newData h2).self_of_nhds.continuousAt.sub
        contDiff_oldData.continuous.continuousAt) continuousAt_fst
  have h5 : newData q₀ - oldData q₀ = 0 := by rw [h1, h2, sub_self]
  have h6 : ContinuousAt (fun q => fderiv ℝ adjust (pathData q) (newData q.1 - oldData q.1))
      (q₀, χ) := by
    refine ContinuousAt.clm_apply ?_ h4
    exact ((h3.self_of_nhds.2.2.fderiv_right (m := ∞) le_rfl).continuousAt).comp
      h3.self_of_nhds.2.1.continuousAt
  filter_upwards [h3, h4.norm.eventually_lt_const (u := c) (by simpa [h5] using hc),
    h6.norm.eventually_lt_const (u := c) (by simpa [h5] using hc)] with q h7 h8 h9
  exact ⟨h7.1, h8.le, h9.le⟩

/-- **The path of frames in a tube.** -/
theorem exists_tubePath {C₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) {L : ℝ × ℂ → ℝ × ℂ →L[ℝ] Fin 3 → ℝ}
    {v a : ℝ × ℂ → Fin 3 → ℝ} (hL : HasTubeBounds C₀ δ₀ ∅ L) (hv : HasTubeBounds C₀ δ₀ ∅ v)
    (ha : HasTubeBounds C₀ δ₀ ∅ a) (hL0 : ∀ t w, L (t, 0) w = ![w.1, w.2.re, w.2.im])
    (hv0 : ∀ t, v (t, 0) = ![1, 0, 0]) (ha0 : ∀ t, a (t, 0) = ![1, 0, 0]) (C : ℝ) :
    ∃ K, ∀ c > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (R : Finset ℝ) (E : Fin 3 → ℝ × ℂ → ℝ × ℂ)
      (v' a' : ℝ × ℂ → Fin 3 → ℝ), (∀ s ∈ R, 0 < s) → (∀ k, HasTubeBounds C δ R (E k)) →
      HasTubeBounds C δ R v' → HasTubeBounds C δ R a' →
      (∀ t, E 0 (t, 0) = (1, 0) ∧ E 1 (t, 0) = (0, 1) ∧ E 2 (t, 0) = (0, I)) →
      (∀ t, v' (t, 0) = ![1, 0, 0]) → (∀ t, a' (t, 0) = ![1, 0, 0]) →
      let w₀ (p : ℝ × ℂ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
        (v p, a p, fun i j => if i = j then 1 else 0)
      let w (p : ℝ × ℂ) := frameData (fun i => L p (E i p)) (v' p) (a' p) - w₀ p
      ∀ χ ∈ Icc (0 : ℝ) 1, HasTubeBounds K δ R (fun p => adjust (w₀ p + χ • w p)) ∧
        ∀ p : ℝ × ℂ, ‖p.2‖ < δ → IsNearFrame (w₀ p + χ • w p) ∧ ‖w p‖ ≤ c ∧
          ‖fderiv ℝ adjust (w₀ p + χ • w p) (w p)‖ ≤ c := by
  let q₀ : TubeData := ((L (0, 0), ![1, 0, 0], ![1, 0, 0]), ![(1, 0), (0, 1), (0, I)], ![1, 0, 0],
    ![1, 0, 0])
  have h1 : oldData q₀ = axisData := rfl
  have h2 : newData q₀ = axisData := by
    have h3 : (fun i => L (0, 0) (![(1, 0), (0, 1), (0, I)] i)) = axisData.2.2 := by
      ext i j
      rw [hL0]
      fin_cases i <;> fin_cases j <;> simp [axisData]
    have h4 := frameData_eq (N := axisData.1) (B := axisData.2.1) (X := axisData.2.2)
      (by simp [axisData, cross_apply, dotProduct])
    rw [areaField_axisData] at h4
    refine Eq.trans ?_ h4
    change frameData _ ![1, 0, 0] ![1, 0, 0] = _
    rw [h3]
    congr 1
    ext k
    fin_cases k <;> simp [axisData, dotProduct]
  obtain ⟨N, hN, K, hK⟩ := exists_hasTubeBounds_comp_of_isCompact (S := {q₀} ×ˢ Icc (0 : ℝ) 1)
    (G := fun q => adjust (pathData q)) (isCompact_singleton.prod isCompact_Icc)
    (eventually_nhdsSet_iff_forall.2 fun q hq => by
      obtain ⟨hq1, hq2⟩ := hq
      obtain ⟨q, χ⟩ := q
      obtain rfl : q = q₀ := hq1
      exact (eventually_contDiffAt_pathData h1 h2 χ).mono fun q h => h.2.2.comp q h.2.1)
    (max C₀ (max C 0))
  refine ⟨K, fun c hc => ?_⟩
  have h3 : ∀ᶠ q in 𝓝 q₀, ∀ χ ∈ Icc (0 : ℝ) 1, (q, χ) ∈ N :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun χ hχ =>
      mem_nhdsSet_iff_forall.1 hN (q₀, χ) ⟨rfl, hχ⟩
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (h3.and (eventually_tubeData h1 h2 hc))
  filter_upwards [Ioc_mem_nhdsGT hδ₀, Ioc_mem_nhdsGT (show 0 < r / (max C₀ (max C 0) + 1) by
    positivity)] with δ hδ hδr R E v' a' hR hE hv' ha' hE0 hv0' ha0' w₀ w χ hχ
  have hC0 : 0 ≤ max C₀ (max C 0) := (le_max_right C 0).trans (le_max_right _ _)
  have h4 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℂ → W}
      (hf : HasTubeBounds C₀ δ₀ ∅ f) : HasTubeBounds (max C₀ (max C 0)) δ R f :=
    hf.mono_of_subset (le_max_left _ _) hδ.2 (Finset.empty_subset R) hR
  have h5 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℂ → W}
      (hf : HasTubeBounds C δ R f) : HasTubeBounds (max C₀ (max C 0)) δ R f :=
    hf.mono_of_subset ((le_max_left _ _).trans (le_max_right _ _)) le_rfl subset_rfl hR
  let f (p : ℝ × ℂ) : TubeData := ((L p, v p, a p), (fun k => E k p), v' p, a' p)
  have hf : HasTubeBounds (max C₀ (max C 0)) δ R f :=
    ((h4 hL).prodMk ((h4 hv).prodMk (h4 ha))).prodMk
      ((hasTubeBounds_pi fun k => h5 (hE k)).prodMk ((h5 hv').prodMk (h5 ha')))
  have hf0 (t : ℝ) : f (t, 0) = q₀ := by
    have h6 : L (t, 0) = L (0, 0) := ContinuousLinearMap.ext fun w => by rw [hL0, hL0]
    have h7 : (fun k => E k (t, 0)) = ![(1, 0), (0, 1), (0, I)] := funext fun k => by
      fin_cases k
      exacts [(hE0 t).1, (hE0 t).2.1, (hE0 t).2.2]
    simp only [f, q₀, h6, h7, hv0, ha0, hv0', ha0']
  have h6 (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) := hr' (y := f p) <| by
    rw [dist_eq_norm, ← hf0 p.1]
    refine (hf.norm_sub_le hp).trans_lt ?_
    have h7 := (le_div_iff₀ (by positivity)).1 (hp.le.trans hδr.2)
    have h8 : 0 < ‖p.2‖ ∨ ‖p.2‖ = 0 := (norm_nonneg p.2).lt_or_eq.imp id Eq.symm
    rcases h8 with h8 | h8
    · linarith
    · rwa [h8, mul_zero]
  exact ⟨hK δ R (fun p => (f p, χ)) hR (fun p hp => (h6 p hp).1 χ hχ)
    (hf.prodMk (hasTubeBounds_const hC0 hR χ)), fun p hp => (h6 p hp).2 χ hχ⟩

end EmbeddedContact.Flat
