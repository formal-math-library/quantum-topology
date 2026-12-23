/-
Solutions of linear Cauchy-Riemann equations on the half-plane are smooth up to the edge.
-/
import Canon.Lemmas.BareCurves.Linear.Coordinates
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity

/-!
# Smoothness up to the edge

A continuous map on a piece of the half-plane that solves a linear Cauchy-Riemann equation with
smooth coefficients inside and is real on the edge is smooth up to the edge.

## Main results

* `BareCurves.contDiffWithinAt_of_equation`: this regularity.
-/

open Complex FloerAnalysis Filter Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {n : ℕ}

/-- **Smoothness up to the edge.** -/
theorem contDiffWithinAt_of_equation {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {b : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] Fin n → ℂ} {f v : ℝ × ℝ → Fin n → ℂ}
    (hb : ContDiffOn ℝ ∞ b (halfPlane ∩ V)) (hf : ContDiffOn ℝ ∞ f (halfPlane ∩ V))
    (hv : ContinuousOn v (halfPlane ∩ V)) (hr : ∀ t k, ((0 : ℝ), t) ∈ V → (v (0, t) k).im = 0)
    (hs : ContDiffOn ℝ ∞ v ({q | 0 < q.1} ∩ V)) (he : ∀ q ∈ {q : ℝ × ℝ | 0 < q.1} ∩ V,
      fderiv ℝ v q (1, 0) + I • fderiv ℝ v q (0, 1) + b q (v q) = f q) {q : ℝ × ℝ}
    (hq : q ∈ halfPlane ∩ V) : ContDiffWithinAt ℝ ∞ v halfPlane q ∧
      fderivWithin ℝ v halfPlane q (1, 0) + I • fderivWithin ℝ v halfPlane q (0, 1) + b q (v q) =
        f q := by
  have hpos : ∀ r : ℝ × ℝ, 0 < r.1 → halfPlane ∈ 𝓝 r := fun r hr => by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hr] with y hy
    exact le_of_lt hy
  have hVn : ∀ r ∈ halfPlane ∩ V, halfPlane ∩ V ∈ 𝓝[halfPlane] r := fun r hr =>
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hr.2))
  have h1 : ContDiffWithinAt ℝ ∞ v halfPlane q := by
    rcases (show 0 ≤ q.1 from hq.1).lt_or_eq with h0 | h0
    · exact ((hs q ⟨h0, hq.2⟩).contDiffAt (((isOpen_lt continuous_const
        continuous_fst).inter hV).mem_nhds ⟨h0, hq.2⟩)).contDiffWithinAt
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV q hq.2
      have ha : 0 < ε / 2 := half_pos hε
      have hmaps : MapsTo (fun p => q + p) (closedRect (ε / 2) (ε / 2)) (halfPlane ∩ V) :=
        fun p hp => ⟨show 0 ≤ q.1 + p.1 by rw [← h0, zero_add]; exact hp.1.1, hball (by
          rw [mem_ball_iff_norm, add_sub_cancel_left, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_lt, abs_lt]
          have h1 := hp.1
          have h2 := hp.2
          exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩)⟩
      have hopen : MapsTo (fun p => q + p) (openRect (ε / 2) (ε / 2)) ({r | 0 < r.1} ∩ V) :=
        fun p hp => ⟨show 0 < q.1 + p.1 by rw [← h0, zero_add]; exact hp.1.1,
          (hmaps ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).2⟩
      have hes : ContDiff ℝ ∞ fun p : ℝ × ℝ => q + p := contDiff_const.add contDiff_id
      obtain ⟨r, hr0, hsm⟩ := exists_contDiffOn_closedRect
        (P := ContinuousLinearMap.pi fun k => imCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k))
        (A := fun _ => I • ContinuousLinearMap.id ℝ (Fin n → ℂ))
        (B := fun x => f (q + x.1) - b (q + x.1) x.2) (u := fun p => v (q + p)) isOpen_univ ha ha
        contDiffOn_const ((hf.comp (hes.comp contDiff_fst).contDiffOn fun x hx => hmaps hx.1).sub
          ((hb.comp (hes.comp contDiff_fst).contDiffOn fun x hx => hmaps hx.1).clm_apply
            contDiffOn_snd))
        (fun x _ y => by simp [smul_smul]) (fun y h₁ h₂ => by
          funext k
          have h3 : (I • y) k = I * y k := rfl
          have h4 : ((I • y) k).im = 0 := congrFun h₂ k
          rw [h3] at h4
          exact Complex.ext (by simpa using h4) (congrFun h₁ k))
        (hv.comp hes.continuous.continuousOn hmaps) (mapsTo_univ _ _)
        (hs.comp hes.contDiffOn hopen) (fun p hp => by
          have h5 := he _ (hopen hp)
          have h6 : fderiv ℝ (fun p => v (q + p)) p = fderiv ℝ v (q + p) := fderiv_comp_add_left q
          simp only [dirDeriv, h6, smul_apply, ContinuousLinearMap.id_apply]
          exact eq_sub_of_add_eq h5)
        (fun t ht => by
          funext k
          have h5 : q + (0, t) = (0, q.2 + t) := by
            ext <;> simp [← h0]
          have h6 : q + (0, t) ∈ V := (hmaps (x := (0, t)) ⟨⟨le_rfl, ha.le⟩, ht⟩).2
          rw [h5] at h6
          rw [h5]
          exact hr _ k h6)
      have h7 : (fun y => y - q) ⁻¹' closedRect r r ∈ 𝓝[halfPlane] q := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hr0)]
          with y h8 h9
        rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_lt, abs_lt] at h9
        have h10 : 0 ≤ y.1 := h8
        exact ⟨⟨by rw [Prod.fst_sub, ← h0, sub_zero]; exact h10, h9.1.2.le⟩, h9.2.1.le, h9.2.2.le⟩
      have h8 : ContDiffWithinAt ℝ ∞ (fun p => v (q + p)) (closedRect r r)
          ((fun y => y - q) q) := by
        simp only [sub_self]
        exact hsm 0 ⟨⟨le_rfl, hr0.le⟩, by simp [hr0.le]⟩
      have h9 := (h8.comp (f := fun y => y - q) q (contDiff_id.sub contDiff_const).contDiffWithinAt
        (mapsTo_preimage _ _)).mono_of_mem_nhdsWithin h7
      simpa [Function.comp_def] using h9
  refine ⟨h1, ?_⟩
  have h2 := h1.fderivWithin_right (m := 0) uniqueDiffOn_halfPlane (by simp) hq.1
  have h3 : ContinuousWithinAt (fun r => fderivWithin ℝ v halfPlane r (1, 0) +
      I • fderivWithin ℝ v halfPlane r (0, 1) + b r (v r) - f r) halfPlane q :=
    (((h2.continuousWithinAt.clm_apply continuousWithinAt_const).add
      ((h2.continuousWithinAt.clm_apply continuousWithinAt_const).const_smul I)).add
        (((hb.continuousOn q hq).mono_of_mem_nhdsWithin (hVn q hq)).clm_apply
          ((hv q hq).mono_of_mem_nhdsWithin (hVn q hq)))).sub
            ((hf.continuousOn q hq).mono_of_mem_nhdsWithin (hVn q hq))
  have h4 := (h3.mono (s := {r | 0 < r.1} ∩ interior V) fun r hr => le_of_lt hr.1).mem_closure
    (mem_closure_interior hq.1 (hV.mem_nhds hq.2)) (t := {0}) fun r hr => by
      have h5 := he r ⟨hr.1, interior_subset hr.2⟩
      simp only [mem_singleton_iff]
      rw [fderivWithin_of_mem_nhds (hpos r hr.1), h5, sub_self]
  rw [closure_singleton, mem_singleton_iff] at h4
  exact sub_eq_zero.1 h4

end BareCurves

end
