/-
A shear which makes the level line through a square straight.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.ClearPlane
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straight level lines

A function of the plane whose level line in the square `[-1, 1]²` is the axis has a level line which
a shear fixing the square makes straight in a larger square.

## Main results

* `DefectTQFT.FRS.exists_lineShear`: the shear.
-/

open Set Metric Filter Topology

noncomputable section

namespace DefectTQFT.FRS

/-- **The straight line.**  A function with the level line `u = 0` in the square `[-1, 1]²`, where
it decreases to the right, has a level line which a shear that fixes the square makes straight also
in a larger square. -/
theorem exists_lineShear {F : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hQ : Icc (-1) 1 ×ˢ Icc (-1) 1 ⊆ O) (hF : ContDiffOn ℝ 1 F O)
    (hline : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (F q = 1 ↔ q.1 = 0) ∧ (F q < 1 ↔ 0 < q.1))
    (hder : ∀ v ∈ Icc (-1 : ℝ) 1, fderiv ℝ F (0, v) (1, 0) < 0) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ v ∈ Icc (-1 : ℝ) 1, ψ v = 0) ∧ ∃ R > 1,
      ∀ q ∈ Icc (-R) R ×ˢ Icc (-R) R, (q.1 + ψ q.2, q.2) ∈ O ∧
        (F (q.1 + ψ q.2, q.2) = 1 ↔ q.1 = 0) ∧ (F (q.1 + ψ q.2, q.2) < 1 ↔ 0 < q.1) := by
  have hFc : ContinuousOn F O := hF.continuousOn
  have hdc : ContinuousOn (fun q => fderiv ℝ F q (1, 0)) O :=
    (hF.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  -- the strip where the function decreases
  obtain ⟨η₁, hη₁, h₁⟩ := exists_rect_subset (le_refl (0 : ℝ)) (by norm_num : (-1 : ℝ) ≤ 1)
    (hdc.isOpen_inter_preimage hO isOpen_Iio) fun q hq => by
      have h0 : q.1 = 0 := le_antisymm hq.1.2 hq.1.1
      refine ⟨hQ ⟨by rw [h0]; norm_num, hq.2⟩, ?_⟩
      have h := hder q.2 hq.2
      rwa [show ((0 : ℝ), q.2) = q from Prod.ext h0.symm rfl] at h
  set δ := min η₁ 1 / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min hη₁ one_pos)
  have hδη : δ < η₁ := by linarith [min_le_left η₁ 1, lt_min hη₁ one_pos]
  have hδ1 : δ < 1 := by linarith [min_le_right η₁ 1]
  -- its two sides
  obtain ⟨η₂, hη₂, h₂⟩ := exists_rect_subset hδ1.le (by norm_num : (-1 : ℝ) ≤ 1)
    (hFc.isOpen_inter_preimage hO isOpen_Iio) fun q hq => by
      have hq' : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩
      exact ⟨hQ hq', (hline q hq').2.2 (hδ0.trans_le hq.1.1)⟩
  obtain ⟨η₃, hη₃, h₃⟩ := exists_rect_subset (neg_le_neg hδ1.le) (by norm_num : (-1 : ℝ) ≤ 1)
    (hFc.isOpen_inter_preimage hO (isOpen_Ioi (a := 1))) fun q hq => by
      have hq' : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
      refine ⟨hQ hq', show 1 < F q from lt_of_not_ge fun h => ?_⟩
      have h0 : q.1 < 0 := by linarith [hq.1.2]
      rcases h.lt_or_eq with h | h
      · exact lt_asymm h0 ((hline q hq').2.1 h)
      · exact h0.ne ((hline q hq').1.1 h)
  set η := min η₁ (min η₂ η₃) with hη
  have hη0 : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  have hηle : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set J := Icc (-1 - η) (1 + η) with hJ
  have hO₁ : ∀ u ∈ Icc (-δ) δ, ∀ v ∈ J, (u, v) ∈ O ∧ fderiv ℝ F (u, v) (1, 0) < 0 :=
    fun u hu v hv => h₁ ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hv.1, hηle.1],
      by linarith [hv.2, hηle.1]⟩
  have hO₂ : ∀ u ∈ Icc δ (1 + η), ∀ v ∈ J, (u, v) ∈ O ∧ F (u, v) < 1 :=
    fun u hu v hv => h₂ ⟨⟨by linarith [hu.1], by linarith [hu.2, hηle.2.1]⟩,
      by linarith [hv.1, hηle.2.1], by linarith [hv.2, hηle.2.1]⟩
  have hO₃ : ∀ u ∈ Icc (-1 - η) (-δ), ∀ v ∈ J, (u, v) ∈ O ∧ 1 < F (u, v) :=
    fun u hu v hv => h₃ ⟨⟨by linarith [hu.1, hηle.2.2], by linarith [hu.2]⟩,
      by linarith [hv.1, hηle.2.2], by linarith [hv.2, hηle.2.2]⟩
  have hanti : ∀ v ∈ J, StrictAntiOn (fun u => F (u, v)) (Icc (-δ) δ) := fun v hv => by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hFc.comp (by fun_prop) fun u hu => (hO₁ u hu v hv).1) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu' := hO₁ u (Ioo_subset_Icc_self hu) v hv
    have hd : HasFDerivAt F (fderiv ℝ F (u, v)) (u, v) :=
      ((hF.contDiffAt (hO.mem_nhds hu'.1)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun u : ℝ => (u, v)) ((1 : ℝ), (0 : ℝ)) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    exact (hd.comp_hasDerivAt u hc).deriv.trans_lt hu'.2
  have hroot : ∀ v ∈ J, ∃ u ∈ Ioo (-δ) δ, F (u, v) = 1 := fun v hv => by
    have h1 := (hO₂ δ ⟨le_rfl, by linarith⟩ v hv).2
    have h2 := (hO₃ (-δ) ⟨by linarith, le_rfl⟩ v hv).2
    obtain ⟨u, hu, hFu⟩ := intermediate_value_Ioo' (by linarith : -δ ≤ δ)
      (hFc.comp (f := fun u : ℝ => (u, v)) (by fun_prop) fun u hu => (hO₁ u hu v hv).1) ⟨h1, h2⟩
    exact ⟨u, hu, hFu⟩
  choose! ψ₁ hψ₁ hψF using hroot
  have hψc : ContinuousOn ψ₁ J := fun v hv => by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    set a := max (-δ) (ψ₁ v - ε / 2) with ha
    set b := min δ (ψ₁ v + ε / 2) with hb
    have hψ := hψ₁ v hv
    have ha1 : a < ψ₁ v := max_lt hψ.1 (by linarith)
    have hb1 : ψ₁ v < b := lt_min hψ.2 (by linarith)
    have haI : a ∈ Icc (-δ) δ := ⟨le_max_left _ _, ha1.le.trans hψ.2.le⟩
    have hbI : b ∈ Icc (-δ) δ := ⟨hψ.1.le.trans hb1.le, min_le_left _ _⟩
    have hcont : ∀ u ∈ Icc (-δ) δ, ContinuousWithinAt (fun v => F (u, v)) J v := fun u hu =>
      (hFc.comp (f := fun v : ℝ => (u, v)) (s := J) (by fun_prop)
        fun v hv => (hO₁ u hu v hv).1) v hv
    have e1 : 1 < F (a, v) := by
      rw [← hψF v hv]
      exact hanti v hv haI (Ioo_subset_Icc_self hψ) ha1
    have e2 : F (b, v) < 1 := by
      rw [← hψF v hv]
      exact hanti v hv (Ioo_subset_Icc_self hψ) hbI hb1
    filter_upwards [(hcont a haI).eventually (lt_mem_nhds e1),
      (hcont b hbI).eventually (gt_mem_nhds e2), self_mem_nhdsWithin] with w h1 h2 hw
    have hw' := Ioo_subset_Icc_self (hψ₁ w hw)
    have h3 : a < ψ₁ w := by
      rw [← hψF w hw] at h1
      exact ((hanti w hw).lt_iff_gt hw' haI).1 h1
    have h4 : ψ₁ w < b := by
      rw [← hψF w hw] at h2
      exact ((hanti w hw).lt_iff_gt hbI hw').1 h2
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_right (-δ) (ψ₁ v - ε / 2)]
    · linarith [min_le_right δ (ψ₁ v + ε / 2)]
  set ψ : ℝ → ℝ := fun v => ψ₁ (max (-1 - η) (min (1 + η) v)) with hψdef
  have hclamp : ∀ v : ℝ, max (-1 - η) (min (1 + η) v) ∈ J := fun v =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψcont : Continuous ψ := hψc.comp_continuous (by fun_prop) hclamp
  have hψeq : ∀ v ∈ J, ψ v = ψ₁ v := fun v hv => by
    rw [hψdef]
    simp only [min_eq_right hv.2, max_eq_right hv.1]
  have hIJ : Icc (-1 : ℝ) 1 ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
  have hψ0 : ∀ v ∈ Icc (-1 : ℝ) 1, ψ v = 0 := fun v hv => by
    rw [hψeq v (hIJ hv)]
    have hm := hψ₁ v (hIJ hv)
    exact (hline (ψ₁ v, v) ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, hv⟩).1.1 (hψF v (hIJ hv))
  obtain ⟨η', hη', h'⟩ := exists_rect_subset (le_refl (0 : ℝ)) (by norm_num : (-1 : ℝ) ≤ 1)
    (U := univ ×ˢ (ψ ⁻¹' Ioo (-(η / 2)) (η / 2)))
    (isOpen_univ.prod (isOpen_Ioo.preimage hψcont)) fun q hq => ⟨mem_univ _, by
      show ψ q.2 ∈ Ioo (-(η / 2)) (η / 2)
      rw [hψ0 _ hq.2]
      constructor <;> linarith⟩
  refine ⟨ψ, hψcont, hψ0, 1 + min η' (η / 2), by linarith [lt_min hη' (half_pos hη0)],
    fun q hq => ?_⟩
  have hmin := lt_min hη' (half_pos hη0)
  have hm1 := min_le_left η' (η / 2)
  have hm2 := min_le_right η' (η / 2)
  have hv : q.2 ∈ J := ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hsmall : ψ q.2 ∈ Ioo (-(η / 2)) (η / 2) := (h' (⟨⟨by linarith, by linarith⟩,
    by linarith [hq.2.1], by linarith [hq.2.2]⟩ :
      ((0 : ℝ), q.2) ∈ Icc (0 - η') (0 + η') ×ˢ Icc (-1 - η') (1 + η'))).2
  have hψm : ψ q.2 ∈ Ioo (-δ) δ := by rw [hψeq _ hv]; exact hψ₁ _ hv
  have hψF' : F (ψ q.2, q.2) = 1 := by rw [hψeq _ hv]; exact hψF _ hv
  rcases lt_or_ge δ (q.1 + ψ q.2) with hlt | hle
  · have h := hO₂ (q.1 + ψ q.2) ⟨hlt.le, by linarith [hq.1.2, hsmall.2]⟩ q.2 hv
    have h0 : 0 < q.1 := by linarith [hψm.2]
    exact ⟨h.1, iff_of_false h.2.ne h0.ne', iff_of_true h.2 h0⟩
  rcases lt_or_ge (q.1 + ψ q.2) (-δ) with hlt | hge
  · have h := hO₃ (q.1 + ψ q.2) ⟨by linarith [hq.1.1, hsmall.1], hlt.le⟩ q.2 hv
    have h0 : q.1 < 0 := by linarith [hψm.1]
    exact ⟨h.1, iff_of_false h.2.ne' h0.ne, iff_of_false h.2.not_gt h0.not_gt⟩
  · have hw : q.1 + ψ q.2 ∈ Icc (-δ) δ := ⟨hge, hle⟩
    have hψI := Ioo_subset_Icc_self hψm
    refine ⟨(hO₁ _ hw _ hv).1, ?_, ?_⟩
    · rw [← hψF', (hanti _ hv).eq_iff_eq hw hψI]
      constructor <;> intro h <;> linarith
    · rw [← hψF']
      refine ((hanti _ hv).lt_iff_gt hw hψI).trans ?_
      constructor <;> intro h <;> linarith

end DefectTQFT.FRS

end
