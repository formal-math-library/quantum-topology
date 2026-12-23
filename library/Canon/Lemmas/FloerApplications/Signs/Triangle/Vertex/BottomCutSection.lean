/-
Cut sections of a disc and a triangle moved apart and added at the first vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.GluedCutSection
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame

/-!
# Sections moved apart and added at the first vertex

Two sections that vanish at the vertex to be glued, the first on the strip without punctures and
the second on the triangle, moved to their places, cut off, added and read in the frame of the
triangle, are there the first moved back plus the second, a good unknown if they are.  They are
near the spliced section of two pieces as soon as they are near the two zeros, uniformly in the
length of the neck.

## Main results

* `FarFloer.Signs.exists_norm_frame_shiftPair_sub_le`: the sum is near the spliced section.
* `FarFloer.Signs.exists_glued_cut_section_bottom`: the sum as a good unknown of the triangle.
-/

open scoped ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleSections cornerPoint)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  (hC₁ : C false = ∅)

/-- **Near the spliced section**, in the frame of the triangle, with one constant for all necks. -/
theorem exists_norm_frame_shiftPair_sub_le {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, NormedSpace ℝ (G k)]
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)) :
    ∃ A ≥ (0 : ℝ), ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T) (η₁ : PuncturedSections d (hC false) p)
      (η₂ : PuncturedSections d (hC true) p),
      ‖frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂) -
          frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤
        A * (‖η₁ - (P false).sol‖ + ‖η₂ - (P true).sol‖) := by
  obtain ⟨A, hA1, hA⟩ := exists_norm_shiftPair_sub_le P
  obtain ⟨K, hK, hKle⟩ := exists_norm_frameSections_le (d := d) (p := p) (hC := hC) (j := true) hC₁
  refine ⟨K * A, mul_nonneg hK (by linarith), fun T hT hN η₁ η₂ => ?_⟩
  rw [← map_sub, mul_assoc]
  exact ((hKle T hN _).1).trans (mul_le_mul_of_nonneg_left (hA T hT hN η₁ η₂) hK)

variable (hC₂ : C true = {0})
include hC₂

/-- The representative of the pair in the frame is the spliced map of the representatives. -/
theorem rep_frame_shiftPair {T : ℝ} (hN : IsLongNeck C T) (η₁ : PuncturedSections d (hC false) p)
    (η₂ : PuncturedSections d (hC true) p) :
    EqOn (rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)))
      (fun q => GLUA.preSection T (rep η₁) (rep η₂) (q + (0, T))) FloerAnalysis.triangleStrip := by
  intro q hq
  rw [rep_frameSections]
  have himg := gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁
  have hmem : ∀ x ∈ puncturedStrip (gluePunctures C T),
      moveTime (glueShift T true) x ∈ FloerAnalysis.triangleStrip := fun x hx => by
    rw [← puncturedStrip_zero, ← hC₂]
    exact (moveTime_mem_puncturedStrip_iff himg x).2 hx
  have hq' : q + (0, glueShift T true) ∈ puncturedStrip (gluePunctures C T) := by
    rw [← moveTime_frame]
    exact (moveTime_mem_puncturedStrip_iff (image_translate_symm himg) q).2
      (by rwa [hC₂, puncturedStrip_zero])
  have hdisc : puncturedStrip (C false) = HeegaardFloer.strip := by simp [puncturedStrip, hC₁]
  refine ((eqOn_puncturedStrip_of_ae (g := fun x => spliceCut T false x.2 •
    rep η₁ (moveTime (glueShift T false) x) + spliceCut T true x.2 •
      rep η₂ (moveTime (glueShift T true) x)) ?_ (continuousOn_rep _) ?_) hq').trans ?_
  · filter_upwards [rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_splice false) η₁,
      rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_splice true) η₂] with x h₁ h₂
    simp only [shiftPair, map_add, Pi.add_apply, h₁, h₂]
  · have hc : ∀ k, Continuous fun x : ℝ × ℝ => spliceCut T k x.2 := fun k =>
      (isCutoff_spliceCut T k).contDiff.continuous.comp continuous_snd
    refine ContinuousOn.add ((hc false).continuousOn.fun_smul ?_)
      ((hc true).continuousOn.fun_smul ?_)
    · refine (continuousOn_rep η₁).comp
        (by unfold moveTime; fun_prop :
          Continuous (moveTime (glueShift T false))).continuousOn fun x hx => ?_
      rw [hdisc]
      exact ⟨by simpa [moveTime] using hx.1.1, mem_univ _⟩
    · refine (continuousOn_rep η₂).comp
        (by unfold moveTime; fun_prop :
          Continuous (moveTime (glueShift T true))).continuousOn fun x hx => ?_
      rw [hC₂, puncturedStrip_zero]
      exact hmem x hx
  · have e₁ : moveTime (glueShift T false) (q + (0, glueShift T true)) = q + (0, T) + (0, T) := by
      ext <;> simp [moveTime, glueShift]
      ring
    have e₂ : moveTime (glueShift T true) (q + (0, glueShift T true)) = q + (0, T) + (0, -T) := by
      ext <;> simp [moveTime, glueShift]
    simp only [GLUA.preSection, e₁, e₂]
    simp only [spliceCut, cond_false, cond_true, Prod.snd_add, glueShift,
      show q.2 + 2 * T - T = q.2 + T by ring]

/-- **The glued cut section.**  Where the sections vanish at the ends to be glued the pair is their
sum, and it is a good unknown when the second is one and the first is smooth and vanishes late. -/
theorem exists_glued_cut_section_bottom {N : ℝ} (hN₁ : 1 ≤ N)
    (η₁ : PuncturedSections d (hC false) p) (η₂ : PuncturedSections d (hC true) p)
    (h₁ : ∀ q ∈ HeegaardFloer.strip, N ≤ |q.2| → rep η₁ q = 0)
    (hs₁ : ContDiffOn ℝ ∞ (rep η₁) HeegaardFloer.strip)
    (h₂ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → rep η₂ q = 0)
    (hs₂ : rep η₂ ∈ triangleSections d) {T : ℝ} (hT : N + 2 ≤ T) (hN : IsLongNeck C T) :
    rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)) ∈ triangleSections d ∧
      (∀ q ∈ FloerAnalysis.triangleStrip,
        rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂)) q =
          rep η₁ (q + (0, 2 * T)) + rep η₂ q) := by
  have hsh : ∀ q ∈ FloerAnalysis.triangleStrip, q + (0, 2 * T) ∈ HeegaardFloer.strip :=
    fun q hq => ⟨by simpa using hq.1.1, mem_univ _⟩
  set g := rep (frameSections (j := true) hC hC₁ hN (shiftPair hN η₁ η₂))
  have hsum : ∀ q ∈ FloerAnalysis.triangleStrip, g q = rep η₁ (q + (0, 2 * T)) + rep η₂ q :=
    fun q hq => by
    simp only [g]
    rw [rep_frame_shiftPair hC₁ hC₂ hN η₁ η₂ hq]
    simp only [GLUA.preSection]
    rw [show q + (0, T) + (0, T) = q + (0, 2 * T) by ext <;> simp; ring,
      show q + (0, T) + (0, -T) = q by ext <;> simp]
    congr 1
    · by_cases hle : N ≤ |(q + (0, 2 * T)).2|
      · rw [h₁ _ (hsh q hq) hle, smul_zero]
      · rw [GLUA.leftCutoff_eq_one (by
          have := (abs_lt.1 (not_le.1 hle)).2
          simp only [Prod.snd_add] at this ⊢; linarith), one_smul]
    · by_cases hle : N ≤ |q.2|
      · rw [h₂ q hq (.inl hle), smul_zero]
      · rw [GLUA.rightCutoff_eq_one (by
          simp only [Prod.snd_add]; linarith [(abs_lt.1 (not_le.1 hle)).1]), one_smul]
  refine ⟨⟨⟨fun q hq => rep_of_notMem _ fun h => hq ?_, ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := 2 * T + N) fun q hq hR => ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := N) fun q hq hR => ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := max 1 (N + 1))
      fun q hq hR => ?_⟩, fun t => ?_⟩, hsum⟩
  · rw [hC₂, puncturedStrip_zero] at h
    exact h
  · refine ((ContDiffOn.add ((hs₁.comp (f := fun q : ℝ × ℝ => q + (0, 2 * T))
      (contDiff_id.add contDiff_const).contDiffOn fun q hq => hsh q hq))
      (hs₂.1.2.1)).congr fun q hq => ?_)
    exact hsum q hq
  · simp at hR
    have hqT : q ∈ FloerAnalysis.triangleStrip := ⟨hq, fun h => by
      rw [mem_singleton_iff.1 h] at hR; simp at hR; linarith⟩
    rw [hsum q hqT, h₂ q hqT (.inl (by linarith [neg_le_abs q.2])), h₁ _ (hsh q hqT) (by
      rw [le_abs]; right; simp only [Prod.snd_add]; linarith), add_zero]
  · simp at hR
    have hqT : q ∈ FloerAnalysis.triangleStrip := ⟨hq, fun h => by
      rw [mem_singleton_iff.1 h] at hR; simp at hR; linarith⟩
    rw [hsum q hqT, h₂ q hqT (.inl (by linarith [le_abs_self q.2])), h₁ _ (hsh q hqT) (by
      rw [le_abs]; left; simp only [Prod.snd_add]; linarith), add_zero]
  · simp at hR
    obtain ⟨hmem, hle⟩ := cornerCoord_cornerPoint_le hq (show q.2 ≤ -1 by linarith [hR.1])
    have hdeep : (cornerCoord (cornerPoint q)).2 ≤ -N := by linarith [hR.2]
    have hsmall := abs_lt.1
      (abs_snd_lt_of_cornerCoord_lt (show (cornerCoord (cornerPoint q)).2 < -(1 / 2) by linarith))
    show g (cornerPoint q) = 0
    rw [hsum _ hmem, h₂ _ hmem (.inr hdeep), h₁ _ (hsh _ hmem) (by
      rw [le_abs]; left; simp only [Prod.snd_add]; linarith [hsmall.1]), add_zero]
  · exact ⟨fun k => (rep_mem_edge _ (.inl rfl) : _ ∈ CR.realSubspace d) k,
      fun k => (rep_mem_edge _ (.inr rfl) : _ ∈ CR.realSubspace d) k⟩

end FarFloer.Signs

end
