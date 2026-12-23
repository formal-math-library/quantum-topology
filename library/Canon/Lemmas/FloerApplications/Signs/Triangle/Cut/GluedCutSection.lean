/-
Cut sections of a triangle and a disc moved apart and added.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.DeepZone
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# Sections moved apart and added at the top vertex

Two sections that vanish at the vertex to be glued, moved to their places, cut off and added, are
there just their sum, a good unknown if they are.  They are near the spliced section of two pieces
as soon as they are near the two zeros, uniformly in the length of the neck.

## Main results

* `FarFloer.Signs.exists_norm_shiftPair_sub_le`: the sum is near the spliced section.
* `FarFloer.Signs.exists_glued_cut_section`: the sum as a good unknown of the glued strip.
-/

open scoped ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleSections cornerPoint)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}

/-- Sections of the two pieces moved to their places, cut off and added. -/
abbrev shiftPair {T : ℝ} (hN : IsLongNeck C T) (η₁ : PuncturedSections d (hC false) p)
    (η₂ : PuncturedSections d (hC true) p) : PuncturedSections d (hN.isSpaced hC) p :=
  shiftSections (hN.isShiftCut_splice false) η₁ + shiftSections (hN.isShiftCut_splice true) η₂

/-- **Near the spliced section**, with one constant for all necks. -/
theorem exists_norm_shiftPair_sub_le {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, NormedSpace ℝ (G k)]
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)) :
    ∃ A, 1 ≤ A ∧ ∀ T ≥ (1 : ℝ), ∀ (hN : IsLongNeck C T) (η₁ : PuncturedSections d (hC false) p)
      (η₂ : PuncturedSections d (hC true) p),
      ‖shiftPair hN η₁ η₂ - gluedSection P hN‖ ≤
        A * (‖η₁ - (P false).sol‖ + ‖η₂ - (P true).sol‖) := by
  obtain ⟨c, hc1, hc⟩ := exists_glue_norm_le p (CR.realSubspace d) hC
  refine ⟨c, hc1, fun T hT hN η₁ η₂ => ?_⟩
  let f : PuncturedSections d (hC false) p →L[ℝ] PuncturedSections d (hN.isSpaced hC) p :=
    shiftSections (hN.isShiftCut_splice false)
  let g : PuncturedSections d (hC true) p →L[ℝ] PuncturedSections d (hN.isSpaced hC) p :=
    shiftSections (hN.isShiftCut_splice true)
  have h₁ : ‖f (η₁ - (P false).sol)‖ ≤ c * ‖η₁ - (P false).sol‖ :=
    f.le_of_opNorm_le (hc T hT hN false).2.2.1 _
  have h₂ : ‖g (η₂ - (P true).sol)‖ ≤ c * ‖η₂ - (P true).sol‖ :=
    g.le_of_opNorm_le (hc T hT hN true).2.2.1 _
  have e : shiftPair hN η₁ η₂ - gluedSection P hN =
      f (η₁ - (P false).sol) + g (η₂ - (P true).sol) := by
    rw [map_sub, map_sub, gluedSection, Fintype.sum_bool]
    show f η₁ + g η₂ - (g (P true).sol + f (P false).sol) = _
    abel
  rw [e, mul_add]
  exact norm_add_le_of_le h₁ h₂

variable (hC₁ : C false = {0}) (hC₂ : C true = ∅)
include hC₁ hC₂

/-- The representative of the pair is the spliced map of the representatives. -/
theorem rep_shiftPair {T : ℝ} (hN : IsLongNeck C T) (η₁ : PuncturedSections d (hC false) p)
    (η₂ : PuncturedSections d (hC true) p) :
    EqOn (rep (shiftPair hN η₁ η₂))
      (fun q => GLUA.preSection T (rep η₁) (rep η₂) (q + (0, -T))) FloerAnalysis.triangleStrip := by
  have e₁ : ∀ x : ℝ × ℝ, x + (0, -T) + (0, T) = x := fun x => by ext <;> simp
  have e₂ : ∀ x : ℝ × ℝ, x + (0, -T) + (0, -T) = moveTime (glueShift T true) x := fun x => by
    ext
    · simp [moveTime]
    · simp only [moveTime, glueShift, cond_true, Prod.snd_add]; ring
  rw [← puncturedStrip_glue hC₁ hC₂ T]
  refine eqOn_puncturedStrip_of_ae ?_ (continuousOn_rep _) ?_
  · filter_upwards [rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_splice false) η₁,
      rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_splice true) η₂] with x h₁ h₂
    simp only [shiftPair, map_add, Pi.add_apply, h₁, h₂, GLUA.preSection, e₁, e₂, spliceCut,
      cond_false, cond_true, Prod.snd_add, sub_eq_add_neg]
    simp [moveTime, glueShift]
  · rw [puncturedStrip_glue hC₁ hC₂ T]
    have hsnd : Continuous fun q : ℝ × ℝ => (q + (0, -T)).2 :=
      continuous_snd.comp (continuous_add_const _)
    refine ContinuousOn.add
      ((GLUA.isCutoff_leftCutoff.contDiff.continuous.comp hsnd).continuousOn.fun_smul ?_)
      ((GLUA.isCutoff_rightCutoff.contDiff.continuous.comp hsnd).continuousOn.fun_smul ?_)
    · simp only [e₁]
      exact (continuousOn_rep η₁).mono (by rw [hC₁, puncturedStrip_zero])
    · refine (continuousOn_rep η₂).comp (by fun_prop : Continuous fun q : ℝ × ℝ =>
        q + (0, -T) + (0, -T)).continuousOn fun q hq => ?_
      rw [puncturedStrip_disc hC₂]
      exact ⟨by simpa using hq.1.1, mem_univ _⟩

/-- **The glued cut section.**  Where the sections vanish at the ends to be glued the pair is their
sum, and it is a good unknown when the first is one and the second is smooth and vanishes late. -/
theorem exists_glued_cut_section {N : ℝ} (hN₁ : 1 ≤ N)
    (η₁ : PuncturedSections d (hC false) p) (η₂ : PuncturedSections d (hC true) p)
    (h₁ : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → rep η₁ q = 0)
    (hs₁ : rep η₁ ∈ triangleSections d)
    (h₂ : ∀ q ∈ HeegaardFloer.strip, N ≤ |q.2| → rep η₂ q = 0)
    (hs₂ : ContDiffOn ℝ ∞ (rep η₂) HeegaardFloer.strip) {T : ℝ} (hT : N + 2 ≤ T)
    (hN : IsLongNeck C T) :
    rep (shiftPair hN η₁ η₂) ∈ triangleSections d ∧
      (∀ q ∈ FloerAnalysis.triangleStrip, rep (shiftPair hN η₁ η₂) q =
        rep η₁ q + rep η₂ (q + (0, -(2 * T)))) := by
  have hsh : ∀ q ∈ FloerAnalysis.triangleStrip, q + (0, -(2 * T)) ∈ HeegaardFloer.strip :=
    fun q hq => ⟨by simpa using hq.1.1, mem_univ _⟩
  have hsum : ∀ q ∈ FloerAnalysis.triangleStrip, rep (shiftPair hN η₁ η₂) q =
      rep η₁ q + rep η₂ (q + (0, -(2 * T))) := fun q hq => by
    rw [rep_shiftPair hC₁ hC₂ hN η₁ η₂ hq]
    simp only [GLUA.preSection]
    rw [show q + (0, -T) + (0, T) = q by ext <;> simp,
      show q + (0, -T) + (0, -T) = q + (0, -(2 * T)) by ext <;> simp; ring]
    congr 1
    · by_cases hle : N ≤ |q.2|
      · rw [h₁ q hq (.inl hle), smul_zero]
      · rw [GLUA.leftCutoff_eq_one (by
          simp only [Prod.snd_add]; linarith [(abs_lt.1 (not_le.1 hle)).2]), one_smul]
    · by_cases hle : N ≤ |(q + (0, -(2 * T))).2|
      · rw [h₂ _ (hsh q hq) hle, smul_zero]
      · rw [GLUA.rightCutoff_eq_one (by
          have := (abs_lt.1 (not_le.1 hle)).1
          simp only [Prod.snd_add] at this ⊢; linarith), one_smul]
  refine ⟨⟨⟨fun q hq => rep_of_notMem _ fun h => hq ?_, ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := N) fun q hq hR => ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := 2 * T + N) fun q hq hR => ?_,
    ContactIndependence.convergesAtEnd_zero_of_eventually (R := max 1 (N + 1))
      fun q hq hR => ?_⟩, fun t => ?_⟩, hsum⟩
  · rw [puncturedStrip_glue hC₁ hC₂ T] at h
    exact h
  · refine ((ContDiffOn.add (hs₁.1.2.1) ((hs₂.comp (f := fun q : ℝ × ℝ => q + (0, -(2 * T)))
      (contDiff_id.add contDiff_const).contDiffOn fun q hq => hsh q hq))).congr fun q hq => ?_)
    exact hsum q hq
  · simp at hR
    have hqT : q ∈ FloerAnalysis.triangleStrip := ⟨hq, fun h => by
      rw [mem_singleton_iff.1 h] at hR; simp at hR; linarith⟩
    rw [hsum q hqT, h₁ q hqT (.inl (by linarith [neg_le_abs q.2])), h₂ _ (hsh q hqT) (by
      rw [le_abs]; right; simp only [Prod.snd_add]; linarith), add_zero]
  · simp at hR
    have hqT : q ∈ FloerAnalysis.triangleStrip := ⟨hq, fun h => by
      rw [mem_singleton_iff.1 h] at hR; simp at hR; linarith⟩
    rw [hsum q hqT, h₁ q hqT (.inl (by linarith [le_abs_self q.2])), h₂ _ (hsh q hqT) (by
      rw [le_abs]; left; simp only [Prod.snd_add]; linarith), add_zero]
  · simp at hR
    obtain ⟨hmem, hle⟩ := cornerCoord_cornerPoint_le hq (show q.2 ≤ -1 by linarith [hR.1])
    have hdeep : (cornerCoord (cornerPoint q)).2 ≤ -N := by linarith [hR.2]
    have hsmall := abs_lt.1
      (abs_snd_lt_of_cornerCoord_lt (show (cornerCoord (cornerPoint q)).2 < -(1 / 2) by linarith))
    show rep (shiftPair hN η₁ η₂) (cornerPoint q) = 0
    rw [hsum _ hmem, h₁ _ hmem (.inr hdeep), h₂ _ (hsh _ hmem) (by
      rw [le_abs]; right; simp only [Prod.snd_add]; linarith [hsmall.2]), add_zero]
  · exact ⟨fun k => (rep_mem_edge _ (.inl rfl) : _ ∈ CR.realSubspace d) k,
      fun k => (rep_mem_edge _ (.inr rfl) : _ ∈ CR.realSubspace d) k⟩

end FarFloer.Signs

end
