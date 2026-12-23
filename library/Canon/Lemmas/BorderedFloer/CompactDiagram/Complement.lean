/-
What is left of a bordered diagram outside a disc is a diagram on a compact surface.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.Arcs
import Canon.Lemmas.BorderedFloer.CompactDiagram.Basic

/-!
# The compact diagram outside the disc

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.exists_isComplementOfDisc`: outside a round disc about the
  puncture a diagram with a complex structure is a diagram on a compact surface.
-/

open Filter Function Metric Module Set Topology
open BorderedFloer.Gluing HeegaardFloer
open scoped ComplexConjugate Manifold ContDiff Real

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- In the chart at the puncture the puncture is the centre. -/
theorem endChart_symm_ne_puncture {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < 1) :
    H.endChart.symm z ≠ H.puncture := fun h => h0 (by
  rw [← H.endChart.right_inv (mem_endChart_target H hz), h, H.endChart_spec.2.1])

/-- In the chart at the puncture the α-curves are the rays at the ends of the arcs. -/
theorem endChart_symm_mem_alphaSet_iff {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < 1) :
    H.endChart.symm z ∈ H.alphaSet ↔
      ∃ q, z = (‖z‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) := by
  have hs := H.endChart.map_target (mem_endChart_target H hz)
  have hp := endChart_symm_ne_puncture H h0 hz
  have hα : ∀ i, H.endChart.symm z ∉ range (H.alpha i) := fun i h =>
    (H.circle_spec.2.1 i).2.le_bot ⟨h, hs⟩
  simp only [AnalyticBorderedDiagram.alphaSet, mem_union, mem_singleton_iff, mem_iUnion, hp, hα,
    exists_false, false_or, H.arc_rays _ z (mem_ball_zero_iff.2 hz), h0]
  exact ⟨fun ⟨_, q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨_, q, rfl, h⟩⟩

/-- The chart at the puncture misses the β-circles. -/
theorem endChart_symm_notMem_betaSet {z : ℂ} (hz : ‖z‖ < 1) : H.endChart.symm z ∉ H.betaSet := by
  have hs := H.endChart.map_target (mem_endChart_target H hz)
  simp only [AnalyticBorderedDiagram.betaSet, mem_iUnion, not_exists]
  exact fun j h => (H.circle_spec.1 j).2.le_bot ⟨h, hs⟩

namespace AnalyticBorderedDiagram

/-- **The compact diagram.** Outside a round disc about the puncture a diagram with a complex
structure is a diagram on a compact surface. -/
theorem exists_isComplementOfDisc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ (D : CompactBorderedDiagram Z) (Φ : D.Surface → H.Surface), D.IsComplementOfDisc H r Φ := by
  obtain ⟨S, _, _, _, Φ, h⟩ := exists_isDiscComplement H hr
  obtain ⟨o, ho⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation H.Surface
  obtain ⟨rim, hrimsm, hrimb, hrim⟩ := h.exists_rim hr ho
  choose β hβ using fun j => h.exists_circle hr (H.circle_spec.1 j).1 (H.circle_spec.1 j).2
  choose α hα using fun i => h.exists_circle hr (H.circle_spec.2.1 i).1 (H.circle_spec.2.1 i).2
  choose a ha using fun i => h.exists_arc hr i
  have hoff : ∀ x, Φ x ∉ H.endChart.symm '' ball 0 r := fun x => h.range_eq.le (mem_range_self x)
  have hpn : ∀ x, Φ x ≠ H.puncture := fun x hx => hoff x ⟨0, mem_ball_self hr.1, by
    rw [hx, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]⟩
  have harc : ∀ i x, x ∈ a i '' Icc 0 1 ↔ Φ x ∈ range (H.arc i) := fun i x => by
    rw [← h.isEmbedding.injective.mem_set_image, (ha i).2.1]
    exact and_iff_left (hoff x)
  have hαr : ∀ i x, x ∈ range (α i) ↔ Φ x ∈ range (H.alpha i) := fun i x => by
    rw [← h.isEmbedding.injective.mem_set_image, ← range_comp, show Φ ∘ α i = H.alpha i from
      funext (hα i).2.2]
  have hβr : ∀ j x, x ∈ range (β j) ↔ Φ x ∈ range (H.beta j) := fun j x => by
    rw [← h.isEmbedding.injective.mem_set_image, ← range_comp, show Φ ∘ β j = H.beta j from
      funext (hβ j).2.2]
  refine ⟨{
      Surface := S
      orientation := h.orientation o
      alphaCount := H.alphaCount
      isOfType := h.isOfType hr
      beta := β
      alpha := α
      arc := a
      basepoint := rim 1
      circle_spec := ⟨fun j => ⟨(hβ j).1, (hβ j).2.1⟩, fun i => ⟨(hα i).1, (hα i).2.1⟩,
        fun j j' hj => disjoint_left.2 fun x h1 h2 =>
          (H.circle_spec.2.2.1 hj).le_bot ⟨(hβr j x).1 h1, (hβr j' x).1 h2⟩,
        fun i i' hi => disjoint_left.2 fun x h1 h2 =>
          (H.circle_spec.2.2.2 hi).le_bot ⟨(hαr i x).1 h1, (hαr i' x).1 h2⟩⟩
      arc_spec := ⟨fun i => ⟨(ha i).1.1, (ha i).1.2.1,
          fun t ht => ⟨fun h0 => ?_, (ha i).1.2.2.1 t ht⟩,
          (ha i).1.2.2.2.1, (ha i).1.2.2.2.2, fun i' => disjoint_left.2 fun x h1 h2 =>
            ((H.arc_spec.1 i).2.2.2 i').le_bot ⟨(harc i x).1 h1, (hαr i' x).1 h2⟩⟩,
        fun i i' hi => disjoint_left.2 fun x h1 h2 =>
          hpn x ((H.arc_spec.2 i i' hi).le ⟨(harc i x).1 h1, (harc i' x).1 h2⟩)⟩
      boundary_spec := ⟨rim, fun q => -H.angle q, hrimsm, hrimb, rfl, fun q q' hq =>
        neg_lt_neg (H.angle_spec.1 hq), fun q => ⟨neg_pos.2 (H.angle_spec.2 q).2,
          neg_lt.1 (H.angle_spec.2 q).1⟩, fun i s hs => (harc i _).trans ?_⟩
      transverse := ⟨fun i j s t he => ?_, fun i j s hs t he => ?_⟩
      connected := ⟨?_, ?_⟩ },
    Φ, ⟨h.contMDiff, h.isEmbedding.injective, fun x b hb => ?_⟩, h.range_eq, rfl,
    fun j t => (hβ j).2.2 t, fun i t => (hα i).2.2 t, fun i => (ha i).2.1, ?_⟩
  · obtain ⟨s, c, -, hc, hv, h1⟩ := (ha i).2.2 t ht
    have h2 : c • velocity (H.arc i) s = 0 := h1.symm.trans (by rw [h0]; exact map_zero _)
    exact (smul_ne_zero hc hv) h2
  · have hn : ‖(r : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
    have hz : (r : ℂ) * conj (Circle.exp s : ℂ) = r * Complex.exp (((-s : ℝ) : ℂ) * Complex.I) := by
      rw [Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg, neg_mul, mul_neg]
    have hr0 := Complex.ofReal_ne_zero.2 hr.1.ne'
    rw [hrim, hz, H.arc_rays i _ (mem_ball_zero_iff.2 (hn.trans_lt hr.2)), hn]
    refine (or_iff_right (mul_ne_zero hr0 (Complex.exp_ne_zero _))).trans
      (exists_congr fun q => and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    · exact neg_eq_iff_eq_neg.1 (EastInfinity.eq_angle_of_exp_eq (H := H)
        ⟨neg_lt_neg hs.2, neg_nonpos.2 hs.1⟩ (mul_left_cancel₀ hr0 h1))
    · rw [neg_eq_iff_eq_neg.2 h1]
  · obtain ⟨v, hv, hv'⟩ := h.exists_mem_range_mfderiv (hα i).1.contMDiff (hα i).2.2 s
    obtain ⟨w, hw, hw'⟩ := h.exists_mem_range_mfderiv (hβ j).1.contMDiff (hβ j).2.2 t
    refine h.sup_eq_top hv hw hv' (by rw [he]; exact hw') (H.transverse.1 i j s t ?_)
    rw [← (hα i).2.2, he, (hβ j).2.2]
  · obtain ⟨u, c, hu, hc, -, hv⟩ := (ha i).2.2 s hs
    obtain ⟨w, hw, hw'⟩ := h.exists_mem_range_mfderiv (hβ j).1.contMDiff (hβ j).2.2 t
    refine h.sup_eq_top ⟨(1 : ℝ), rfl⟩ hw hv (by rw [he]; exact hw') ?_
    have h1 := H.transverse.2 i j u t (by rw [← hu, he, (hβ j).2.2])
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
    exact mul_ne_zero hc h1
  · have h1 : (⋃ i, range (α i)) ∪ ⋃ i, a i '' Icc 0 1 = Φ ⁻¹' H.alphaSet := by
      ext x
      simp only [mem_union, mem_iUnion, hαr, harc, mem_preimage, AnalyticBorderedDiagram.alphaSet,
        mem_singleton_iff, hpn, false_or]
    rw [h1]
    refine h.isConnected_compl_preimage hr (Or.inl (Or.inl rfl)) H.connected.1
      fun z t hz ht htz => ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le ht).ne'
    have hn : ‖t • z‖ = t * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)]
    rw [endChart_symm_mem_alphaSet_iff H (smul_ne_zero (zero_lt_one.trans_le ht).ne' hz)
      (hn.trans_lt htz), endChart_symm_mem_alphaSet_iff H hz (by nlinarith [norm_nonneg z]), hn,
      Complex.real_smul, Complex.ofReal_mul]
    simp only [mul_assoc, mul_right_inj' ht0]
  · have h1 : ⋃ j, range (β j) = Φ ⁻¹' ({H.puncture} ∪ H.betaSet) := by
      ext x
      simp only [mem_union, mem_iUnion, hβr, mem_preimage, AnalyticBorderedDiagram.betaSet,
        mem_singleton_iff, hpn, false_or]
    rw [h1]
    refine h.isConnected_compl_preimage hr (Or.inl rfl) H.connected.2 fun z t hz ht htz => ?_
    have key : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → H.endChart.symm w ∉ {H.puncture} ∪ H.betaSet :=
      fun w hw hw1 => not_or.2
        ⟨endChart_symm_ne_puncture H hw hw1, endChart_symm_notMem_betaSet H hw1⟩
    exact iff_of_false (key _ (smul_ne_zero (zero_lt_one.trans_le ht).ne' hz) (by
      rwa [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)]))
      (key z hz (by nlinarith [norm_nonneg z]))
  · exact (h.orientation_eq_iff_mfderiv ho b rfl rfl).1 hb
  · refine (hrim 1).trans ?_
    simp

end AnalyticBorderedDiagram

end BorderedFloer
