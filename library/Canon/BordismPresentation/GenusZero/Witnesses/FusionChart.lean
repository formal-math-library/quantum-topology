/-
An axial chart of the outer piece of the fusion model.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.FusionChart.Knots
import Canon.Lemmas.BordismPresentation.GenusZero.LayerMap
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Surface.LegoGraph.Witnesses.FusionMove

/-!
# The chart of the outer piece

A homeomorphism of the plane commuting with conjugation carries the standard pair of pants onto
the outer piece of the fusion model, affinely on each hole and by doubling outside, and the
standard seams exactly onto the three seams of the fusion model in that piece.

## Main results

* `BordismPresentation.GenusZero.exists_fusionChart`.
-/

open Set Metric Surface
open scoped ComplexConjugate Topology

noncomputable section

namespace BordismPresentation.GenusZero

/-- The closed lower half of a round disc about the origin as a band. -/
theorem lowerDisc_eq_band {R : ℝ} (hR : 0 ≤ R) :
    {z : ℂ | ‖z‖ ≤ R ∧ z.im ≤ 0} =
      band (-R) R (fun x => -√(R ^ 2 - x ^ 2)) (fun _ => (0 : ℝ)) := by
  ext z
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  constructor
  · rintro ⟨hn, him⟩
    refine ⟨abs_le.1 ((Complex.abs_re_le_norm z).trans hn), ?_, him⟩
    have : -z.im ≤ √(R ^ 2 - z.re ^ 2) := by
      rw [Real.le_sqrt (by linarith)] <;> nlinarith [norm_nonneg z]
    linarith
  · rintro ⟨hx, h1, h2⟩
    refine ⟨?_, h2⟩
    have h3 : -z.im ≤ √(R ^ 2 - z.re ^ 2) := by linarith
    rw [Real.le_sqrt (by linarith) (by nlinarith [hx.1, hx.2])] at h3
    nlinarith [norm_nonneg z]

/-- The graph of an affine function over an interval is a segment. -/
theorem graph_affine_eq_segment {l r m q : ℝ} (hlr : l ≤ r) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc l r, f x = m * x + q) :
    (fun x => (⟨x, f x⟩ : ℂ)) '' Icc l r = segment ℝ (⟨l, f l⟩ : ℂ) ⟨r, f r⟩ := by
  rw [segment_eq_image, ← segment_eq_Icc hlr, segment_eq_image, image_image]
  refine image_congr fun t ht => ?_
  have hmem : (1 - t) • l + t • r ∈ Icc l r := by
    simp only [smul_eq_mul]
    constructor <;> nlinarith [ht.1, ht.2]
  apply Complex.ext
  · simp
  · show f ((1 - t) • l + t • r) = (((1 - t) • (⟨l, f l⟩ : ℂ)) + t • (⟨r, f r⟩ : ℂ)).im
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, hf _ hmem, hf l ⟨le_rfl, hlr⟩,
      hf r ⟨hlr, le_rfl⟩]
    simp only [smul_eq_mul]
    ring

/-- The graph of `K` over the image of an interval is the image of the graph of `k`. -/
theorem image_graph {F : ℂ → ℂ} {k K X : ℝ → ℝ} {l r l' r' : ℝ}
    (hX : X '' Icc l r = Icc l' r') (hF : ∀ x ∈ Icc l r, F ⟨x, k x⟩ = ⟨X x, K (X x)⟩) :
    F '' ((fun x => (⟨x, k x⟩ : ℂ)) '' Icc l r) = (fun x => (⟨x, K x⟩ : ℂ)) '' Icc l' r' := by
  rw [← hX, image_image, image_image]
  exact image_congr hF

/-- The map of the closed lower half discs. -/
theorem exists_halfChart :
    ∃ F : ℂ → ℂ, ContinuousOn F {z | ‖z‖ ≤ 2 ∧ z.im ≤ 0} ∧
      BijOn F {z | ‖z‖ ≤ 2 ∧ z.im ≤ 0} {z | ‖z‖ ≤ 4 ∧ z.im ≤ 0} ∧
      (∀ z : ℂ, ‖z‖ ≤ 2 ∧ z.im ≤ 0 → ((F z).im = 0 ↔ z.im = 0)) ∧
      (∀ z : ℂ, z.im ≤ 0 → ‖z‖ = 2 → F z = 2 * z) ∧
      (∀ z : ℂ, z.im ≤ 0 → ‖z + 1‖ ≤ 1 / 2 → F z = 4 * z + 3) ∧
      (∀ z : ℂ, z.im ≤ 0 → ‖z - 1‖ ≤ 1 / 2 → F z = z + 1) ∧
      F '' segment ℝ Planar.leftPoint Planar.rightPoint = FusionWitness.bent ∧
      F '' segment ℝ Planar.leftPoint Planar.outerPoint =
        segment ℝ Planar.fusionPoint (-4 * Complex.I) ∧
      F '' segment ℝ Planar.rightPoint Planar.outerPoint =
        segment ℝ (2 - Complex.I / 2) (-4 * Complex.I) := by
  have hI : ∀ x ∈ Icc (-2 : ℝ) 2, |x| ≤ 2 := fun x hx => abs_le.2 hx
  have hband : band (-2) 2 (pantsGraph 0) (pantsGraph 4) = {z | ‖z‖ ≤ 2 ∧ z.im ≤ 0} := by
    rw [lowerDisc_eq_band (by norm_num : (0 : ℝ) ≤ 2), show pantsGraph 4 = fun _ => 0 from rfl,
      show pantsGraph 0 = fun x => -√((2 : ℝ) ^ 2 - x ^ 2) by
        funext x; simp [pantsGraph, outerArc]; norm_num]
  have hband' : band (-4) 4 (pieceGraph 0) (pieceGraph 4) = {z | ‖z‖ ≤ 4 ∧ z.im ≤ 0} := by
    rw [lowerDisc_eq_band (by norm_num : (0 : ℝ) ≤ 4), show pieceGraph 4 = fun _ => 0 from rfl,
      show pieceGraph 0 = fun x => -√((4 : ℝ) ^ 2 - x ^ 2) by
        funext x; simp [pieceGraph, bigArc]; norm_num]
  obtain ⟨F, hc, hi, him, hF, hFt⟩ := exists_layerMap (a := -2) (b := 2) (a' := -4) (b' := 4)
    (k := pantsGraph) (K := pieceGraph) (X := moveAbscissa) (n := 4) (by norm_num)
    (fun i _ => continuous_pantsGraph i) (fun i _ => continuous_pieceGraph i)
    (fun i _ => ⟨(moveAbscissa_spec i).1, (moveAbscissa_spec i).2.1.strictMonoOn _,
      (moveAbscissa_spec i).2.2⟩)
    (fun i _ x hx => pantsGraph_le i (hI x hx)) (fun i _ x hx => pieceGraph_le i (abs_le.2 hx))
    (fun i hi x hx => (fusion_layer_eq_iff hi (hI x hx)).1)
    (fun i hi x hx => (fusion_layer_eq_iff hi (hI x hx)).2)
  rw [hband] at hc hi him
  rw [hband'] at him
  have hbij : BijOn F {z | ‖z‖ ≤ 2 ∧ z.im ≤ 0} {z | ‖z‖ ≤ 4 ∧ z.im ≤ 0} :=
    ⟨fun z hz => him.subset (mem_image_of_mem F hz), hi, him.symm.subset⟩
  have hre : ∀ {z : ℂ}, ‖z‖ ≤ 2 → z.re ∈ Icc (-2 : ℝ) 2 := fun h =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have himg : ∀ {i : ℕ} {l r l' r' : ℝ}, l ≤ r → moveAbscissa i l = l' → moveAbscissa i r = r' →
      moveAbscissa i '' Icc l r = Icc l' r' := fun {i} _ _ _ _ hlr e e' => by
    rw [(moveAbscissa_spec i).1.continuousOn.image_Icc_of_monotoneOn hlr
      ((moveAbscissa_spec i).2.1.monotone.monotoneOn _), e, e']
  obtain ⟨v1, v2, v3, v4, v5⟩ := moveAbscissa_values
  refine ⟨F, hc, hbij, fun z hz => ?_, fun z h hn => ?_, fun z h hn => ?_, fun z h hn => ?_,
    ?_, ?_, ?_⟩
  · have hx := hre hz.1
    constructor
    · intro h0
      have hmem : (F z).re ∈ moveAbscissa 4 '' Icc (-2) 2 := by
        rw [himg (by norm_num) (moveAbscissa_spec 4).2.2.1 (moveAbscissa_spec 4).2.2.2]
        exact abs_le.1 ((Complex.abs_re_le_norm _).trans (hbij.mapsTo hz).1)
      obtain ⟨x, hx, e⟩ := hmem
      have : F ⟨x, 0⟩ = F z := (hF 4 le_rfl x hx).trans (Complex.ext e h0.symm)
      have hxm : (⟨x, 0⟩ : ℂ) ∈ {z : ℂ | ‖z‖ ≤ 2 ∧ z.im ≤ 0} := by
        refine ⟨?_, le_rfl⟩
        rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.2 hx
      rw [← hi hxm hz this]
    · intro h0
      rw [show z = ⟨z.re, pantsGraph 4 z.re⟩ from Complex.ext rfl h0, hF 4 le_rfl _ hx]
      rfl
  · have hx := hre hn.le
    have hsq := Complex.sq_norm z
    rw [hn, Complex.normSq_apply] at hsq
    have e : z = ⟨z.re, pantsGraph 0 z.re⟩ := by
      refine Complex.ext rfl ?_
      show z.im = -outerArc z.re
      rw [outerArc, show 4 - z.re ^ 2 = (-z.im) ^ 2 by linarith, Real.sqrt_sq (by linarith),
        neg_neg]
    have hb : bigArc (2 * z.re) = 2 * outerArc z.re := by
      rw [bigArc, outerArc, show 16 - (2 * z.re) ^ 2 = 2 ^ 2 * (4 - z.re ^ 2) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [e, hF 0 (by norm_num) _ hx]
    apply Complex.ext
    · simp [moveAbscissa]
    · simp [moveAbscissa, pantsGraph, pieceGraph, hb]
  · -- the left hole
    have hsq := Complex.sq_norm (z + 1)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, add_zero] at hsq
    have hd : (z.re + 1) ^ 2 + z.im ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (z + 1)]
    have hx1 : -(3 / 2) ≤ z.re ∧ z.re ≤ -(1 / 2) := ⟨by nlinarith, by nlinarith⟩
    have hg : holeArc z.re = √(1 / 4 - (z.re + 1) ^ 2) := by
      rw [holeArc, abs_of_nonpos (by linarith), max_eq_right (by nlinarith),
        show (-z.re - 1) ^ 2 = (z.re + 1) ^ 2 by ring]
    have hX : moveAbscissa 3 z.re = 4 * z.re + 3 := by
      simp only [moveAbscissa, ramp]
      rw [max_eq_right (by linarith : 0 ≤ z.re + 3 / 2), max_eq_left (by linarith : z.re + 1 / 2 ≤ 0),
        max_eq_left (by linarith : z.re - 1 / 2 ≤ 0), max_eq_left (by linarith : z.re - 3 / 2 ≤ 0)]
      ring
    have hU : outerHoleArc (4 * z.re + 3) = 4 * holeArc z.re := by
      rw [outerHoleArc, max_eq_left (a := 4 - (4 * z.re + 3 + 1) ^ 2) (by nlinarith),
        max_eq_right (by nlinarith), hg,
        show 4 - (4 * z.re + 3 + 1) ^ 2 = 4 ^ 2 * (1 / 4 - (z.re + 1) ^ 2) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hle : -holeArc z.re ≤ z.im := by
      have : -z.im ≤ holeArc z.re := by
        rw [hg, Real.le_sqrt (by linarith) (by nlinarith)]; nlinarith
      linarith
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, he⟩ : z ∈ bandPoint (pantsGraph 3) (pantsGraph 4) ''
        (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) := by
      rw [bandPoint_image fun x hx => pantsGraph_le 3 (hI x hx)]
      exact ⟨⟨by linarith, by linarith⟩, hle, h⟩
    have hxe : x = z.re := congrArg Complex.re he
    subst hxe
    have him' := congrArg Complex.im he
    rw [← he, hFt 3 (by norm_num) _ hx t ht, he]
    simp only [bandPoint, pantsGraph, mul_zero, add_zero] at him'
    have e4 : moveAbscissa 4 z.re = 4 * z.re + 3 := hX
    apply Complex.ext
    · simp [bandPoint, hX, e4]; ring
    · simp only [bandPoint, hX, e4, pieceGraph, mul_zero, add_zero,
        show (1 - t) * (4 * z.re + 3) + t * (4 * z.re + 3) = 4 * z.re + 3 by ring, hU]
      simp
      nlinarith
  · -- the right hole
    have hsq := Complex.sq_norm (z - 1)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    have hd : (z.re - 1) ^ 2 + z.im ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (z - 1)]
    have hx1 : 1 / 2 ≤ z.re ∧ z.re ≤ 3 / 2 := ⟨by nlinarith, by nlinarith⟩
    have hg : holeArc z.re = √(1 / 4 - (z.re - 1) ^ 2) := by
      rw [holeArc, abs_of_nonneg (by linarith), max_eq_right (by nlinarith)]
    have hX : moveAbscissa 3 z.re = z.re + 1 := by
      simp only [moveAbscissa, ramp]
      rw [max_eq_right (by linarith : 0 ≤ z.re + 3 / 2),
        max_eq_right (by linarith : 0 ≤ z.re + 1 / 2),
        max_eq_right (by linarith : 0 ≤ z.re - 1 / 2), max_eq_left (by linarith : z.re - 3 / 2 ≤ 0)]
      ring
    have hU : outerHoleArc (z.re + 1) = holeArc z.re := by
      rw [outerHoleArc, max_eq_right (a := 4 - (z.re + 1 + 1) ^ 2) (by nlinarith),
        max_eq_right (by nlinarith), hg, show z.re + 1 - 2 = z.re - 1 by ring]
    have hle : -holeArc z.re ≤ z.im := by
      have : -z.im ≤ holeArc z.re := by
        rw [hg, Real.le_sqrt (by linarith) (by nlinarith)]; nlinarith
      linarith
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, he⟩ : z ∈ bandPoint (pantsGraph 3) (pantsGraph 4) ''
        (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) := by
      rw [bandPoint_image fun x hx => pantsGraph_le 3 (hI x hx)]
      exact ⟨⟨by linarith, by linarith⟩, hle, h⟩
    have hxe : x = z.re := congrArg Complex.re he
    subst hxe
    have him' := congrArg Complex.im he
    rw [← he, hFt 3 (by norm_num) _ hx t ht, he]
    simp only [bandPoint, pantsGraph, mul_zero, add_zero] at him'
    have e4 : moveAbscissa 4 z.re = z.re + 1 := hX
    apply Complex.ext
    · simp [bandPoint, hX, e4]; ring
    · simp only [bandPoint, hX, e4, pieceGraph, mul_zero, add_zero,
        show (1 - t) * (z.re + 1) + t * (z.re + 1) = z.re + 1 by ring, hU]
      simp
      nlinarith
  · -- the seam between the holes
    have g2 : ∀ x ∈ Icc (-1 : ℝ) 1, pantsGraph 2 x = 0 * x + -(1 / 2) := by
      intro x hx
      rcases lt_or_eq_of_le (abs_le.2 hx) with hl | hl
      · rw [(pants_inside hl).2.1]; ring
      · rw [(pants_outside hl.ge).2, holeArc_eq_half_iff.2 hl]; ring
    have ek : ∀ x ∈ Icc (-1 : ℝ) 2, pieceGraph 2 x = bentLine x := by
      intro x hx
      by_cases h' : -1 < x ∧ x < 2
      · exact (piece_inside h'.1 h'.2).2.1
      · have : x = -1 ∨ x = 2 := by
          rcases not_and_or.1 h' with h' | h'
          · exact Or.inl (le_antisymm (not_lt.1 h') hx.1)
          · exact Or.inr (le_antisymm hx.2 (not_lt.1 h'))
        rcases this with rfl | rfl <;>
          rw [(piece_outside (by norm_num)).2, outerHoleArc, bentLine] <;> norm_num
    have hseg : segment ℝ Planar.leftPoint Planar.rightPoint =
        (fun x => (⟨x, pantsGraph 2 x⟩ : ℂ)) '' Icc (-1) 1 := by
      rw [graph_affine_eq_segment (by norm_num) g2]
      congr 1 <;> apply Complex.ext <;>
        simp [g2, Planar.leftPoint, Planar.rightPoint]
    rw [hseg, image_graph (himg (by norm_num) v4 v5)
      fun x hx => hF 2 (by norm_num) x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ← FusionWitness.range_bentPath]
    ext z
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨⟨(X + 1) / 3, by linarith [hX.1], by linarith [hX.2]⟩, ?_⟩
      apply Complex.ext
      · simp [FusionWitness.bentPath]; ring
      · simp only [ek X hX, bentLine, FusionWitness.bentPath]
        congr 1
        ring
    · rintro ⟨⟨t, ht⟩, rfl⟩
      refine ⟨-1 + 3 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      apply Complex.ext
      · rfl
      · simp only [ek (-1 + 3 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, bentLine,
          FusionWitness.bentPath]
        congr 1
        ring
  · -- the seam to the left
    have g1 : ∀ x ∈ Icc (-1 : ℝ) 0, pantsGraph 1 x = -(3 / 2) * x + -2 := by
      intro x hx
      rcases lt_or_eq_of_le hx.1 with hl | hl
      · rw [(pants_inside (abs_lt.2 ⟨hl, by linarith [hx.2]⟩)).1, abs_of_nonpos hx.2]; ring
      · subst hl
        rw [(pants_outside (by norm_num)).1, holeArc_eq_half_iff.2 (by norm_num)]; norm_num
    have ek : ∀ x ∈ Icc (-1 : ℝ) 0, pieceGraph 1 x = -2 * x + -4 := by
      intro x hx
      rcases lt_or_eq_of_le hx.1 with hl | hl
      · rw [(piece_inside hl (by linarith [hx.2])).1, spokeLine,
          max_eq_left (by linarith [hx.2])]
        ring
      · subst hl
        rw [(piece_outside (by norm_num)).1, outerHoleArc]; norm_num
    have hseg : segment ℝ Planar.leftPoint Planar.outerPoint =
        (fun x => (⟨x, pantsGraph 1 x⟩ : ℂ)) '' Icc (-1) 0 := by
      rw [graph_affine_eq_segment (by norm_num) g1]
      congr 1 <;> apply Complex.ext <;>
        simp [g1, Planar.leftPoint, Planar.outerPoint] <;> norm_num
    rw [hseg, image_graph (himg (by norm_num) v1 v2)
      fun x hx => hF 1 (by norm_num) x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      graph_affine_eq_segment (by norm_num) ek]
    congr 1 <;> apply Complex.ext <;> simp [ek, Planar.fusionPoint] <;> norm_num
  · -- the seam to the right
    have g1 : ∀ x ∈ Icc (0 : ℝ) 1, pantsGraph 1 x = 3 / 2 * x + -2 := by
      intro x hx
      rcases lt_or_eq_of_le hx.2 with hl | hl
      · rw [(pants_inside (abs_lt.2 ⟨by linarith [hx.1], hl⟩)).1, abs_of_nonneg hx.1]; ring
      · subst hl
        rw [(pants_outside (by norm_num)).1, holeArc_eq_half_iff.2 (by norm_num)]; norm_num
    have ek : ∀ x ∈ Icc (0 : ℝ) 2, pieceGraph 1 x = 7 / 4 * x + -4 := by
      intro x hx
      rcases lt_or_eq_of_le hx.2 with hl | hl
      · rw [(piece_inside (by linarith [hx.1]) hl).1, spokeLine,
          max_eq_right (by linarith [hx.1])]
        ring
      · subst hl
        rw [(piece_outside (by norm_num)).1, outerHoleArc]; norm_num
    have hseg : segment ℝ Planar.rightPoint Planar.outerPoint =
        (fun x => (⟨x, pantsGraph 1 x⟩ : ℂ)) '' Icc 0 1 := by
      rw [graph_affine_eq_segment (by norm_num) g1, segment_symm]
      congr 1 <;> apply Complex.ext <;>
        simp [g1, Planar.rightPoint, Planar.outerPoint] <;> norm_num
    rw [hseg, image_graph (himg (by norm_num) v2 v3)
      fun x hx => hF 1 (by norm_num) x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      graph_affine_eq_segment (by norm_num) ek, segment_symm]
    congr 1 <;> apply Complex.ext <;> simp [ek] <;> norm_num

/-- **The chart of the outer piece.**  An orientation preserving homeomorphism of the plane
commuting with conjugation, affine on the two holes, doubling outside the disc of radius `2`,
which carries the standard seams onto the seams of the outer piece of the fusion model. -/
theorem exists_fusionChart :
    ∃ ω : ℂ ≃ₜ ℂ, (∀ z, IsOrientationPreservingAt ω z) ∧ (∀ z, ω (conj z) = conj (ω z)) ∧
      (∀ z : ℂ, 0 < z.im → 0 < (ω z).im) ∧ (∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → ω z = 4 * z + 3) ∧
      (∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → ω z = z + 1) ∧ (∀ z : ℂ, 2 ≤ ‖z‖ → ω z = 2 * z) ∧
      (fun A => ω '' A) '' Planar.standardSeams =
        {FusionWitness.bent, segment ℝ Planar.fusionPoint (-4 * Complex.I),
          segment ℝ (2 - Complex.I / 2) (-4 * Complex.I)} := by
  classical
  obtain ⟨F, hFc, hFb, hF0, hFout, hFl, hFr, s1, s2, s3⟩ := exists_halfChart
  set w : ℂ → ℂ := fun z => if 2 ≤ ‖z‖ then 2 * z else if z.im ≤ 0 then F z else conj (F (conj z))
    with hw
  have wout : ∀ z, 2 ≤ ‖z‖ → w z = 2 * z := fun z h => if_pos h
  have wlow : ∀ z : ℂ, ‖z‖ ≤ 2 → z.im ≤ 0 → w z = F z := by
    intro z hn h
    simp only [hw]
    split_ifs with h2
    · exact (hFout z h (le_antisymm hn h2)).symm
    · rfl
  have wreal : ∀ z : ℂ, ‖z‖ ≤ 2 → z.im = 0 → conj (F (conj z)) = F z := by
    intro z hn h
    have hz : conj z = z := Complex.ext (by simp) (by simp [h])
    rw [hz]
    exact Complex.ext (by simp) (by simp [(hF0 z ⟨hn, h.le⟩).2 h])
  have wup : ∀ z : ℂ, ‖z‖ ≤ 2 → 0 ≤ z.im → w z = conj (F (conj z)) := by
    intro z hn h
    simp only [hw]
    split_ifs with h2 h3
    · rw [hFout (conj z) (by simpa using h) (by rw [Complex.norm_conj]; exact le_antisymm hn h2)]
      rw [map_mul, Complex.conj_conj, Complex.conj_ofNat]
    · exact (wreal z hn (le_antisymm h3 h)).symm
    · rfl
  have wconj : ∀ z, w (conj z) = conj (w z) := by
    intro z
    by_cases h2 : 2 ≤ ‖z‖
    · rw [wout z h2, wout _ (by rwa [Complex.norm_conj]), map_mul, Complex.conj_ofNat]
    · rw [not_le] at h2
      have h2' : ‖conj z‖ ≤ 2 := by rw [Complex.norm_conj]; exact h2.le
      rcases le_total z.im 0 with h | h
      · rw [wlow z h2.le h, wup _ h2' (by simpa using h), Complex.conj_conj]
      · rw [wup z h2.le h, wlow _ h2' (by simpa using h), Complex.conj_conj]
  have hmapsIn : MapsTo w (closedBall 0 2) (closedBall 0 4) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    rcases le_total z.im 0 with h | h
    · rw [wlow z hz h]; exact (hFb.mapsTo ⟨hz, h⟩).1
    · rw [wup z hz h, Complex.norm_conj]
      exact (hFb.mapsTo (show conj z ∈ {z : ℂ | ‖z‖ ≤ 2 ∧ z.im ≤ 0} from
        ⟨by rwa [Complex.norm_conj], by simpa using h⟩)).1
  have mixed : ∀ {a b : ℂ}, ‖a‖ ≤ 2 → a.im ≤ 0 → ‖b‖ ≤ 2 → 0 ≤ b.im → w a = w b → a = b := by
    intro a b ha ha' hb hb' e
    have hm : conj b ∈ {z : ℂ | ‖z‖ ≤ 2 ∧ z.im ≤ 0} :=
      ⟨by rwa [Complex.norm_conj], by simpa using hb'⟩
    rw [wlow a ha ha', wup b hb hb'] at e
    have h1 := (hFb.mapsTo (show a ∈ {z : ℂ | ‖z‖ ≤ 2 ∧ z.im ≤ 0} from ⟨ha, ha'⟩)).2
    have h2 := (hFb.mapsTo hm).2
    have him := congrArg Complex.im e
    rw [Complex.conj_im] at him
    have hb0 : (F (conj b)).im = 0 := by linarith
    have hbz : b.im = 0 := by simpa using (hF0 _ hm).1 hb0
    rw [wreal b hb hbz] at e
    exact hFb.injOn ⟨ha, ha'⟩ ⟨hb, hbz.le⟩ e
  have hinjIn : InjOn w (closedBall 0 2) := by
    intro z hz z' hz' e
    rw [mem_closedBall, dist_zero_right] at hz hz'
    rcases le_total z.im 0 with h | h <;> rcases le_total z'.im 0 with h' | h'
    · rw [wlow z hz h, wlow z' hz' h'] at e
      exact hFb.injOn ⟨hz, h⟩ ⟨hz', h'⟩ e
    · exact mixed hz h hz' h' e
    · exact (mixed hz' h' hz h e.symm).symm
    · rw [wup z hz h, wup z' hz' h'] at e
      exact (starRingEnd ℂ).injective (hFb.injOn ⟨by rwa [Complex.norm_conj], by simpa using h⟩
        ⟨by rwa [Complex.norm_conj], by simpa using h'⟩ ((starRingEnd ℂ).injective e))
  have hinj : Function.Injective w := by
    have key : ∀ {a b : ℂ}, ‖a‖ ≤ 2 → 2 ≤ ‖b‖ → w a = w b → a = b := by
      intro a b ha hb e
      refine hinjIn (by simpa using ha) ?_ e
      have h4 : ‖w a‖ ≤ 4 := by simpa using hmapsIn (show a ∈ closedBall (0 : ℂ) 2 by simpa using ha)
      rw [e, wout b hb, norm_mul, Complex.norm_ofNat] at h4
      simpa using (by linarith : ‖b‖ ≤ 2)
    intro z z' e
    rcases le_total ‖z‖ 2 with h | h <;> rcases le_total ‖z'‖ 2 with h' | h'
    · exact hinjIn (by simpa using h) (by simpa using h') e
    · exact key h h' e
    · exact (key h' h e.symm).symm
    · rw [wout z h, wout z' h'] at e
      exact mul_left_cancel₀ two_ne_zero e
  have hsurjIn : closedBall (0 : ℂ) 4 ⊆ w '' closedBall 0 2 := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hy
    rcases le_total y.im 0 with h | h
    · obtain ⟨z, ⟨hz, hz'⟩, e⟩ := hFb.surjOn (show y ∈ {z : ℂ | ‖z‖ ≤ 4 ∧ z.im ≤ 0} from ⟨hy, h⟩)
      exact ⟨z, by simpa using hz, (wlow z hz hz').trans e⟩
    · obtain ⟨z, ⟨hz, hz'⟩, e⟩ := hFb.surjOn (show conj y ∈ {z : ℂ | ‖z‖ ≤ 4 ∧ z.im ≤ 0} from
        ⟨by rwa [Complex.norm_conj], by simpa using h⟩)
      refine ⟨conj z, by simpa using hz, ?_⟩
      rw [wup _ (by rwa [Complex.norm_conj]) (by simpa using hz'), Complex.conj_conj, e,
        Complex.conj_conj]
  have hc2 : ContinuousOn w (closedBall 0 2) := by
    have hlo : IsClosed {z : ℂ | ‖z‖ ≤ 2 ∧ z.im ≤ 0} :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le Complex.continuous_im continuous_const)
    have hhi : IsClosed {z : ℂ | ‖z‖ ≤ 2 ∧ 0 ≤ z.im} :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im)
    have hcov : closedBall (0 : ℂ) 2 =
        {z | ‖z‖ ≤ 2 ∧ z.im ≤ 0} ∪ {z | ‖z‖ ≤ 2 ∧ 0 ≤ z.im} := by
      ext z
      simp only [mem_closedBall, dist_zero_right, mem_union, mem_ofPred_eq]
      exact ⟨fun h => (le_total z.im 0).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩
    rw [hcov]
    refine (hFc.congr fun z hz => wlow z hz.1 hz.2).union_of_isClosed ?_ hlo hhi
    refine (Complex.continuous_conj.comp_continuousOn (hFc.comp
      Complex.continuous_conj.continuousOn fun z hz => ⟨?_, ?_⟩)).congr fun z hz => wup z hz.1 hz.2
    · rw [Complex.norm_conj]; exact hz.1
    · simpa using hz.2
  have hext : IsClosed {z : ℂ | 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hcont : Continuous w := by
    rw [← continuousOn_univ, show (univ : Set ℂ) = closedBall 0 2 ∪ {z | 2 ≤ ‖z‖} from
      (eq_univ_of_forall fun z => (le_total ‖z‖ 2).imp (fun h => by simpa using h) id).symm]
    exact hc2.union_of_isClosed ((by fun_prop : Continuous fun z : ℂ => 2 * z).continuousOn.congr
      fun z hz => wout z hz) isClosed_closedBall hext
  have hsurj : Function.Surjective w := by
    intro y
    by_cases h : ‖y‖ ≤ 4
    · obtain ⟨z, -, e⟩ := hsurjIn (show y ∈ closedBall (0 : ℂ) 4 by simpa using h)
      exact ⟨z, e⟩
    · have h' : 2 ≤ ‖y / 2‖ := by rw [norm_div, Complex.norm_ofNat]; linarith
      exact ⟨y / 2, (wout _ h').trans (mul_div_cancel₀ y two_ne_zero)⟩
  set e : ℂ ≃ ℂ := Equiv.ofBijective w ⟨hinj, hsurj⟩ with he
  have hinvc : Continuous e.symm := by
    have hin : ContinuousOn e.symm (closedBall 0 4) := by
      refine ((Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 2) hc2 hinjIn).mono
        hsurjIn).congr fun y hy => hinj ?_
      rw [Function.invFunOn_eq (hsurjIn hy)]
      exact e.apply_symm_apply y
    have hout : ContinuousOn e.symm {y | 4 ≤ ‖y‖} := by
      refine (by fun_prop : Continuous fun y : ℂ => y / 2).continuousOn.congr fun y hy => hinj ?_
      have h' : 2 ≤ ‖y / 2‖ := by
        rw [norm_div, Complex.norm_ofNat]; linarith [show (4 : ℝ) ≤ ‖y‖ from hy]
      rw [wout _ h', mul_div_cancel₀ y two_ne_zero]
      exact e.apply_symm_apply y
    rw [← continuousOn_univ, show (univ : Set ℂ) = closedBall 0 4 ∪ {y | 4 ≤ ‖y‖} from
      (eq_univ_of_forall fun z => (le_total ‖z‖ 4).imp (fun h => by simpa using h) id).symm]
    exact hin.union_of_isClosed hout isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
  refine ⟨⟨e, hcont, hinvc⟩, ?_, wconj, ?_, ?_, ?_, wout, ?_⟩
  · -- orientation
    intro z
    have h5 : IsOrientationPreservingAt w 5 := by
      refine (FusionWitness.isOrientationPreservingAt_double 5).congr
        (Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (show (2 : ℝ) < ‖(5 : ℂ)‖ by norm_num)) fun y hy => ?_)
      rw [wout y (le_of_lt hy)]
      rfl
    exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ hcont.continuousOn hinj.injOn
      isPreconnected_univ subset_rfl (mem_univ _) (mem_univ z) h5
  · intro z hz
    show 0 < (w z).im
    by_cases h2 : 2 ≤ ‖z‖
    · rw [wout z h2]; simpa using hz
    · rw [not_le] at h2
      have hm : conj z ∈ {z : ℂ | ‖z‖ ≤ 2 ∧ z.im ≤ 0} :=
        ⟨by rw [Complex.norm_conj]; exact h2.le, by simpa using hz.le⟩
      have hne : (F (conj z)).im ≠ 0 := fun e => hz.ne' (by simpa using (hF0 _ hm).1 e)
      rw [wup z h2.le hz.le, Complex.conj_im, neg_pos]
      exact lt_of_le_of_ne (hFb.mapsTo hm).2 hne
  · intro z hz
    show w z = _
    have hn : ‖z‖ ≤ 2 := by
      have := norm_sub_le (z + 1) 1
      rw [add_sub_cancel_right, norm_one] at this
      linarith
    rcases le_total z.im 0 with h | h
    · rw [wlow z hn h, hFl z h hz]
    · rw [wup z hn h, hFl _ (by simpa using h) (by
        rwa [show conj z + 1 = conj (z + 1) by simp, Complex.norm_conj])]
      simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofNat]
  · intro z hz
    show w z = _
    have hn : ‖z‖ ≤ 2 := by
      have := norm_add_le (z - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith
    rcases le_total z.im 0 with h | h
    · rw [wlow z hn h, hFr z h hz]
    · rw [wup z hn h, hFr _ (by simpa using h) (by
        rwa [show conj z - 1 = conj (z - 1) by simp, Complex.norm_conj])]
      simp only [map_add, map_one, Complex.conj_conj]
  · have hsub : ∀ {p q : ℂ}, ‖p‖ ≤ 2 → p.im ≤ 0 → ‖q‖ ≤ 2 → q.im ≤ 0 →
        w '' segment ℝ p q = F '' segment ℝ p q := by
      intro p q hp hp' hq hq'
      refine image_congr fun z hz => ?_
      have h1 : z ∈ closedBall (0 : ℂ) 2 := (convex_closedBall (0 : ℂ) 2).segment_subset
        (by simpa using hp) (by simpa using hq) hz
      exact wlow z (by simpa using h1)
        ((convex_halfSpace_im_le 0).segment_subset hp' hq' hz)
    have hp : ∀ p ∈ ({Planar.leftPoint, Planar.rightPoint, Planar.outerPoint} : Set ℂ),
        ‖p‖ ≤ 2 ∧ p.im ≤ 0 := by
      have h5 : ∀ p : ℂ, p.re * p.re + p.im * p.im ≤ 4 → ‖p‖ ≤ 2 := fun p h => by
        rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
        exact ⟨two_pos.le, by linarith⟩
      rintro p (rfl | rfl | rfl) <;> refine ⟨h5 _ ?_, ?_⟩ <;>
        norm_num [Planar.leftPoint, Planar.rightPoint, Planar.outerPoint]
    obtain ⟨l1, l2⟩ := hp Planar.leftPoint (by simp)
    obtain ⟨r1, r2⟩ := hp Planar.rightPoint (by simp)
    obtain ⟨o1, o2⟩ := hp Planar.outerPoint (by simp)
    show (fun A => w '' A) '' Planar.standardSeams = _
    simp only [Planar.standardSeams, image_insert_eq, image_singleton, hsub l1 l2 r1 r2,
      hsub l1 l2 o1 o2, hsub r1 r2 o1 o2, s1, s2, s3]

end BordismPresentation.GenusZero
