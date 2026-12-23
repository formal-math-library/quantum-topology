/-
The symmetry of order three of the lower half of the standard pair of pants.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation.Disc

/-!
# Turning the lower half of the standard pair of pants

The lower half of the standard pair of pants is mapped onto itself so that the three lowest points
are permuted cyclically, the triangle between them goes to itself by an affine map, and the edge is
turned by a given symmetry of order three: translations and reflected scalings of the half circles,
affine maps of the three segments on the real axis.

## Main results

* `BordismPresentation.GenusZero.boundaryTurn`: the symmetry of the edge.
* `BordismPresentation.GenusZero.exists_halfTurn`.
-/

open Set Metric

noncomputable section

namespace BordismPresentation.GenusZero

open Surface.Planar (pantsHoles holedDisc)

/-- The lower half of the standard pair of pants. -/
def lowerHalf : Set ℂ :=
  {z | z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0}

/-- The closed triangle spanned by the lowest points of the standard pair of pants. -/
def seamTriangle : Set ℂ :=
  {z | |z.re| ≤ 1 ∧ 3 / 2 * |z.re| - 2 ≤ z.im ∧ z.im ≤ -(1 / 2)}

/-- The affine map which permutes the vertices of the triangle of the standard seams. -/
def seamTurn (z : ℂ) : ℂ :=
  ⟨-z.re / 2 - z.im - 1, 3 / 4 * z.re - z.im / 2 - 3 / 2⟩

/-- The three segments of the standard pair of pants on the real axis. -/
def axisPart : Set ℂ :=
  Complex.ofReal '' (Icc (-2) (-(3 / 2)) ∪ Icc (-(1 / 2)) (1 / 2) ∪ Icc (3 / 2) 2)

theorem axisPart_eq : axisPart = {z | z ∈ lowerHalf ∧ z.im = 0} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hg : holeArc x = 0 := by
      rw [holeArc, max_eq_left, Real.sqrt_zero]
      rcases hx with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
      · rw [abs_of_nonpos (by linarith)]; nlinarith
      · rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_nonpos h]; nlinarith
      · rw [abs_of_nonneg (by linarith)]; nlinarith
    have hr : x ∈ Icc (-2 : ℝ) 2 := by
      rcases hx with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩ <;> constructor <;> linarith
    have := mem_lower_iff (z := (x : ℂ)).2 ⟨by simpa using hr,
      by simpa using outerArc_nonneg x, by simp [hg]⟩
    exact ⟨this, by simp⟩
  · rintro ⟨hz, him⟩
    obtain ⟨hr, -, hg⟩ := mem_lower_iff.1 hz
    rw [him] at hg
    have hg' : holeArc z.re ≤ 0 := by linarith
    rw [holeArc_le_iff le_rfl] at hg'
    refine ⟨z.re, ?_, Complex.ext rfl (by simpa using him.symm)⟩
    rcases le_total 0 z.re with h | h
    · rw [abs_of_nonneg h] at hg'
      by_cases h1 : z.re ≤ 1 / 2
      · exact Or.inl (Or.inr ⟨by linarith, h1⟩)
      · exact Or.inr ⟨by nlinarith [not_le.1 h1], hr.2⟩
    · rw [abs_of_nonpos h] at hg'
      by_cases h1 : -(1 / 2) ≤ z.re
      · exact Or.inl (Or.inr ⟨h1, by linarith⟩)
      · exact Or.inl (Or.inl ⟨hr.1, by nlinarith [not_le.1 h1]⟩)

/-- The values of a map carrying one slice parametrisation to the other on the upper edge. -/
theorem chart_upperEdge {F : ℂ → ℂ}
    (hPQ : ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3,
      F (slice id pantsKnot p) = slice abscissa discKnot p) :
    ∀ x ∈ Icc (-2 : ℝ) 2, F ⟨x, -holeArc x⟩ = arcPoint (abscissa x) := by
  intro x hx
  have := hPQ (x, 3) ⟨hx, by norm_num, le_rfl⟩
  simpa [slice, height_three, pantsKnot, discKnot, arcPoint] using this

theorem ofReal_mem_axisPart {x : ℝ} (hx : (x : ℂ) ∈ axisPart) :
    x ∈ Icc (-2 : ℝ) 2 ∧ (x : ℂ) = ⟨x, -holeArc x⟩ := by
  rw [axisPart_eq] at hx
  obtain ⟨hr, hlo, hhi⟩ := mem_lower_iff.1 hx.1
  rw [Complex.ofReal_im, Complex.ofReal_re] at hhi
  have : holeArc x = 0 := le_antisymm (by linarith) (holeArc_nonneg x)
  exact ⟨by simpa using hr, Complex.ext rfl (by simp [this])⟩

/-- On the triangle of the standard seams the chart is affine. -/
theorem chart_seamTriangle {F : ℂ → ℂ}
    (hPQ : ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3,
      F (slice id pantsKnot p) = slice abscissa discKnot p) :
    ∀ z ∈ seamTriangle, F z = ⟨√3 * z.re, 2 * z.im + 2⟩ ∧ z ∈ lowerHalf := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  rintro z ⟨hre, hlo, hhi⟩
  have hx : z.re ∈ Icc (-2 : ℝ) 2 := abs_le.1 (hre.trans (by norm_num))
  set x := z.re with hxd
  have hg := holeArc_le_half x
  have hξx : abscissa x = √3 * x := abscissa_eq_of_abs_le hre
  have hF1 : 1 ≤ outerArc (abscissa x) := by
    rw [hξx]
    exact one_le_outerArc (abs_le.1 (by
      rw [abs_mul, abs_of_pos (by linarith : 0 < √3)]
      exact mul_le_of_le_one_right (by linarith) hre))
  have hline : √3 * |abscissa x| - 2 = 3 * |x| - 2 := by
    rw [hξx, abs_mul, abs_of_pos (by linarith : 0 < √3), ← mul_assoc, h3]
  have hk1 : pantsKnot 1 x = 3 / 2 * |x| - 2 := by
    simp only [pantsKnot, Matrix.cons_val]
    exact min_eq_right (by linarith)
  have hk2 : pantsKnot 2 x = -(1 / 2) := by
    simp only [pantsKnot, Matrix.cons_val]
    rw [min_eq_right (by linarith : 3 / 2 * |x| - 2 ≤ -holeArc x)]
    exact max_eq_right (by linarith)
  have hd1 : discKnot 1 x = 3 * |x| - 2 := by
    simp only [discKnot, Matrix.cons_val, hline]
    exact min_eq_right (by linarith)
  have hd2 : discKnot 2 x = 1 := by
    simp only [discKnot, Matrix.cons_val, hline]
    rw [min_eq_right (by linarith : 3 * |x| - 2 ≤ outerArc (abscissa x)),
      max_eq_right (by linarith : 3 * |x| - 2 ≤ 1), min_eq_right hF1]
  obtain ⟨s, hs, he⟩ : ∃ s ∈ Icc (1 : ℝ) 2, height pantsKnot x s = z.im := by
    have hc : ContinuousOn (fun s => height pantsKnot x s) (Icc 1 2) := by
      unfold height
      have := Surface.Planar.continuous_clamp
      exact (by fun_prop : Continuous _).continuousOn
    refine intermediate_value_Icc (by norm_num) hc ⟨?_, ?_⟩
    · rw [height_middle le_rfl (by norm_num), hk1]; linarith
    · rw [height_middle (by norm_num) le_rfl, hk1, hk2]; linarith
  have hzP : z = slice id pantsKnot (x, s) := Complex.ext rfl he.symm
  have hmem : ((x, s) : ℝ × ℝ) ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3 :=
    ⟨hx, by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨?_, mem_lower_iff.2 ⟨hx, ?_, by linarith⟩⟩
  · rw [hzP, hPQ _ hmem]
    rw [height_middle hs.1 hs.2, hk1, hk2] at he
    refine Complex.ext hξx ?_
    show height discKnot x s = 2 * height pantsKnot x s + 2
    rw [height_middle hs.1 hs.2, height_middle hs.1 hs.2, hk1, hk2, hd1, hd2]
    ring
  · have := (pantsKnot_le (x := x) (abs_le.2 hx)).1
    rw [hk1] at this
    simp only [pantsKnot, Matrix.cons_val] at this
    linarith

/-- The outer and the inner edge of the lower half are what the chart carries to the circle. -/
theorem chart_mem_sphere_iff {F : ℂ → ℂ}
    (hPQ : ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3,
      F (slice id pantsKnot p) = slice abscissa discKnot p) :
    ∀ z ∈ lowerHalf,
      (z.im = -outerArc z.re ∨ z.im = -holeArc z.re) ↔ F z ∈ sphere (0 : ℂ) 2 := by
  intro z hz
  obtain ⟨hx, hlo, hhi⟩ := mem_lower_iff.1 hz
  have hx' : |abscissa z.re| ≤ 2 :=
    abs_le.2 (abscissa_image.subset (mem_image_of_mem _ hx))
  constructor
  · rintro (h | h)
    · have := hPQ (z.re, 0) ⟨hx, le_rfl, by norm_num⟩
      rw [show slice id pantsKnot (z.re, 0) = z from
        Complex.ext rfl (by simp [slice, height_zero, pantsKnot, h])] at this
      rw [this, mem_sphere_zero_iff_norm, ← norm_arcPoint hx', ← Complex.norm_conj (arcPoint _)]
      congr 1
      apply Complex.ext <;> simp [slice, height_zero, discKnot, arcPoint]
    · rw [show z = ⟨z.re, -holeArc z.re⟩ from Complex.ext rfl h, chart_upperEdge hPQ _ hx,
        mem_sphere_zero_iff_norm, norm_arcPoint hx']
  · intro h
    obtain ⟨⟨x, s⟩, hp, rfl⟩ : z ∈ slice id pantsKnot '' (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3) := by
      rw [slice_image (lo := fun x => -outerArc x) (hi := fun x => -holeArc x) (image_id _)
        (fun x _ => rfl) (fun x _ => rfl) fun x hx => pantsKnot_le (abs_le.2 hx)]
      exact ⟨hx, hlo, hhi⟩
    rw [hPQ _ hp, mem_sphere_zero_iff_norm] at h
    have hsq := Complex.sq_norm (slice abscissa discKnot (x, s))
    rw [h, Complex.normSq_apply] at hsq
    have ho := outerArc_sq (show |abscissa x| ≤ 2 from hx')
    have hh : height discKnot x s = discKnot 0 x ∨ height discKnot x s = discKnot 3 x := by
      simp only [slice] at hsq
      rcases eq_or_eq_neg_of_sq_eq_sq (height discKnot x s) (outerArc (abscissa x))
        (by linarith) with h' | h'
      · exact Or.inr h'
      · exact Or.inl h'
    obtain ⟨q0, q1, q2⟩ := discKnot_le (x := x) hx'
    obtain ⟨p0, p1, p2⟩ := pantsKnot_le (x := x) (abs_le.2 hp.1)
    obtain ⟨e0, e1, e2⟩ := knot_eq_iff (x := x) (abs_le.2 hp.1)
    show height pantsKnot x s = -outerArc x ∨ height pantsKnot x s = -holeArc x
    rcases hh with hh | hh
    · left
      rw [← height_zero discKnot, height_eq_iff q0 q1 q2, ← e0, ← e1, ← e2,
        ← height_eq_iff p0 p1 p2, height_zero] at hh
      exact hh
    · right
      rw [← height_three discKnot, height_eq_iff q0 q1 q2, ← e0, ← e1, ← e2,
        ← height_eq_iff p0 p1 p2, height_three] at hh
      exact hh

/-- The lower edge and the upper edge of the lower half: the parts of it on the three circles and
on the real axis. -/
def lowerEdge : Set ℂ :=
  {z | z ∈ lowerHalf ∧ (z.im = -outerArc z.re ∨ z.im = -holeArc z.re)}

open scoped ComplexConjugate in
/-- The symmetry of order three of the three circles and the three real segments of the standard
pair of pants: translations and reflected scalings, lowest points to lowest points. -/
def boundaryTurn (z : ℂ) : ℂ :=
  if ‖z - 1‖ = 1 / 2 then z - 2
  else if ‖z + 1‖ = 1 / 2 then -4 * conj (z + 1)
  else if ‖z‖ = 2 then 1 - conj z / 4
  else if 1 ≤ z.re then 2 * z - 7 / 2
  else if z.re ≤ -1 then z + 7 / 2
  else z / 2 - 7 / 4

open scoped ComplexConjugate

/-- The values on the three circles, with their circles. -/
theorem boundaryTurn_circles (z : ℂ) :
    (‖z - 1‖ = 1 / 2 → boundaryTurn z = z - 2 ∧ ‖boundaryTurn z + 1‖ = 1 / 2) ∧
    (‖z + 1‖ = 1 / 2 → boundaryTurn z = -4 * conj (z + 1) ∧ ‖boundaryTurn z‖ = 2) ∧
    (‖z‖ = 2 → boundaryTurn z = 1 - conj z / 4 ∧ ‖boundaryTurn z - 1‖ = 1 / 2) := by
  have h2 : 2 ≤ ‖z + 1‖ + ‖z - 1‖ := by
    have h := norm_sub_le (z + 1) (z - 1)
    rwa [show z + 1 - (z - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h
  have hp : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) 1
  have hm : ‖z‖ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) 1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [boundaryTurn, if_pos h]
    exact ⟨rfl, by rw [← h]; ring_nf⟩
  · rw [boundaryTurn, if_neg (by intro h'; linarith), if_pos h]
    refine ⟨rfl, ?_⟩
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_conj, h]
    norm_num
  · rw [boundaryTurn, if_neg (by intro h'; linarith), if_neg (by intro h'; linarith), if_pos h]
    refine ⟨rfl, ?_⟩
    rw [show 1 - conj z / 4 - 1 = -(conj z / 4) by ring, norm_neg, norm_div, Complex.norm_conj,
      Complex.norm_ofNat, h]
    norm_num

/-- The values on the real segments. -/
theorem boundaryTurn_ofReal (x : ℝ) :
    (x ∈ Icc (-2) (-(3 / 2)) → boundaryTurn x = (x + 7 / 2 : ℝ)) ∧
    (x ∈ Icc (-(1 / 2)) (1 / 2) → boundaryTurn x = (x / 2 - 7 / 4 : ℝ)) ∧
    (x ∈ Icc (3 / 2) 2 → boundaryTurn x = (2 * x - 7 / 2 : ℝ)) := by
  have n1 : ‖(x : ℂ) - 1‖ = |x - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have n2 : ‖(x : ℂ) + 1‖ = |x + 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have n3 : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩ <;>
    (simp only [boundaryTurn, n1, n2, n3, Complex.ofReal_re]
     split_ifs with h1 h2 h3 h4 h5 <;> apply Complex.ext <;>
       simp [Complex.div_ofNat_re, Complex.div_ofNat_im] <;>
       first
         | linarith
         | (rcases abs_cases (x - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
              rcases abs_cases (x + 1) with ⟨e', -⟩ | ⟨e', -⟩ <;>
              rcases abs_cases x with ⟨e'', -⟩ | ⟨e'', -⟩ <;> linarith))

/-- The lower edge consists of the lower halves of the three circles and the real segments. -/
theorem mem_lowerEdge {z : ℂ} :
    z ∈ lowerEdge ↔
      (z.im ≤ 0 ∧ (‖z‖ = 2 ∨ ‖z - 1‖ = 1 / 2 ∨ ‖z + 1‖ = 1 / 2)) ∨ z ∈ axisPart := by
  have q : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have q0 := q z
  have q1 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by simpa using q (z - 1)
  have q2 : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by simpa using q (z + 1)
  have eqn : ∀ {a r : ℝ}, 0 ≤ a → 0 ≤ r → a ^ 2 = r ^ 2 → a = r := fun ha hr h =>
    (pow_left_inj₀ ha hr two_ne_zero).1 h
  constructor
  · rintro ⟨hz, h⟩
    obtain ⟨hr, -, hhi⟩ := mem_lower_iff.1 hz
    have hr' : |z.re| ≤ 2 := abs_le.2 hr
    rcases h with h | h
    · refine Or.inl ⟨hz.2, Or.inl (eqn (norm_nonneg _) two_pos.le ?_)⟩
      rw [q0, h, neg_sq, outerArc_sq hr']
      ring
    rcases eq_or_lt_of_le (holeArc_nonneg z.re) with h0 | h0
    · exact Or.inr (axisPart_eq.symm.subset ⟨hz, by linarith⟩)
    have hs : z.im ^ 2 = 1 / 4 - (|z.re| - 1) ^ 2 := by
      rw [h, neg_sq, holeArc]
      rcases le_total (1 / 4 - (|z.re| - 1) ^ 2) 0 with h4 | h4
      · rw [holeArc, max_eq_left h4, Real.sqrt_zero] at h0
        exact absurd h0 (lt_irrefl _)
      · rw [max_eq_right h4, Real.sq_sqrt h4]
    refine Or.inl ⟨hz.2, Or.inr ?_⟩
    rcases abs_cases z.re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hs
    · exact Or.inl (eqn (norm_nonneg _) (by norm_num) (by rw [q1, hs]; ring))
    · exact Or.inr (eqn (norm_nonneg _) (by norm_num) (by rw [q2, hs]; ring))
  · rintro (⟨hi, h⟩ | h)
    · have hmem : z ∈ lowerHalf := by
        refine ⟨?_, hi⟩
        have ha : 2 ≤ ‖z + 1‖ + ‖z - 1‖ := by
          have h := norm_sub_le (z + 1) (z - 1)
          rwa [show z + 1 - (z - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h
        have hb : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) 1
        have hc : ‖z‖ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) 1
        simp [holedDisc, pantsHoles, dist_eq_norm]
        rcases h with h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
      refine ⟨hmem, ?_⟩
      obtain ⟨hr, -, hhi⟩ := mem_lower_iff.1 hmem
      rcases h with h | h | h
      · left
        have : outerArc z.re = -z.im := by
          rw [outerArc, Real.sqrt_eq_iff_eq_sq (by nlinarith [hr.1, hr.2]) (by linarith)]
          rw [h] at q0
          linarith
        linarith
      · right
        rw [h] at q1
        have hx : 0 ≤ z.re := by nlinarith
        rw [holeArc, abs_of_nonneg hx, show 1 / 4 - (z.re - 1) ^ 2 = z.im ^ 2 by linarith,
          max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonpos hi, neg_neg]
      · right
        rw [h] at q2
        have hx : z.re ≤ 0 := by nlinarith
        rw [holeArc, abs_of_nonpos hx, show 1 / 4 - (-z.re - 1) ^ 2 = z.im ^ 2 by linarith,
          max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonpos hi, neg_neg]
    · obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨hx2, he⟩ := ofReal_mem_axisPart (mem_image_of_mem _ hx)
      refine ⟨(axisPart_eq.subset (mem_image_of_mem _ hx)).1, Or.inr ?_⟩
      have := congrArg Complex.im he
      simpa using this

/-- The symmetry of the boundary keeps the lower edge and has order three on it. -/
theorem boundaryTurn_lowerEdge {z : ℂ} (hz : z ∈ lowerEdge) :
    boundaryTurn z ∈ lowerEdge ∧ boundaryTurn (boundaryTurn (boundaryTurn z)) = z := by
  rcases mem_lowerEdge.1 hz with ⟨hi, h⟩ | ⟨x, hx, rfl⟩
  · have key : ∀ w : ℂ, w.im ≤ 0 →
        (‖w‖ = 2 ∨ ‖w - 1‖ = 1 / 2 ∨ ‖w + 1‖ = 1 / 2) → (boundaryTurn w).im ≤ 0 := by
      rintro w hw (h | h | h)
      · rw [((boundaryTurn_circles w).2.2 h).1]
        simp
        linarith
      · rw [((boundaryTurn_circles w).1 h).1]
        simpa using hw
      · rw [((boundaryTurn_circles w).2.1 h).1]
        simp
        linarith
    rcases h with h | h | h
    · obtain ⟨e1, n1⟩ := (boundaryTurn_circles z).2.2 h
      obtain ⟨e2, n2⟩ := (boundaryTurn_circles (boundaryTurn z)).1 n1
      obtain ⟨e3, -⟩ := (boundaryTurn_circles (boundaryTurn (boundaryTurn z))).2.1 n2
      refine ⟨mem_lowerEdge.2 (Or.inl ⟨key z hi (Or.inl h), Or.inr (Or.inl n1)⟩), ?_⟩
      rw [e3, e2, e1]
      simp only [map_add, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_conj]
      ring
    · obtain ⟨e1, n1⟩ := (boundaryTurn_circles z).1 h
      obtain ⟨e2, n2⟩ := (boundaryTurn_circles (boundaryTurn z)).2.1 n1
      obtain ⟨e3, -⟩ := (boundaryTurn_circles (boundaryTurn (boundaryTurn z))).2.2 n2
      refine ⟨mem_lowerEdge.2 (Or.inl ⟨key z hi (Or.inr (Or.inl h)), Or.inr (Or.inr n1)⟩), ?_⟩
      rw [e3, e2, e1]
      simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, Complex.conj_conj]
      ring
    · obtain ⟨e1, n1⟩ := (boundaryTurn_circles z).2.1 h
      obtain ⟨e2, n2⟩ := (boundaryTurn_circles (boundaryTurn z)).2.2 n1
      obtain ⟨e3, -⟩ := (boundaryTurn_circles (boundaryTurn (boundaryTurn z))).1 n2
      refine ⟨mem_lowerEdge.2 (Or.inl ⟨key z hi (Or.inr (Or.inr h)), Or.inl n1⟩), ?_⟩
      rw [e3, e2, e1]
      simp only [map_add, map_mul, map_neg, map_one, map_ofNat, Complex.conj_conj]
      ring
  · have hv : ∀ y : ℝ, y ∈ Icc (-2) (-(3 / 2)) ∪ Icc (-(1 / 2)) (1 / 2) ∪ Icc (3 / 2) 2 →
        (y : ℂ) ∈ lowerEdge :=
      fun y hy => mem_lowerEdge.2 (Or.inr (mem_image_of_mem _ hy))
    rcases hx with (hx | hx) | hx
    · have h1 := (boundaryTurn_ofReal x).1 hx
      have m1 : x + 7 / 2 ∈ Icc (3 / 2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have m2 : 2 * (x + 7 / 2) - 7 / 2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [h1, (boundaryTurn_ofReal _).2.2 m1, (boundaryTurn_ofReal _).2.1 m2]
      exact ⟨hv _ (Or.inr m1), by congr 1; ring⟩
    · have h1 := (boundaryTurn_ofReal x).2.1 hx
      have m1 : x / 2 - 7 / 4 ∈ Icc (-2 : ℝ) (-(3 / 2)) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have m2 : x / 2 - 7 / 4 + 7 / 2 ∈ Icc (3 / 2 : ℝ) 2 :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [h1, (boundaryTurn_ofReal _).1 m1, (boundaryTurn_ofReal _).2.2 m2]
      exact ⟨hv _ (Or.inl (Or.inl m1)), by congr 1; ring⟩
    · have h1 := (boundaryTurn_ofReal x).2.2 hx
      have m1 : 2 * x - 7 / 2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have m2 : (2 * x - 7 / 2) / 2 - 7 / 4 ∈ Icc (-2 : ℝ) (-(3 / 2)) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [h1, (boundaryTurn_ofReal _).2.1 m1, (boundaryTurn_ofReal _).1 m2]
      exact ⟨hv _ (Or.inl (Or.inr m1)), by congr 1; ring⟩

/-- The symmetry of the boundary is continuous on the lower edge. -/
theorem continuousOn_boundaryTurn : ContinuousOn boundaryTurn lowerEdge := by
  set L : Set ℂ := {z | z.im ≤ 0}
  have hL : IsClosed L := isClosed_le Complex.continuous_im continuous_const
  have hseg : ∀ a b : ℝ, IsClosed (Complex.ofReal '' Icc a b) := fun a b =>
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hsub : lowerEdge ⊆ sphere 0 2 ∩ L ∪ sphere 1 (1 / 2) ∩ L ∪ sphere (-1) (1 / 2) ∩ L ∪
      (Complex.ofReal '' Icc (-2) (-(3 / 2)) ∪ Complex.ofReal '' Icc (-(1 / 2)) (1 / 2) ∪
        Complex.ofReal '' Icc (3 / 2) 2) := fun z hz => by
    rcases mem_lowerEdge.1 hz with ⟨hi, h | h | h⟩ | h
    · exact Or.inl (Or.inl (Or.inl ⟨mem_sphere_zero_iff_norm.2 h, hi⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨mem_sphere_iff_norm.2 h, hi⟩))
    · exact Or.inl (Or.inr ⟨by rw [mem_sphere_iff_norm, sub_neg_eq_add]; exact h, hi⟩)
    · rw [axisPart, image_union, image_union] at h
      exact Or.inr h
  have hs : ∀ (a : ℂ) (r : ℝ), IsClosed (sphere a r ∩ L) := fun a r => isClosed_sphere.inter hL
  refine ContinuousOn.mono ?_ hsub
  refine ((ContinuousOn.union_of_isClosed ?_ ?_ (hs _ _) (hs _ _)).union_of_isClosed ?_
    ((hs _ _).union (hs _ _)) (hs _ _)).union_of_isClosed
    ((ContinuousOn.union_of_isClosed ?_ ?_ (hseg _ _) (hseg _ _)).union_of_isClosed ?_
      ((hseg _ _).union (hseg _ _)) (hseg _ _))
    (((hs _ _).union (hs _ _)).union (hs _ _)) (((hseg _ _).union (hseg _ _)).union (hseg _ _))
  · exact (by fun_prop : Continuous fun z : ℂ => 1 - conj z / 4).continuousOn.congr fun z hz =>
      ((boundaryTurn_circles z).2.2 (mem_sphere_zero_iff_norm.1 hz.1)).1
  · exact (by fun_prop : Continuous fun z : ℂ => z - 2).continuousOn.congr fun z hz =>
      ((boundaryTurn_circles z).1 (mem_sphere_iff_norm.1 hz.1)).1
  · exact (by fun_prop : Continuous fun z : ℂ => -4 * conj (z + 1)).continuousOn.congr fun z hz =>
      ((boundaryTurn_circles z).2.1 (by simpa [sub_neg_eq_add] using mem_sphere_iff_norm.1 hz.1)).1
  · refine (by fun_prop : Continuous fun z : ℂ => ((z.re + 7 / 2 : ℝ) : ℂ)).continuousOn.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa using (boundaryTurn_ofReal x).1 hx
  · refine (by fun_prop : Continuous fun z : ℂ =>
      ((z.re / 2 - 7 / 4 : ℝ) : ℂ)).continuousOn.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa using (boundaryTurn_ofReal x).2.1 hx
  · refine (by fun_prop : Continuous fun z : ℂ =>
      ((2 * z.re - 7 / 2 : ℝ) : ℂ)).continuousOn.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa using (boundaryTurn_ofReal x).2.2 hx

/-- The symmetry of the boundary on the three lowest points. -/
theorem boundaryTurn_points :
    boundaryTurn Surface.Planar.outerPoint = Surface.Planar.rightPoint ∧
      boundaryTurn Surface.Planar.rightPoint = Surface.Planar.leftPoint ∧
      boundaryTurn Surface.Planar.leftPoint = Surface.Planar.outerPoint := by
  refine ⟨?_, ?_, ?_⟩
  · rw [((boundaryTurn_circles _).2.2 (by simp [Surface.Planar.outerPoint])).1]
    simp [Surface.Planar.outerPoint, Surface.Planar.rightPoint, map_ofNat]
    ring
  · rw [((boundaryTurn_circles _).1 (by simp [Surface.Planar.rightPoint])).1]
    simp [Surface.Planar.rightPoint, Surface.Planar.leftPoint]
    ring
  · rw [((boundaryTurn_circles _).2.1 (by
      rw [Surface.Planar.leftPoint,
        show -1 - Complex.I / 2 + 1 = -(Complex.I / 2) by ring]
      simp)).1]
    simp [Surface.Planar.leftPoint, Surface.Planar.outerPoint, map_ofNat]
    ring

/-- The values of a map carrying one slice parametrisation to the other on the outer arc. -/
theorem chart_lowerArc {F : ℂ → ℂ}
    (hPQ : ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3,
      F (slice id pantsKnot p) = slice abscissa discKnot p) :
    ∀ x ∈ Icc (-2 : ℝ) 2, F ⟨x, -outerArc x⟩ = conj (arcPoint (abscissa x)) := by
  intro x hx
  have := hPQ (x, 0) ⟨hx, le_rfl, by norm_num⟩
  simpa [slice, height_zero, pantsKnot, discKnot, arcPoint, Complex.ext_iff] using this

/-- The lower edge on which the chart takes values in the cap above height `1`, in the one turned
by a third and in the one turned by two thirds. -/
theorem chart_caps {F : ℂ → ℂ}
    (hPQ : ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3,
      F (slice id pantsKnot p) = slice abscissa discKnot p) {z : ℂ} (hz : z ∈ lowerEdge) :
    (1 ≤ (F z).im ↔ z.im = -holeArc z.re ∧ |z.re| ≤ 1) ∧
    (1 ≤ (omegaSq * F z).im ↔
      z.im = -holeArc z.re ∧ z.re ≤ -1 ∨ z.im = -outerArc z.re ∧ z.re ≤ 0) ∧
    (1 ≤ (omega * F z).im ↔
      z.im = -holeArc z.re ∧ 1 ≤ z.re ∨ z.im = -outerArc z.re ∧ 0 ≤ z.re) := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  obtain ⟨hr, -, -⟩ := mem_lower_iff.1 hz.1
  set x := z.re with hx
  set a := abscissa x with ha
  set b := outerArc a with hb
  have hodd : ∀ {p q : ℝ}, abscissa p ≤ abscissa q ↔ p ≤ q := strictMono_abscissa.le_iff_le
  have hneg : abscissa (-1) = -√3 := by
    rw [abscissa_eq_of_abs_le (by norm_num)]
    ring
  have ha0 : abscissa 0 = 0 := by simp [abscissa]
  have ha2 : |a| ≤ 2 := abs_le.2 (abscissa_image.subset (mem_image_of_mem _ hr))
  have hb2 : b ^ 2 = 4 - a ^ 2 := outerArc_sq ha2
  have hb0 : 0 ≤ b := outerArc_nonneg a
  have hg := holeArc_le_half x
  have hble : b ≤ 2 := by nlinarith
  have k1 : ∀ e : ℝ, e = a ∨ e = -a → 0 ≤ e → 2 ≤ √3 * e + b := by
    intro e he he0
    have he2 : e ^ 2 = a ^ 2 := by rcases he with rfl | rfl <;> ring
    have hpos : 0 ≤ √3 * e := by positivity
    have hm : (√3 * e) ^ 2 = 3 * e ^ 2 := by rw [mul_pow, sq, h3]
    nlinarith [mul_nonneg hpos hb0]
  have k2 : ∀ e : ℝ, e = a ∨ e = -a → 2 + b ≤ √3 * e → √3 ≤ e := by
    intro e he hle
    have he2 : e ^ 2 = a ^ 2 := by rcases he with rfl | rfl <;> ring
    have hm : (√3 * e) ^ 2 = 3 * e ^ 2 := by rw [mul_pow, sq, h3]
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 2 + b) hle 2
    have hb1 : b ≤ 1 := by nlinarith
    have he0 : 0 ≤ e := by nlinarith
    nlinarith
  have k3 : ∀ e : ℝ, e = a ∨ e = -a → √3 ≤ e → 2 + b ≤ √3 * e := by
    intro e he hle
    have he2 : e ^ 2 = a ^ 2 := by rcases he with rfl | rfl <;> ring
    have hb1 : b ≤ 1 := by nlinarith
    nlinarith
  have hboth : holeArc x = outerArc x → |x| = 2 := fun e => by
    by_contra hne
    have hlt : |x| < 2 := lt_of_le_of_ne (abs_le.2 hr) hne
    have hs := outerArc_sq hlt.le
    have hp : 0 < outerArc x := Real.sqrt_pos.2 (by nlinarith [sq_abs x, abs_nonneg x])
    rcases le_total (1 / 4 - (|x| - 1) ^ 2) 0 with h4 | h4
    · rw [holeArc, max_eq_left h4, Real.sqrt_zero] at e
      linarith
    · rw [← e, holeArc, max_eq_right h4, Real.sq_sqrt h4] at hs
      nlinarith [sq_abs x]
  rcases hz.2 with h | h
  · have hFz : F z = ⟨a, -b⟩ := by
      rw [show z = ⟨x, -outerArc x⟩ from Complex.ext hx.symm h, chart_lowerArc hPQ x hr]
      apply Complex.ext <;> simp [arcPoint, ha, hb]
    have hcorner : z.im = -holeArc x → |x| = 2 := fun h' => hboth (by linarith)
    rw [hFz]
    refine ⟨⟨fun h' => by simp at h'; linarith, fun ⟨h', hle⟩ => by
      linarith [hcorner h']⟩, ?_, ?_⟩
    · constructor
      · intro h'
        simp [omegaSq] at h'
        refine Or.inr ⟨h, ?_⟩
        by_contra hc
        rw [not_le] at hc
        have : 0 < √3 * a := mul_pos (by linarith) (ha0 ▸ strictMono_abscissa hc)
        linarith
      · intro h'
        have hx0 : x ≤ 0 := h'.elim (fun e => by linarith [e.2]) And.right
        have ha' : a ≤ 0 := ha0 ▸ hodd.2 hx0
        have := k1 (-a) (Or.inr rfl) (by linarith)
        simp [omegaSq]
        linarith
    · constructor
      · intro h'
        simp [omega] at h'
        refine Or.inr ⟨h, ?_⟩
        by_contra hc
        rw [not_le] at hc
        have : √3 * a < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (ha0 ▸ strictMono_abscissa hc)
        linarith
      · intro h'
        have hx0 : 0 ≤ x := h'.elim (fun e => by linarith [e.2]) And.right
        have ha' : 0 ≤ a := ha0 ▸ hodd.2 hx0
        have := k1 a (Or.inl rfl) ha'
        simp [omega]
        linarith
  · have hFz : F z = ⟨a, b⟩ := by
      rw [show z = ⟨x, -holeArc x⟩ from Complex.ext hx.symm h, chart_upperEdge hPQ x hr]
      rfl
    have hcorner : z.im = -outerArc x → |x| = 2 := fun h' => hboth (by linarith)
    rw [hFz]
    refine ⟨⟨fun h' => ⟨h, ?_⟩, fun ⟨_, hle⟩ => ?_⟩, ?_, ?_⟩
    · have h' : 1 ≤ b := h'
      have haa : |a| ≤ √3 := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith)
      rw [ha, abs_abscissa, ← abscissa_one] at haa
      exact hodd.1 haa
    · obtain ⟨l, u⟩ := abs_le.1 hle
      exact one_le_outerArc ⟨hneg ▸ hodd.2 l, abscissa_one ▸ hodd.2 u⟩
    · constructor
      · intro h'
        simp [omegaSq] at h'
        refine Or.inl ⟨h, hodd.1 (hneg.symm ▸ ?_)⟩
        have := k2 (-a) (Or.inr rfl) (by linarith)
        linarith
      · intro h'
        have hx1 : x ≤ -1 := h'.elim And.right fun e => by
          rcases abs_cases x with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith [hcorner e.1, e.2]
        have ha' : a ≤ -√3 := hneg ▸ hodd.2 hx1
        have := k3 (-a) (Or.inr rfl) (by linarith)
        simp [omegaSq]
        linarith
    · constructor
      · intro h'
        simp [omega] at h'
        refine Or.inl ⟨h, hodd.1 (abscissa_one.symm ▸ ?_)⟩
        have := k2 a (Or.inl rfl) (by linarith)
        linarith
      · intro h'
        have hx1 : 1 ≤ x := h'.elim And.right fun e => by
          rcases abs_cases x with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith [hcorner e.1, e.2]
        have ha' : √3 ≤ a := abscissa_one ▸ hodd.2 hx1
        have := k3 a (Or.inl rfl) ha'
        simp [omega]
        linarith

/-- The symmetry of the boundary carries each of the three sides of the lower edge between two
lowest points into the next one. -/
theorem boundaryTurn_sides {z : ℂ} (hz : z ∈ lowerEdge) :
    (z.im = -holeArc z.re ∧ |z.re| ≤ 1 →
      (boundaryTurn z).im = -holeArc (boundaryTurn z).re ∧ (boundaryTurn z).re ≤ -1 ∨
        (boundaryTurn z).im = -outerArc (boundaryTurn z).re ∧ (boundaryTurn z).re ≤ 0) ∧
    ((z.im = -holeArc z.re ∧ z.re ≤ -1 ∨ z.im = -outerArc z.re ∧ z.re ≤ 0) →
      (boundaryTurn z).im = -holeArc (boundaryTurn z).re ∧ 1 ≤ (boundaryTurn z).re ∨
        (boundaryTurn z).im = -outerArc (boundaryTurn z).re ∧ 0 ≤ (boundaryTurn z).re) ∧
    ((z.im = -holeArc z.re ∧ 1 ≤ z.re ∨ z.im = -outerArc z.re ∧ 0 ≤ z.re) →
      (boundaryTurn z).im = -holeArc (boundaryTurn z).re ∧ |(boundaryTurn z).re| ≤ 1) := by
  have hw := (boundaryTurn_lowerEdge hz).1
  set w := boundaryTurn z with hwdef
  have hnorm : ∀ {v : ℂ}, v ∈ lowerEdge → v.im = -outerArc v.re → ‖v‖ = 2 := fun {v} hv h => by
    have hr := abs_le.2 (mem_lower_iff.1 hv.1).1
    rw [Complex.norm_def, Complex.normSq_apply, h, Real.sqrt_eq_iff_eq_sq
      (by nlinarith [mul_self_nonneg v.re, mul_self_nonneg (outerArc v.re)]) (by norm_num)]
    nlinarith [outerArc_sq hr]
  have houter : ∀ {v : ℂ}, v ∈ lowerEdge → ‖v‖ = 2 → v.im = -outerArc v.re := fun {v} hv h => by
    have hh : ‖v‖ ^ 2 = 4 := by rw [h]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    rw [outerArc, show 4 - v.re ^ 2 = v.im ^ 2 by linarith, Real.sqrt_sq_eq_abs,
      abs_of_nonpos hv.1.2, neg_neg]
  have hsq : ∀ (v c : ℂ), ‖v - c‖ ^ 2 = (v.re - c.re) ^ 2 + (v.im - c.im) ^ 2 := fun v c => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hw1 : w.re ≤ -1 → w.im = -holeArc w.re ∧ w.re ≤ -1 ∨ w.im = -outerArc w.re ∧ w.re ≤ 0 :=
    fun h => hw.2.symm.imp (⟨·, h⟩) (⟨·, by linarith⟩)
  have hw2 : 1 ≤ w.re → w.im = -holeArc w.re ∧ 1 ≤ w.re ∨ w.im = -outerArc w.re ∧ 0 ≤ w.re :=
    fun h => hw.2.symm.imp (⟨·, h⟩) (⟨·, by linarith⟩)
  have hw0 : |w.re| ≤ 1 → ‖w‖ < 2 → w.im = -holeArc w.re ∧ |w.re| ≤ 1 := fun h h' =>
    ⟨hw.2.resolve_left fun e => h'.ne (hnorm hw e), h⟩
  rcases mem_lowerEdge.1 hz with ⟨-, hR | hR | hR⟩ | ⟨x, hx, rfl⟩
  · obtain ⟨e, n⟩ := (boundaryTurn_circles z).2.2 hR
    have hre : w.re = 1 - z.re / 4 := by simp [hwdef, e]
    obtain ⟨a, b⟩ := abs_le.1 ((Complex.abs_re_le_norm z).trans hR.le)
    refine ⟨fun ⟨h, hle⟩ => ?_, fun h => hw2 ?_, fun h => hw0 ?_ ?_⟩
    · have h4 : z.re ^ 2 + z.im ^ 2 = 4 := by
        have := hsq z 0
        simp [hR] at this
        linarith
      have := holeArc_le_half z.re
      nlinarith [sq_abs z.re, holeArc_nonneg z.re, abs_nonneg z.re]
    · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
    · rw [hre, abs_le]
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> constructor <;> linarith
    · have h5 := norm_sub_norm_le w 1
      rw [← hwdef] at n
      rw [n, norm_one] at h5
      linarith
  · obtain ⟨e, n⟩ := (boundaryTurn_circles z).1 hR
    have hre : w.re = z.re - 2 := by simp [hwdef, e]
    obtain ⟨a, b⟩ := abs_le.1 ((Complex.abs_re_le_norm (z - 1)).trans hR.le)
    simp only [Complex.sub_re, Complex.one_re] at a b
    refine ⟨fun ⟨_, hle⟩ => hw1 ?_, fun h => ?_, fun h => hw0 ?_ ?_⟩
    · linarith [(abs_le.1 hle).2]
    · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
    · rcases h with ⟨-, h⟩ | ⟨h', -⟩
      · rw [hre, abs_le]
        constructor <;> linarith
      · have := hnorm hz h'
        have h5 := norm_sub_norm_le z 1
        rw [hR, this, norm_one] at h5
        linarith
    · have h5 := norm_sub_norm_le w (-1)
      rw [sub_neg_eq_add] at h5
      rw [← hwdef] at n
      rw [n, norm_neg, norm_one] at h5
      linarith
  · obtain ⟨e, n⟩ := (boundaryTurn_circles z).2.1 hR
    have hre : w.re = -4 * (z.re + 1) := by simp [hwdef, e]
    obtain ⟨a, b⟩ := abs_le.1 ((Complex.abs_re_le_norm (z + 1)).trans hR.le)
    simp only [Complex.add_re, Complex.one_re] at a b
    have ho := houter hw n
    refine ⟨fun ⟨_, hle⟩ => Or.inr ⟨ho, ?_⟩, fun h => Or.inr ⟨ho, ?_⟩, fun h => ?_⟩
    · linarith [(abs_le.1 hle).1]
    · rcases h with ⟨-, h⟩ | ⟨h', -⟩
      · linarith
      · have := hnorm hz h'
        have h5 := norm_sub_norm_le z (-1)
        rw [sub_neg_eq_add, hR, this, norm_neg, norm_one] at h5
        linarith
    · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  · have hn : ∀ v : ℝ, ‖(v : ℂ)‖ = |v| := fun v => by rw [Complex.norm_real, Real.norm_eq_abs]
    have hout : (x : ℂ).im = -outerArc (x : ℂ).re → |x| = 2 := fun h => by
      rw [← hn, hnorm hz h]
    simp only [Complex.ofReal_re] at *
    rcases hx with (hx | hx) | hx
    · have e : w = (x + 7 / 2 : ℝ) := (boundaryTurn_ofReal x).1 hx
      refine ⟨fun ⟨_, hle⟩ => ?_, fun _ => hw2 ?_, fun h => ?_⟩
      · linarith [(abs_le.1 hle).1, hx.2]
      · rw [e, Complex.ofReal_re]; linarith [hx.1]
      · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [hx.2]
    · have e : w = (x / 2 - 7 / 4 : ℝ) := (boundaryTurn_ofReal x).2.1 hx
      refine ⟨fun _ => hw1 ?_, fun h => ?_, fun h => ?_⟩
      · rw [e, Complex.ofReal_re]; linarith [hx.2]
      all_goals
        rcases h with ⟨-, h⟩ | ⟨h', h⟩
        · linarith [hx.1, hx.2]
        · rcases abs_cases x with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith [hout h', hx.1, hx.2]
    · have e : w = (2 * x - 7 / 2 : ℝ) := (boundaryTurn_ofReal x).2.2 hx
      refine ⟨fun ⟨_, hle⟩ => ?_, fun h => ?_, fun _ => hw0 ?_ ?_⟩
      · linarith [(abs_le.1 hle).2, hx.1]
      · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [hx.1]
      · rw [e, Complex.ofReal_re, abs_le]
        constructor <;> linarith [hx.1, hx.2]
      · rw [e, hn, abs_lt]
        constructor <;> linarith [hx.1, hx.2]

/-- A point of the disc of radius `2` at height at least `1` on the circle is on the arc of the
top cap. -/
theorem eq_arcPoint_re {v : ℂ} (hv : ‖v‖ = 2) (h : 1 ≤ v.im) :
    v.re ∈ Icc (-√3) √3 ∧ arcPoint v.re = v := by
  have hs : v.re ^ 2 + v.im ^ 2 = 4 := by
    have := Complex.sq_norm v
    rw [hv, Complex.normSq_apply] at this
    linarith
  refine ⟨abs_le.1 ?_, Complex.ext rfl ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · show outerArc v.re = v.im
    rw [outerArc, show 4 - v.re ^ 2 = v.im ^ 2 by linarith, Real.sqrt_sq (by linarith)]

/-- A shift of the sphere which carries one cap arc injectively into another, with ends to ends,
acts on the real parts by an increasing map. -/
theorem exists_capShift {K : ℂ → ℂ} (hK : ContinuousOn K (sphere 0 2))
    (hi : InjOn K (sphere 0 2)) (hm : MapsTo K (sphere 0 2) (sphere 0 2)) {c d c' d' : ℂ}
    (hd : c * d = 1) (hd' : d' * c' = 1) (hn : ‖d‖ = 1) (hn' : ‖c'‖ = 1)
    (hmap : ∀ w ∈ sphere (0 : ℂ) 2, 1 ≤ (c * w).im → 1 ≤ (c' * K w).im)
    (hl : K (d * arcPoint (-√3)) = d' * arcPoint (-√3))
    (hr : K (d * arcPoint √3) = d' * arcPoint √3) :
    ∃ τ : ℝ → ℝ, (Continuous τ ∧ StrictMonoOn τ (Icc (-√3) √3) ∧ τ (-√3) = -√3 ∧ τ √3 = √3) ∧
      ∀ u ∈ Icc (-√3) √3, K (d * arcPoint u) = d' * arcPoint (τ u) := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  have hle : -√3 ≤ √3 := by linarith
  have hsph : ∀ u ∈ Icc (-√3) √3,
      d * arcPoint u ∈ sphere (0 : ℂ) 2 ∧ 1 ≤ (c * (d * arcPoint u)).im := fun u hu => by
    refine ⟨mem_sphere_zero_iff_norm.2 ?_, ?_⟩
    · rw [norm_mul, hn, norm_arcPoint (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩), one_mul]
    · rw [← mul_assoc, hd, one_mul]
      exact one_le_outerArc hu
  have key : ∀ u ∈ Icc (-√3) √3, (c' * K (d * arcPoint u)).re ∈ Icc (-√3) √3 ∧
      arcPoint (c' * K (d * arcPoint u)).re = c' * K (d * arcPoint u) := fun u hu => by
    refine eq_arcPoint_re ?_ (hmap _ (hsph u hu).1 (hsph u hu).2)
    rw [norm_mul, hn', one_mul, mem_sphere_zero_iff_norm.1 (hm (hsph u hu).1)]
  set σ : ℝ → ℝ := fun u => (c' * K (d * arcPoint u)).re with hσ
  have harc : Continuous arcPoint := by
    have := continuous_outerArc
    exact (by fun_prop : Continuous fun u : ℝ => (u : ℂ) + (outerArc u : ℂ) * Complex.I).congr
      fun u => by apply Complex.ext <;> simp [arcPoint]
  have hσc : ContinuousOn σ (Icc (-√3) √3) :=
    Complex.continuous_re.comp_continuousOn ((continuous_const_mul c').comp_continuousOn
      (hK.comp ((continuous_const_mul d).comp harc).continuousOn fun u hu => (hsph u hu).1))
  have hd0 : d ≠ 0 := fun e => by simp [e] at hn
  have hσi : InjOn σ (Icc (-√3) √3) := fun u hu v hv e => by
    have := (key u hu).2
    rw [show (c' * K (d * arcPoint u)).re = (c' * K (d * arcPoint v)).re from e,
      (key v hv).2] at this
    have h4 := hi (hsph v hv).1 (hsph u hu).1
      (mul_left_cancel₀ (fun e => by simp [e] at hn') this)
    exact (congrArg Complex.re (mul_left_cancel₀ hd0 h4)).symm
  have hσl : σ (-√3) = -√3 := by
    show (c' * K (d * arcPoint (-√3))).re = _
    rw [hl, ← mul_assoc, mul_comm c' d', hd', one_mul]
    rfl
  have hσr : σ √3 = √3 := by
    show (c' * K (d * arcPoint √3)).re = _
    rw [hr, ← mul_assoc, mul_comm c' d', hd', one_mul]
    rfl
  have hmono : StrictMonoOn σ (Icc (-√3) √3) :=
    hσc.strictMonoOn_of_injOn_Icc hle (by rw [hσl, hσr]; exact hle) hσi
  refine ⟨IccExtend hle ((Icc (-√3) √3).domRestrict σ),
    ⟨(continuousOn_iff_continuous_domRestrict.1 hσc).Icc_extend',
      hmono.congr fun u hu => by simp [IccExtend_of_mem, hu, Set.domRestrict_apply], ?_, ?_⟩,
    fun u hu => ?_⟩
  · simpa [IccExtend_of_mem, hle, Set.domRestrict_apply] using hσl
  · simpa [IccExtend_of_mem, hle, Set.domRestrict_apply] using hσr
  · rw [IccExtend_of_mem _ _ hu, Set.domRestrict_apply, hσ]
    simp only
    rw [(key u hu).2, ← mul_assoc, hd', one_mul]

/-- **The turn of the lower half.**  It turns the triangle of the standard seams affinely and is
the symmetry of the boundary on the lower edge. -/
theorem exists_halfTurn :
    ∃ f : ℂ → ℂ, ContinuousOn f lowerHalf ∧ BijOn f lowerHalf lowerHalf ∧
      (∀ z ∈ seamTriangle, f z = seamTurn z) ∧ EqOn f boundaryTurn lowerEdge := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  obtain ⟨F, G, hFc, hGc, hFm, hGm, hGF, hFG, hPQ'⟩ := exists_lowerChart
  have hPQ := fun p hp => (hPQ' p hp).1
  have hsb : sphere (0 : ℂ) 2 ⊆ closedBall 0 2 := sphere_subset_closedBall
  have hFs : MapsTo F lowerEdge (sphere 0 2) := fun z hz =>
    (chart_mem_sphere_iff hPQ z hz.1).1 hz.2
  have hGs : MapsTo G (sphere 0 2) lowerEdge := fun w hw =>
    ⟨hGm (hsb hw), (chart_mem_sphere_iff hPQ _ (hGm (hsb hw))).2 (by rwa [hFG w (hsb hw)])⟩
  set K : ℂ → ℂ := F ∘ boundaryTurn ∘ G with hKdef
  have hturn : MapsTo boundaryTurn lowerEdge lowerEdge := fun z hz =>
    (boundaryTurn_lowerEdge hz).1
  have hKc : ContinuousOn K (sphere 0 2) :=
    hFc.comp (continuousOn_boundaryTurn.comp (hGc.mono hsb) hGs)
      fun w hw => (hturn (hGs hw)).1
  have hKm : MapsTo K (sphere 0 2) (sphere 0 2) := hFs.comp (hturn.comp hGs)
  have hKi : InjOn K (sphere 0 2) := fun v hv w hw e => by
    have e₁ := congrArg G e
    simp only [hKdef, Function.comp_apply, hGF _ (hturn (hGs hv)).1,
      hGF _ (hturn (hGs hw)).1] at e₁
    have e₂ := congrArg (boundaryTurn ∘ boundaryTurn) e₁
    simp only [Function.comp_apply, (boundaryTurn_lowerEdge (hGs hv)).2,
      (boundaryTurn_lowerEdge (hGs hw)).2] at e₂
    rw [← hFG v (hsb hv), e₂, hFG w (hsb hw)]
  obtain ⟨ho, ho'⟩ := omega_mul_omegaSq
  obtain ⟨hn, hn'⟩ := norm_omega
  -- the three lowest points
  open Surface.Planar in
    have pts : (F outerPoint = ⟨0, -2⟩ ∧ outerPoint ∈ seamTriangle) ∧
        (F rightPoint = ⟨√3, 1⟩ ∧ rightPoint ∈ seamTriangle) ∧
        (F leftPoint = ⟨-√3, 1⟩ ∧ leftPoint ∈ seamTriangle) := by
      have mO : outerPoint ∈ seamTriangle := by
        refine ⟨?_, ?_, ?_⟩ <;> norm_num [outerPoint]
      have mR : rightPoint ∈ seamTriangle := by
        refine ⟨?_, ?_, ?_⟩ <;> norm_num [rightPoint]
      have mL : leftPoint ∈ seamTriangle := by
        refine ⟨?_, ?_, ?_⟩ <;> norm_num [leftPoint]
      refine ⟨⟨?_, mO⟩, ⟨?_, mR⟩, ⟨?_, mL⟩⟩
      · rw [(chart_seamTriangle hPQ _ mO).1]
        apply Complex.ext <;> norm_num [outerPoint]
      · rw [(chart_seamTriangle hPQ _ mR).1]
        apply Complex.ext <;> norm_num [rightPoint]
      · rw [(chart_seamTriangle hPQ _ mL).1]
        apply Complex.ext <;> norm_num [leftPoint]
  obtain ⟨⟨FO, mO⟩, ⟨FR, mR⟩, ⟨FL, mL⟩⟩ := pts
  have hat : ∀ {p : ℂ}, p ∈ seamTriangle → ∀ {v : ℂ}, F p = v → K v = F (boundaryTurn p) :=
    fun hp v e => by
      rw [← e, hKdef, Function.comp_apply, Function.comp_apply,
        hGF _ (chart_seamTriangle hPQ _ hp).2]
  obtain ⟨tO, tR, tL⟩ := boundaryTurn_points
  have a1 : arcPoint (-√3) = ⟨-√3, 1⟩ := by
    apply Complex.ext <;> norm_num [arcPoint, outerArc]
  have a2 : arcPoint √3 = ⟨√3, 1⟩ := by apply Complex.ext <;> norm_num [arcPoint, outerArc]
  have rot : omega * (⟨-√3, 1⟩ : ℂ) = ⟨0, -2⟩ ∧ omega * (⟨√3, 1⟩ : ℂ) = ⟨-√3, 1⟩ ∧
      omegaSq * (⟨-√3, 1⟩ : ℂ) = ⟨√3, 1⟩ ∧ omegaSq * (⟨√3, 1⟩ : ℂ) = ⟨0, -2⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [omega, omegaSq] <;> nlinarith
  obtain ⟨w1, w2, w3, w4⟩ := rot
  have hcap : ∀ {w : ℂ}, w ∈ sphere (0 : ℂ) 2 → G w ∈ lowerEdge ∧ F (G w) = w ∧
      boundaryTurn (G w) ∈ lowerEdge := fun hw => ⟨hGs hw, hFG _ (hsb hw), hturn (hGs hw)⟩
  obtain ⟨τ₀, hτ₀, e₀⟩ := exists_capShift hKc hKi hKm (c := 1) (d := 1) (c' := omegaSq)
    (d' := omega) (one_mul 1) ho norm_one hn' (fun w hw h => by
      obtain ⟨hGw, hFw, hκ⟩ := hcap hw
      rw [one_mul, ← hFw] at h
      exact (chart_caps hPQ hκ).2.1.2
        ((boundaryTurn_sides hGw).1 ((chart_caps hPQ hGw).1.1 h)))
    (by rw [one_mul, a1, hat mL FL, tL, FO, w1]) (by rw [one_mul, a2, hat mR FR, tR, FL, w2])
  obtain ⟨τ₁, hτ₁, e₁⟩ := exists_capShift hKc hKi hKm (c := omegaSq) (d := omega) (c' := omega)
    (d' := omegaSq) ho' ho' hn hn (fun w hw h => by
      obtain ⟨hGw, hFw, hκ⟩ := hcap hw
      rw [← hFw] at h
      exact (chart_caps hPQ hκ).2.2.2
        ((boundaryTurn_sides hGw).2.1 ((chart_caps hPQ hGw).2.1.1 h)))
    (by rw [a1, w1, hat mO FO, tO, FR, w3]) (by rw [a2, w2, hat mL FL, tL, FO, w4])
  obtain ⟨τ₂, hτ₂, e₂⟩ := exists_capShift hKc hKi hKm (c := omega) (d := omegaSq) (c' := 1)
    (d' := 1) ho (one_mul 1) hn' norm_one (fun w hw h => by
      obtain ⟨hGw, hFw, hκ⟩ := hcap hw
      rw [← hFw] at h
      rw [one_mul]
      exact (chart_caps hPQ hκ).1.2
        ((boundaryTurn_sides hGw).2.2 ((chart_caps hPQ hGw).2.2.1 h)))
    (by rw [a1, w3, hat mR FR, tR, FL, one_mul]) (by rw [a2, w4, hat mO FO, tO, FR, one_mul])
  obtain ⟨R, hR, hRchord, hRarc⟩ := exists_discTurn hτ₀ hτ₁ hτ₂
  have bF : BijOn F lowerHalf (closedBall 0 2) :=
    ⟨hFm, fun z hz w hw e => by rw [← hGF z hz, e, hGF w hw], fun y hy =>
      ⟨G y, hGm hy, hFG y hy⟩⟩
  have bG : BijOn G (closedBall 0 2) lowerHalf :=
    ⟨hGm, fun z hz w hw e => by rw [← hFG z hz, e, hFG w hw], fun y hy =>
      ⟨F y, hFm hy, hGF y hy⟩⟩
  refine ⟨G ∘ R ∘ F, hGc.comp (hR.1.comp hFc hFm) (hR.2.1.mapsTo.comp hFm),
    bG.comp (hR.2.1.comp bF), fun z hz => ?_, fun z hz => ?_⟩
  · -- the triangle
    obtain ⟨hFz, hzl⟩ := chart_seamTriangle hPQ z hz
    have hz' : seamTurn z ∈ seamTriangle := by
      obtain ⟨hre, hlo, hhi⟩ := hz
      obtain ⟨u, v⟩ := abs_le.1 hre
      have la := le_abs_self z.re
      have lb := neg_le_abs z.re
      refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [seamTurn]
      · linarith
      · linarith
      · rcases le_total 0 (-z.re / 2 - z.im - 1) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]; linarith
      · linarith
    obtain ⟨hFz', hzl'⟩ := chart_seamTriangle hPQ _ hz'
    obtain ⟨hre, hlo, hhi⟩ := hz
    have la := le_abs_self z.re
    have lb := neg_le_abs z.re
    have hball : (⟨√3 * z.re, 2 * z.im + 2⟩ : ℂ) ∈ closedBall (0 : ℂ) 2 := hFz ▸ hFm hzl
    rw [Function.comp_apply, Function.comp_apply, hFz, hRchord _ hball (by linarith)
      (by simp [omega]; nlinarith) (by simp [omegaSq]; nlinarith),
      show omega * (⟨√3 * z.re, 2 * z.im + 2⟩ : ℂ) =
          ⟨√3 * (seamTurn z).re, 2 * (seamTurn z).im + 2⟩ by
        apply Complex.ext <;> simp [omega, seamTurn] <;> nlinarith,
      ← hFz', hGF _ hzl']
  · -- the edge
    have hFz := hFs hz
    have hKz : K (F z) = F (boundaryTurn z) := by simp [hKdef, hGF _ hz.1]
    suffices h : R (F z) = K (F z) by
      rw [Function.comp_apply, Function.comp_apply, h, hKz, hGF _ (hturn hz).1]
    have hn2 := mem_sphere_zero_iff_norm.1 hFz
    obtain ⟨c0, c1, c2⟩ := chart_caps hPQ hz
    obtain ⟨hr, -, -⟩ := mem_lower_iff.1 hz.1
    have hcases : 1 ≤ (F z).im ∨ 1 ≤ (omegaSq * F z).im ∨ 1 ≤ (omega * F z).im := by
      rcases hz.2 with h | h
      · exact (le_total z.re 0).elim (fun h' => Or.inr (Or.inl (c1.2 (Or.inr ⟨h, h'⟩))))
          fun h' => Or.inr (Or.inr (c2.2 (Or.inr ⟨h, h'⟩)))
      · rcases le_total |z.re| 1 with h' | h'
        · exact Or.inl (c0.2 ⟨h, h'⟩)
        · rcases abs_cases z.re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h'
          · exact Or.inr (Or.inr (c2.2 (Or.inl ⟨h, h'⟩)))
          · exact Or.inr (Or.inl (c1.2 (Or.inl ⟨h, by linarith⟩)))
    rcases hcases with h | h | h
    · obtain ⟨hu, he⟩ := eq_arcPoint_re hn2 h
      rw [← he, (hRarc _ hu).1, ← e₀ _ hu, one_mul]
    · obtain ⟨hu, he⟩ := eq_arcPoint_re (v := omegaSq * F z)
        (by rw [norm_mul, hn', one_mul, hn2]) h
      rw [show F z = omega * arcPoint (omegaSq * F z).re by rw [he, ← mul_assoc, ho, one_mul],
        (hRarc _ hu).2.1, ← e₁ _ hu]
    · obtain ⟨hu, he⟩ := eq_arcPoint_re (v := omega * F z)
        (by rw [norm_mul, hn, one_mul, hn2]) h
      rw [show F z = omegaSq * arcPoint (omega * F z).re by rw [he, ← mul_assoc, ho', one_mul],
        (hRarc _ hu).2.2, e₂ _ hu, one_mul]

end BordismPresentation.GenusZero
