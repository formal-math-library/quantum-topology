/-
The lens and the two bigons of a small free pair, and the charts at their two corners.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerMeasures
import Canon.Lemmas.FloerAnalysis.HS.StraighteningCoordinates
import Canon.Lemmas.FloerAnalysis.LINK.FreeEdgeTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreePair
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The pieces of a small free pair

For `0 < τ ≤ 1` the two circles of the plane are the zeros of `τ (‖e‖² - 1) + 2 im e` and
`‖e‖² - 1 - 2 τ im e`, and the lens and the two bigons are given by the signs of these functions.
The map `(1 + τ i) (e - 1) / (e + 1)` carries them to three open quadrants, so they are discs.
In the
diagram with the pair they are regions of Euler measure one half with one quarter at each of the
two common points, and the rest of the coordinate is connected.

## Main definitions

* `FloerAnalysis.Link.freePiece`: the lens and the two bigons, in the order of the marks.
* `FloerAnalysis.Link.freeRegion`: their preimages in the coordinate.

## Main results

* `FloerAnalysis.Link.freeRegion_mem_regions`: they are regions.
* `FloerAnalysis.Link.exists_freeChart`: positive charts at the common points.
* `FloerAnalysis.Link.pointMeasureAt_freeRegion`, `FloerAnalysis.Link.eulerMeasure_freeRegion`:
  their measures.
-/

open Set Metric Filter Function Complex Manifold3 HeegaardFloer
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

/-! ### The plane -/

/-- The function that vanishes on the lower circle, negative inside when `τ` is positive. -/
def lowerFn (τ : ℝ) (e : ℂ) : ℝ := τ * (normSq e - 1) + 2 * e.im

/-- The function that vanishes on the upper circle, negative inside. -/
def upperFn (τ : ℝ) (e : ℂ) : ℝ := normSq e - 1 - 2 * τ * e.im

/-- The signs of the two functions, the upper one first, on the lens and on the two bigons. -/
def freeSign : Fin 3 → ℝ × ℝ := ![(-1, -1), (1, -1), (-1, 1)]

/-- The lens, the bigon inside the lower circle and the bigon inside the upper one. -/
def freePiece (τ : ℝ) (i : Fin 3) : Set ℂ :=
  {e | 0 < (freeSign i).1 * upperFn τ e ∧ 0 < (freeSign i).2 * lowerFn τ e}

variable {τ : ℝ}

/-- The lower function is continuous. -/
theorem continuous_lowerFn : Continuous (lowerFn τ) := by unfold lowerFn; fun_prop

/-- The upper function is continuous. -/
theorem continuous_upperFn : Continuous (upperFn τ) := by unfold upperFn; fun_prop

/-- The zeros of the lower function are the lower circle. -/
theorem lowerFn_eq_zero_iff (hτ : 0 < τ) {e : ℂ} :
    lowerFn τ e = 0 ↔ e ∈ sphere (-I / (τ : ℂ)) (lowerRadius τ) := by
  rw [mem_sphere_lower_iff hτ.ne', lowerFn]
  constructor <;> intro h <;> linarith

/-- The zeros of the upper function are the upper circle. -/
theorem upperFn_eq_zero_iff {e : ℂ} :
    upperFn τ e = 0 ↔ e ∈ sphere ((τ : ℂ) * I) (upperRadius τ) := by
  rw [mem_sphere_upper_iff, upperFn]
  constructor <;> intro h <;> linarith

/-- The functions vanish at `± 1`. -/
theorem lowerFn_upperFn_of_sq_eq_one {p : ℝ} (hp : p ^ 2 = 1) :
    lowerFn τ (p : ℂ) = 0 ∧ upperFn τ (p : ℂ) = 0 := by
  have : p * p = 1 := by linarith [sq p]
  simp [lowerFn, upperFn, this]

/-- The piece in the middle is the lens. -/
theorem freePiece_zero (hτ : 0 < τ) : freePiece τ 0 = freeLens τ := by
  ext e
  have h2 : lowerRadius τ ^ 2 = (1 + τ ^ 2) / τ ^ 2 := by
    rw [lowerRadius, div_pow, Real.sq_sqrt (by positivity), sq_abs]
  have h3 : upperRadius τ ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have hlo : e ∈ ball (-I / (τ : ℂ)) (lowerRadius τ) ↔ lowerFn τ e < 0 := by
    have h0 : 0 ≤ lowerRadius τ := by unfold lowerRadius; positivity
    have hn : ‖e - -I / τ‖ ^ 2 = normSq e + 2 * e.im / τ + 1 / τ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp [div_ofReal_re, div_ofReal_im]
      field_simp
      ring
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) h0, hn, h2, lowerFn]
    have e1 : normSq e + 2 * e.im / τ + 1 / τ ^ 2 - (1 + τ ^ 2) / τ ^ 2 =
        (τ * (normSq e - 1) + 2 * e.im) / τ := by field_simp; ring
    rw [← sub_neg, e1, div_lt_iff₀ hτ, zero_mul]
  have hup : e ∈ ball ((τ : ℂ) * I) (upperRadius τ) ↔ upperFn τ e < 0 := by
    have hn : ‖e - τ * I‖ ^ 2 = normSq e - 2 * τ * e.im + τ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp
      ring
    rw [mem_ball, dist_eq_norm,
      ← sq_lt_sq₀ (norm_nonneg _) (show 0 ≤ upperRadius τ from Real.sqrt_nonneg _), hn, h3, upperFn]
    constructor <;> intro h <;> linarith
  show 0 < _ ∧ 0 < _ ↔ _ ∧ _
  rw [hlo, hup]
  simp [freeSign, and_comm]

/-- A point where one of the functions is not positive has norm less than `3 / τ`. -/
theorem norm_lt_radius (hτ : 0 < τ) (hle : τ ≤ 1) {e : ℂ}
    (h : lowerFn τ e ≤ 0 ∨ upperFn τ e ≤ 0) : ‖e‖ < 3 / τ := by
  have h1 : |e.im| ≤ ‖e‖ := Complex.abs_im_le_norm e
  have a1 := le_abs_self e.im
  have a2 := neg_abs_le e.im
  have h3 : 3 ≤ 3 / τ := by rw [le_div_iff₀ hτ]; linarith
  rw [lowerFn, upperFn, normSq_eq_norm_sq] at h
  by_contra hn
  rw [not_lt] at hn
  have h4 : 3 ≤ τ * ‖e‖ := by rwa [div_le_iff₀ hτ, mul_comm] at hn
  rcases h with h | h
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hle (abs_nonneg e.im)]

/-- The pieces lie in the disc of radius `3 / τ`. -/
theorem freePiece_subset_ball (hτ : 0 < τ) (hle : τ ≤ 1) (i : Fin 3) :
    freePiece τ i ⊆ ball 0 (3 / τ) := by
  intro e he
  refine mem_ball_zero_iff.2 (norm_lt_radius hτ hle ?_)
  obtain ⟨h1, h2⟩ := he
  fin_cases i <;> simp [freeSign] at h1 h2
  exacts [Or.inl h2.le, Or.inl h2.le, Or.inr h1.le]

/-- The pieces are open. -/
theorem isOpen_freePiece (i : Fin 3) : IsOpen (freePiece τ i) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_upperFn)).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_lowerFn))

/-- The signs of a piece are `± 1`. -/
theorem freeSign_sq (i : Fin 3) : (freeSign i).1 ^ 2 = 1 ∧ (freeSign i).2 ^ 2 = 1 := by
  fin_cases i <;> simp [freeSign]

/-- A point of the closure of a piece outside it lies on one of the circles. -/
theorem eq_zero_of_mem_closure {i : Fin 3} {e : ℂ} (he : e ∈ closure (freePiece τ i))
    (hn : e ∉ freePiece τ i) : lowerFn τ e = 0 ∨ upperFn τ e = 0 := by
  have hsub : freePiece τ i ⊆ {e | 0 ≤ (freeSign i).1 * upperFn τ e} ∩
      {e | 0 ≤ (freeSign i).2 * lowerFn τ e} := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hcl := closure_minimal hsub
    ((isClosed_le continuous_const (continuous_const.mul continuous_upperFn)).inter
      (isClosed_le continuous_const (continuous_const.mul continuous_lowerFn))) he
  obtain ⟨s1, s2⟩ := freeSign_sq i
  by_contra hz
  rw [not_or] at hz
  refine hn ⟨lt_of_le_of_ne hcl.1 (mul_ne_zero (fun h => ?_) hz.2).symm,
    lt_of_le_of_ne hcl.2 (mul_ne_zero (fun h => ?_) hz.1).symm⟩
  · simp [h] at s1
  · simp [h] at s2

/-- A product is positive with one of two numbers of the same sign when it is with the other. -/
theorem mul_pos_iff_of_sign_eq {a b u : ℝ} (hb : 0 < b * u) : 0 < a * u ↔ 0 < a * b := by
  rcases mul_pos_iff.1 hb with ⟨hb, hu⟩ | ⟨hb, hu⟩
  · rw [mul_pos_iff_of_pos_right hu, mul_pos_iff_of_pos_right hb]
  · simp only [mul_pos_iff, hb, hu, hb.not_gt, hu.not_gt, and_false, false_or, and_true]

/-- A point off both circles lies in a piece or outside both circles. -/
theorem mem_freePiece_or_pos {e : ℂ} (hl : lowerFn τ e ≠ 0) (hu : upperFn τ e ≠ 0) :
    (∃ i, e ∈ freePiece τ i) ∨ (0 < lowerFn τ e ∧ 0 < upperFn τ e) := by
  rcases lt_or_gt_of_ne hl with a | a <;> rcases lt_or_gt_of_ne hu with b | b
  · exact Or.inl ⟨0, by simp [freePiece, freeSign, a, b]⟩
  · exact Or.inl ⟨1, by simp [freePiece, freeSign, a, b]⟩
  · exact Or.inl ⟨2, by simp [freePiece, freeSign, a, b]⟩
  · exact Or.inr ⟨a, b⟩

/-- The pieces are disjoint. -/
theorem eq_of_mem_freePiece {i j : Fin 3} {e : ℂ} (hi : e ∈ freePiece τ i)
    (hj : e ∈ freePiece τ j) : i = j := by
  obtain ⟨a, b⟩ := hi
  obtain ⟨a', b'⟩ := hj
  fin_cases i <;> fin_cases j <;> simp [freeSign] at a b a' b' ⊢ <;> linarith

/-! ### The pieces are discs -/

/-- The map to the quadrants: `1` goes to zero, the lower circle to the real axis and the upper
one to the imaginary axis. -/
def toQuadrant (τ : ℝ) (e : ℂ) : ℂ := (1 + τ * I) * (e - 1) / (e + 1)

/-- Its inverse. -/
def ofQuadrant (τ : ℝ) (z : ℂ) : ℂ := (1 + τ * I + z) / (1 + τ * I - z)

/-- The parts of the map are the two functions over `‖e + 1‖²`. -/
theorem re_im_toQuadrant (e : ℂ) : (toQuadrant τ e).re = upperFn τ e / normSq (e + 1) ∧
    (toQuadrant τ e).im = lowerFn τ e / normSq (e + 1) := by
  constructor
  · simp only [toQuadrant, div_re, mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im,
      ofReal_re, ofReal_im,
      one_re, one_im, upperFn, normSq_apply]
    ring
  · simp only [toQuadrant, div_im, mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im,
      ofReal_re, ofReal_im,
      one_re, one_im, lowerFn, normSq_apply]
    ring

/-- The open quadrant with the signs of a piece. -/
def freeQuadrant (i : Fin 3) : Set ℂ :=
  {z | 0 < (freeSign i).1 * z.re ∧ 0 < (freeSign i).2 * z.im}

/-- The quadrants miss the pole of the inverse map. -/
theorem one_add_I_sub_ne_zero (hτ : 0 < τ) {i : Fin 3} {z : ℂ} (hz : z ∈ freeQuadrant i) :
    1 + τ * I - z ≠ 0 := by
  intro h
  obtain rfl : z = 1 + τ * I := (sub_eq_zero.1 h).symm
  obtain ⟨h1, h2⟩ := hz
  fin_cases i <;> simp [freeSign] at h1 h2 <;> linarith

/-- The pieces miss the pole of the map. -/
theorem add_one_ne_zero_of_mem {i : Fin 3} {e : ℂ} (he : e ∈ freePiece τ i) : e + 1 ≠ 0 := by
  intro h
  obtain rfl : e = ((-1 : ℝ) : ℂ) := by push_cast; exact eq_neg_of_add_eq_zero_left h
  have := he.1
  rw [(lowerFn_upperFn_of_sq_eq_one (by norm_num)).2, mul_zero] at this
  exact this.false

/-- A piece is homeomorphic to its quadrant. -/
def freePieceHomeomorph {τ : ℝ} (hτ : 0 < τ) (i : Fin 3) : freePiece τ i ≃ₜ freeQuadrant i where
  toFun e := ⟨toQuadrant τ e, by
    have hn := normSq_pos.2 (add_one_ne_zero_of_mem e.2)
    obtain ⟨h1, h2⟩ := re_im_toQuadrant e
    show 0 < _ ∧ 0 < _
    rw [h1, h2, ← mul_div_assoc, ← mul_div_assoc]
    exact ⟨div_pos e.2.1 hn, div_pos e.2.2 hn⟩⟩
  invFun z := ⟨ofQuadrant τ z, by
    have hz := one_add_I_sub_ne_zero hτ z.2
    have hI : (1 : ℂ) + τ * I ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have h1 : ofQuadrant τ z + 1 = 2 * (1 + τ * I) / (1 + τ * I - z) := by
      rw [ofQuadrant]; field_simp; ring
    have h2 : toQuadrant τ (ofQuadrant τ z) = z := by
      rw [toQuadrant, h1, ofQuadrant]; field_simp; ring
    have hn : 0 < normSq (ofQuadrant τ z + 1) := normSq_pos.2 (by
      rw [h1]; exact div_ne_zero (mul_ne_zero two_ne_zero hI) hz)
    obtain ⟨h3, h4⟩ := re_im_toQuadrant (ofQuadrant τ z)
    rw [h2, eq_div_iff hn.ne'] at h3 h4
    show 0 < _ ∧ 0 < _
    rw [← h3, ← h4, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_pos z.2.1 hn, mul_pos z.2.2 hn⟩⟩
  left_inv e := Subtype.ext (by
    have he := add_one_ne_zero_of_mem e.2
    have hI : (1 : ℂ) + τ * I ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have h1 : 1 + τ * I - toQuadrant τ e = 2 * (1 + τ * I) / ((e : ℂ) + 1) := by
      rw [toQuadrant]; field_simp; ring
    show ofQuadrant τ (toQuadrant τ e) = e
    rw [ofQuadrant, h1, toQuadrant]
    field_simp
    ring)
  right_inv z := Subtype.ext (by
    have hz := one_add_I_sub_ne_zero hτ z.2
    have hI : (1 : ℂ) + τ * I ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have h1 : ofQuadrant τ z + 1 = 2 * (1 + τ * I) / (1 + τ * I - z) := by
      rw [ofQuadrant]; field_simp; ring
    show toQuadrant τ (ofQuadrant τ z) = z
    rw [toQuadrant, h1, ofQuadrant]
    field_simp
    ring)
  continuous_toFun := Continuous.subtype_mk (by
    unfold toQuadrant
    exact (by fun_prop : Continuous fun e : freePiece τ i => (1 + τ * I) * ((e : ℂ) - 1)).div
      (by fun_prop) fun e => add_one_ne_zero_of_mem e.2) _
  continuous_invFun := Continuous.subtype_mk (by
    unfold ofQuadrant
    exact (by fun_prop : Continuous fun z : freeQuadrant i => 1 + τ * I + (z : ℂ)).div
      (by fun_prop) fun z => one_add_I_sub_ne_zero hτ z.2) _

/-- A quadrant is homeomorphic to the plane by the logarithms of its coordinates. -/
def freeQuadrantHomeomorph (i : Fin 3) : freeQuadrant i ≃ₜ ℂ where
  toFun z := Complex.equivRealProdCLM.symm
    (Real.log ((freeSign i).1 * (z : ℂ).re), Real.log ((freeSign i).2 * (z : ℂ).im))
  invFun w := ⟨Complex.equivRealProdCLM.symm
    ((freeSign i).1 * Real.exp w.re, (freeSign i).2 * Real.exp w.im), by
      obtain ⟨s1, s2⟩ := freeSign_sq i
      show 0 < _ ∧ 0 < _
      simp [← mul_assoc, ← sq, s1, s2, Real.exp_pos]⟩
  left_inv z := Subtype.ext (by
    obtain ⟨s1, s2⟩ := freeSign_sq i
    apply Complex.ext <;>
      simp [Real.exp_log z.2.1, Real.exp_log z.2.2, ← mul_assoc, ← sq, s1, s2])
  right_inv w := by
    obtain ⟨s1, s2⟩ := freeSign_sq i
    apply Complex.ext <;> simp [← mul_assoc, ← sq, s1, s2]
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.mul (continuous_re.comp continuous_subtype_val)).log
      fun z => z.2.1.ne').prodMk
      ((continuous_const.mul (continuous_im.comp continuous_subtype_val)).log fun z => z.2.2.ne'))
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- A piece is homeomorphic to the disc. -/
theorem nonempty_homeomorph_freePiece (hτ : 0 < τ) (i : Fin 3) :
    Nonempty (freePiece τ i ≃ₜ ball (0 : ℂ) 1) :=
  ⟨((freePieceHomeomorph hτ i).trans (freeQuadrantHomeomorph i)).trans Homeomorph.unitBall⟩

/-- A piece is connected. -/
theorem isPreconnected_freePiece (hτ : 0 < τ) (i : Fin 3) : IsPreconnected (freePiece τ i) := by
  have h := ((freePieceHomeomorph hτ i).trans (freeQuadrantHomeomorph i)).symm
  rw [← Subtype.range_coe (s := freePiece τ i), ← h.surjective.range_comp]
  exact isPreconnected_range (continuous_subtype_val.comp h.continuous)

/-- The points outside both circles in a disc about zero of radius more than `4 / τ` are
connected. -/
theorem isPreconnected_outside (hτ : 0 < τ) (hle : τ ≤ 1) {R : ℝ} (hR : 4 / τ < R) :
    IsPreconnected ({e | 0 < lowerFn τ e ∧ 0 < upperFn τ e} ∩ ball (0 : ℂ) R) := by
  set s := {e : ℂ | 0 < lowerFn τ e ∧ 0 < upperFn τ e} ∩ ball (0 : ℂ) R
  have h34 : 3 / τ < 4 / τ := div_lt_div_of_pos_right (by norm_num) hτ
  have hbig : ∀ {e : ℂ}, 3 / τ ≤ ‖e‖ → ‖e‖ < R → e ∈ s := fun {e} h h' =>
    ⟨⟨not_le.1 fun hn => (norm_lt_radius hτ hle (Or.inl hn)).not_ge h,
      not_le.1 fun hn => (norm_lt_radius hτ hle (Or.inr hn)).not_ge h⟩, mem_ball_zero_iff.2 h'⟩
  set C := sphere (0 : ℂ) (4 / τ)
  have hC : IsPreconnected C :=
    (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 (by positivity)).isPreconnected
  have hCs : C ⊆ s := fun e he => by
    rw [mem_sphere_zero_iff_norm] at he
    exact hbig (by rw [he]; exact h34.le) (by rw [he]; exact hR)
  have hray : ∀ {e : ℂ}, 0 < lowerFn τ e → 0 < upperFn τ e → ∀ {t : ℝ}, 1 ≤ t →
      0 < lowerFn τ (t * e) ∧ 0 < upperFn τ (t * e) := by
    intro e h1 h2 t ht
    simp only [lowerFn, upperFn, normSq_mul, normSq_ofReal, im_ofReal_mul] at h1 h2 ⊢
    have hn := normSq_nonneg e
    constructor
    · nlinarith [mul_nonneg (mul_nonneg hτ.le (sub_nonneg.2 ht))
        (add_nonneg (mul_nonneg (zero_le_one.trans ht) hn) zero_le_one)]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht) hn]
  refine isPreconnected_of_forall ((4 / τ : ℝ) : ℂ) fun e he => ?_
  have hne : e ≠ 0 := by
    rintro rfl
    have := he.1.2
    norm_num [upperFn] at this
  have hpos : 0 < ‖e‖ := norm_pos_iff.2 hne
  set T := 4 / τ / ‖e‖
  have hT0 : 0 < T := by positivity
  have hTe : ((T : ℝ) : ℂ) * e ∈ C := by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_real, Real.norm_of_nonneg hT0.le,
      div_mul_cancel₀ _ hpos.ne']
  set seg := (fun t : ℝ => ((t : ℂ) * e)) '' uIcc 1 T
  have hseg : seg ⊆ s := by
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total 1 T with hT | hT
    · rw [uIcc_of_le hT] at ht
      refine ⟨hray he.1.1 he.1.2 ht.1, mem_ball_zero_iff.2 ?_⟩
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      calc t * ‖e‖ ≤ T * ‖e‖ := mul_le_mul_of_nonneg_right ht.2 hpos.le
        _ = 4 / τ := div_mul_cancel₀ _ hpos.ne'
        _ < R := hR
    · rw [uIcc_of_ge hT] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hT0 ht.1
      have hn : ‖(t : ℂ) * e‖ = t * ‖e‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
      refine hbig (hn ▸ ?_) (hn ▸ ?_)
      · calc 3 / τ ≤ T * ‖e‖ := by rw [div_mul_cancel₀ _ hpos.ne']; exact h34.le
          _ ≤ t * ‖e‖ := mul_le_mul_of_nonneg_right ht.1 hpos.le
      · calc t * ‖e‖ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right ht.2 hpos.le
          _ < R := by rw [one_mul]; exact mem_ball_zero_iff.1 he.2
  refine ⟨seg ∪ C, union_subset hseg hCs, Or.inr ?_,
    Or.inl ⟨1, left_mem_uIcc, by simp⟩, IsPreconnected.union ((T : ℂ) * e)
      ⟨T, right_mem_uIcc, rfl⟩ hTe
      (isPreconnected_uIcc.image _ (by fun_prop)) hC⟩
  rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg (by positivity)]

/-! ### The pieces in the surface -/

/-- The preimage of a piece in the coordinate. -/
def freeRegion {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c : BoundaryCoordinates X 1) (τ l : ℝ) (i : Fin 3) : Set X :=
  freePoint c l '' freePiece τ i

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1} {l : ℝ}

/-- The disc of radius `4 / l` is the domain of the scaled inverse coordinate. -/
theorem mem_ball_iff_mem_target (hc : (c.coord 0).target = ball 0 4) (hl : 0 < l) {e : ℂ} :
    e ∈ ball (0 : ℂ) (4 / l) ↔ (l : ℂ) * e ∈ (c.coord 0).target := by
  rw [hc, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hl.le,
    lt_div_iff₀ hl, mul_comm]

/-- The scaled inverse coordinate is a disc. -/
theorem isDisc_freePoint (hc : (c.coord 0).target = ball 0 4) (hl : 0 < l) :
    BP.IsDisc (freePoint c l) (ball 0 (4 / l)) := by
  convert isDisc_chart_symm (c.coord_mem 0) 0 (ofReal_ne_zero.2 hl.ne') using 1
  · funext e; simp [freePoint]
  · ext e; simp [mem_ball_iff_mem_target hc hl]

variable (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l) (hτ : 0 < τ)

include h hτ in
/-- The parameter is at most one and the disc of radius `4 / τ` is small in the coordinate. -/
theorem scale_bounds : τ ≤ 1 ∧ 4 / τ < 4 / l ∧ 4 ≤ 4 / τ := by
  have h1 := h.small
  have h2 := h.le_one
  rw [abs_of_pos hτ] at h1 h2
  exact ⟨h2, div_lt_div_of_pos_left four_pos h.pos (by linarith [h.pos]),
    by rw [le_div_iff₀ hτ]; linarith⟩

include h hτ in
/-- The closed disc of radius `3 / τ` lies in the domain of the scaled inverse coordinate. -/
theorem closedBall_radius_subset : closedBall (0 : ℂ) (3 / τ) ⊆ ball 0 (4 / l) :=
  closedBall_subset_ball ((div_lt_div_of_pos_right (by norm_num) hτ).trans (scale_bounds h hτ).2.1)

include h hτ in
/-- The pieces lie in the closed disc of radius `3 / τ`. -/
theorem freePiece_subset_closedBall (i : Fin 3) : freePiece τ i ⊆ closedBall 0 (3 / τ) :=
  (freePiece_subset_ball hτ (scale_bounds h hτ).1 i).trans ball_subset_closedBall

include h hτ in
/-- The pieces lie in the domain of the scaled inverse coordinate. -/
theorem freePiece_subset_scaled (i : Fin 3) : freePiece τ i ⊆ ball 0 (4 / l) :=
  (freePiece_subset_closedBall h hτ i).trans (closedBall_radius_subset h hτ)

include h hτ in
/-- The points `± 1` lie in the domain of the scaled inverse coordinate. -/
theorem sign_mem_ball {p : ℝ} (hp : p ^ 2 = 1) : (p : ℂ) ∈ ball (0 : ℂ) (4 / l) := by
  rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
  obtain ⟨-, h1, h2⟩ := scale_bounds h hτ
  nlinarith [sq_abs p, abs_nonneg p]

include h hτ in
/-- The point `5` is a point of the coordinate outside both circles. -/
theorem five_outside :
    (5 : ℂ) ∈ {e | 0 < lowerFn τ e ∧ 0 < upperFn τ e} ∩ ball (0 : ℂ) (4 / l) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · norm_num [lowerFn]
    linarith
  · norm_num [upperFn]
  · have h1 := h.small
    have h2 := h.le_one
    rw [mem_ball_zero_iff]
    norm_num
    rw [lt_div_iff₀ h.pos]
    linarith

include hc h in
/-- The scaled inverse coordinate carries its disc to the domain of the coordinate. -/
theorem freePoint_mem_source {e : ℂ} (he : e ∈ ball (0 : ℂ) (4 / l)) :
    freePoint c l e ∈ (c.coord 0).source :=
  (c.coord 0).map_target ((mem_ball_iff_mem_target hc h.pos).1 he)

include hc h in
/-- Every point of the domain of the coordinate is such a value. -/
theorem exists_freePoint_eq {x : D.Surface} (hx : x ∈ (c.coord 0).source) :
    ∃ e ∈ ball (0 : ℂ) (4 / l), freePoint c l e = x := by
  refine ⟨c.coord 0 x / l, (mem_ball_iff_mem_target hc h.pos).2 ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 h.pos.ne')]
    exact (c.coord 0).map_source hx
  · rw [freePoint, mul_div_cancel₀ _ (ofReal_ne_zero.2 h.pos.ne'), (c.coord 0).left_inv hx]

include hτ

/-- The circles of the diagram with the pair, in the coordinate. -/
theorem freePoint_mem_circleSet {e : ℂ} (he : e ∈ ball (0 : ℂ) (4 / l)) :
    (freePoint c l e ∈ circleSet (freePairData hc hdis h).addPair.lower ↔ lowerFn τ e = 0) ∧
      (freePoint c l e ∈ circleSet (freePairData hc hdis h).addPair.upper ↔ upperFn τ e = 0) := by
  have hn := notMem_of_mem_source hdis (freePoint_mem_source hc h he)
  simp only [mem_union, not_or] at hn
  have key : ∀ {k : ℂ} {r : ℝ}, (∀ e ∈ sphere k r, (l : ℂ) * e ∈ (c.coord 0).target) →
      (freePoint c l e ∈ freePoint c l '' sphere k r ↔ e ∈ sphere k r) := fun hs =>
    (isDisc_freePoint hc h.pos).injOn.mem_image_iff
      (fun x hx => (mem_ball_iff_mem_target hc h.pos).2 (hs x hx)) he
  constructor
  · rw [(freePairData hc hdis h).circleSet_lower, mem_union, or_iff_left
      (show freePoint c l e ∉ circleSet D.lower from hn.1.1),
      lowerFn_eq_zero_iff hτ]
    show _ ∈ range (freeLower c τ l) ↔ _
    rw [range_freeLower c h, key (h.sphere_mem_target hc).1]
  · rw [(freePairData hc hdis h).circleSet_upper, mem_union, or_iff_left
      (show freePoint c l e ∉ circleSet D.upper from hn.1.2),
      upperFn_eq_zero_iff]
    show _ ∈ range (freeUpper c τ l) ↔ _
    rw [range_freeUpper c h, key (h.sphere_mem_target hc).2]

/-- A point of the coordinate is off the circles of the diagram with the pair when it is on
neither circle of the plane. -/
theorem freePoint_notMem_iff {e : ℂ} (he : e ∈ ball (0 : ℂ) (4 / l)) :
    freePoint c l e ∉ circleSet (freePairData hc hdis h).addPair.lower ∪
      circleSet (freePairData hc hdis h).addPair.upper ↔ lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0 := by
  rw [mem_union, not_or, (freePoint_mem_circleSet hc hdis h hτ he).1,
    (freePoint_mem_circleSet hc hdis h hτ he).2]

include hc h in
/-- The preimage of a piece is open and lies in the image of the disc of radius `3 / τ`. -/
theorem isOpen_freeRegion (i : Fin 3) : IsOpen (freeRegion c τ l i) :=
  (isDisc_freePoint hc h.pos).isOpen_image (isOpen_freePiece i)
    (freePiece_subset_scaled h hτ i)

include hc h in
/-- The closure of the preimage of a piece is the image of points of the disc of radius `3 / τ`. -/
theorem closure_freeRegion_subset (i : Fin 3) :
    closure (freeRegion c τ l i) ⊆ freePoint c l '' closure (freePiece τ i) ∧
      closure (freePiece τ i) ⊆ closedBall 0 (3 / τ) := by
  have hsub := closure_minimal (freePiece_subset_closedBall h hτ i)
    isClosed_closedBall
  exact ⟨closure_minimal (image_mono subset_closure)
    (((isCompact_closedBall (0 : ℂ) (3 / τ)).of_isClosed_subset isClosed_closure
      hsub).image_of_continuousOn ((isDisc_freePoint hc h.pos).contMDiffOn.continuousOn.mono
        (hsub.trans (closedBall_radius_subset h hτ)))).isClosed, hsub⟩

/-- A point of the closure of a region outside it is on the circles. -/
theorem mem_circles_of_mem_closure {i : Fin 3} {x : D.Surface}
    (hx : x ∈ closure (freeRegion c τ l i)) (hn : x ∉ freeRegion c τ l i) :
    x ∈ circleSet (freePairData hc hdis h).addPair.lower ∪
      circleSet (freePairData hc hdis h).addPair.upper := by
  obtain ⟨hcl, hsub⟩ := closure_freeRegion_subset hc h hτ i
  obtain ⟨e, he, rfl⟩ := hcl hx
  have heb := closedBall_radius_subset h hτ (hsub he)
  by_contra hoff
  obtain ⟨h1, h2⟩ := (freePoint_notMem_iff hc hdis h hτ heb).1 hoff
  rcases eq_zero_of_mem_closure he (fun hp => hn (mem_image_of_mem _ hp)) with h3 | h3
  exacts [h1 h3, h2 h3]

/-- The preimages of the pieces are off the circles. -/
theorem freeRegion_subset_offCurves (i : Fin 3) :
    freeRegion c τ l i ⊆ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) := by
  rintro _ ⟨e, he, rfl⟩
  refine (freePoint_notMem_iff hc hdis h hτ (freePiece_subset_scaled h hτ i he)).2
    ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have := he.2; simp [h0] at this
  · have := he.1; simp [h0] at this

/-- **The preimages of the pieces are regions.** -/
theorem freeRegion_mem_regions (i : Fin 3) :
    freeRegion c τ l i ∈ regions (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) := by
  obtain ⟨⟨p, hp⟩⟩ := nonempty_homeomorph_freePiece hτ i |>.map fun e =>
    e.symm ⟨0, mem_ball_self one_pos⟩
  have hsub := freeRegion_subset_offCurves hc hdis h hτ i
  refine ⟨_, hsub (mem_image_of_mem _ hp), subset_antisymm ?_
    (((isPreconnected_freePiece hτ i).image _
      ((isDisc_freePoint hc h.pos).contMDiffOn.continuousOn.mono
        (freePiece_subset_scaled h hτ i))).subset_connectedComponentIn
      (mem_image_of_mem _ hp) hsub)⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_freeRegion hc h hτ i) (isClosed_closure (s := freeRegion c τ l i)).isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) (fun x hx => ?_)
    ⟨freePoint c l p, mem_connectedComponentIn (hsub (mem_image_of_mem _ hp)),
      mem_image_of_mem _ hp⟩
  by_contra hn
  rw [mem_union, not_or, mem_compl_iff, not_not] at hn
  exact connectedComponentIn_subset _ _ hx (mem_circles_of_mem_closure hc hdis h hτ hn.2 hn.1)

/-- The indicator of a region is constant near the points off the circles. -/
theorem eventually_indicator_freeRegion (i : Fin 3) {x : D.Surface}
    (hx : x ∉ circleSet (freePairData hc hdis h).addPair.lower ∪
      circleSet (freePairData hc hdis h).addPair.upper) :
    ∀ᶠ y in 𝓝 x, ((freeRegion c τ l i).indicator 1 y : ℤ) = (freeRegion c τ l i).indicator 1 x := by
  by_cases hxG : x ∈ freeRegion c τ l i
  · filter_upwards [(isOpen_freeRegion hc h hτ i).mem_nhds hxG] with y hy
    simp [hy, hxG]
  · have hcl : x ∉ closure (freeRegion c τ l i) := fun hcl =>
      hx (mem_circles_of_mem_closure hc hdis h hτ hcl hxG)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
    simp [hxG, show y ∉ freeRegion c τ l i from fun hy' => hy (subset_closure hy')]

/-- **A positive chart at a common point.**  At the point over `p = ± 1` the circles are the axes
of a positive chart whose quarters lie in the coordinate, in the regions given by the signs of the
quarter, the first times `p`. -/
theorem exists_freeChart {p : ℝ} (hp : p ^ 2 = 1) :
    ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 (freePoint c l p) Ψ ∧
      (∀ x ∈ Ψ.source,
        (x ∈ circleSet (freePairData hc hdis h).addPair.lower ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet (freePairData hc hdis h).addPair.upper ↔ (Ψ x).re = 0)) ∧
      ∀ j, quadrantPoint (CornerChart.onUniv Ψ) j ∈ (c.coord 0).source ∧
        ∀ i, quadrantPoint (CornerChart.onUniv Ψ) j ∈ freeRegion c τ l i ↔
          0 < (freeSign i).1 * ((-1 : ℝ) ^ ((j.val + 1) / 2) * p) ∧
            0 < (freeSign i).2 * (-1 : ℝ) ^ (j.val / 2) := by
  have hψ := isDisc_freePoint (c := c) hc h.pos
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have hpb := sign_mem_ball h hτ hp
  set F : ℂ → ℂ := fun e => Complex.equivRealProdCLM.symm (p * upperFn τ e, lowerFn τ e) with hF
  have hns : ContDiff ℝ ∞ fun e : ℂ => e.re * e.re + e.im * e.im :=
    (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  have hFs : ContDiff ℝ ∞ F := by
    refine Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.mul ?_).prodMk ?_)
    · rw [show upperFn τ = fun e => e.re * e.re + e.im * e.im - 1 - 2 * τ * e.im from
        funext fun e => by rw [upperFn, normSq_apply]]
      exact (hns.sub contDiff_const).sub (contDiff_const.mul imCLM.contDiff)
    · rw [show lowerFn τ = fun e => τ * (e.re * e.re + e.im * e.im - 1) + 2 * e.im from
        funext fun e => by rw [lowerFn, normSq_apply]]
      exact (contDiff_const.mul (hns.sub contDiff_const)).add (contDiff_const.mul imCLM.contDiff)
  have hF0 : F p = 0 := by simp [hF, lowerFn_upperFn_of_sq_eq_one hp]
  have hd : HasFDerivAt F (reCLM.smulRight (2 + (2 * p * τ : ℝ) * I) +
      imCLM.smulRight (-(2 * p * τ : ℝ) + 2 * I) : ℂ →L[ℝ] ℂ) (p : ℂ) := by
    have hre : HasFDerivAt (fun e : ℂ => e.re) reCLM (p : ℂ) := reCLM.hasFDerivAt
    have him : HasFDerivAt (fun e : ℂ => e.im) imCLM (p : ℂ) := imCLM.hasFDerivAt
    have hn := (hre.mul hre).add (him.mul him)
    refine HasFDerivAt.congr_fderiv
      (HasFDerivAt.congr_of_eventuallyEq
        (Complex.equivRealProdCLM.symm.hasFDerivAt.comp (p : ℂ)
          ((((hn.sub_const 1).sub (him.const_mul (2 * τ))).const_mul p).prodMk
            (((hn.sub_const 1).const_mul τ).add (him.const_mul 2))))
        (Eventually.of_forall fun e => by
          simp [F, upperFn, lowerFn, normSq_apply])) ?_
    ext v
    apply Complex.ext <;>
      simp <;> first | linear_combination (2 * v.re) * hp | ring
  have hdet : 0 < (fderiv ℝ F p).det := by
    rw [hd.fderiv, det_reCLM_smulRight_add]
    simp
    nlinarith
  obtain ⟨Ψ, r, hr, hΨ, hsrc⟩ := HS.exists_straightening_coordinates hψ.isOpen hψ.contMDiffOn
    hψ.injOn hpb hFs hF0 (mul_pos (hψ.det_pos _ hpb) hdet) (N := univ) univ_mem
  refine ⟨Ψ, hΨ, fun x hx => ?_, fun j => ?_⟩
  · obtain ⟨e, he, -, rfl, hΨe⟩ := hsrc x hx
    rw [(freePoint_mem_circleSet hc hdis h hτ he).1, (freePoint_mem_circleSet hc hdis h hτ he).2,
      hΨe]
    simp [hF, hr.ne', hp0]
  · set w : ℂ := (1 + I) / 2 * I ^ j.val with hw
    have hwt : w ∈ Ψ.target := by
      rw [hΨ.target_eq]
      exact sector_subset_ball j (CornerChart.middle_mem_sector j)
    obtain ⟨e, he, -, hex, hΨe⟩ := hsrc _ (Ψ.map_target hwt)
    rw [Ψ.right_inv hwt] at hΨe
    obtain ⟨-, hre, him⟩ := (mem_sector_iff j w).1 (CornerChart.middle_mem_sector j)
    have hre' : w.re = r⁻¹ * (p * upperFn τ e) := by rw [hΨe]; simp [hF]
    have him' : w.im = r⁻¹ * lowerFn τ e := by rw [hΨe]; simp [hF]
    rw [hre', mul_left_comm] at hre
    rw [him', mul_left_comm] at him
    have h1 : 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * p * upperFn τ e :=
      (pos_of_mul_pos_right hre (inv_pos.2 hr).le).trans_eq (mul_assoc _ _ _).symm
    have h2 := pos_of_mul_pos_right him (inv_pos.2 hr).le
    have hq : quadrantPoint (CornerChart.onUniv Ψ) j = freePoint c l e :=
      (CornerChart.onUniv_symm_apply Ψ _).trans hex.symm
    refine ⟨hq ▸ freePoint_mem_source hc h he, fun i => ?_⟩
    rw [hq, freeRegion, hψ.injOn.mem_image_iff
      (freePiece_subset_scaled h hτ i) he]
    exact and_congr (mul_pos_iff_of_sign_eq h1) (mul_pos_iff_of_sign_eq h2)

/-- The two common points are crossings of the diagram with the pair. -/
theorem freePoint_mem_crossings {p : ℝ} (hp : p ^ 2 = 1) :
    freePoint c l p ∈ circleSet (freePairData hc hdis h).addPair.lower ∩
      circleSet (freePairData hc hdis h).addPair.upper := by
  obtain ⟨Ψ, hΨ, hax, -⟩ := exists_freeChart hc hdis h hτ hp
  obtain ⟨h1, h2⟩ := hax _ hΨ.mem_source
  rw [hΨ.map_self] at h1 h2
  exact ⟨h1.2 rfl, h2.2 rfl⟩

/-- A crossing of the diagram with the pair is one of the two common points or lies outside the
coordinate. -/
theorem eq_or_notMem_source {x : D.Surface}
    (hx : x ∈ circleSet (freePairData hc hdis h).addPair.lower ∩
      circleSet (freePairData hc hdis h).addPair.upper) :
    x = freePoint c l (1 : ℝ) ∨ x = freePoint c l (-1 : ℝ) ∨ x ∉ (c.coord 0).source := by
  by_cases hs : x ∈ (c.coord 0).source
  · obtain ⟨e, he, rfl⟩ := exists_freePoint_eq hc h hs
    have h1 := (freePoint_mem_circleSet hc hdis h hτ he).1.1 hx.1
    have h2 := (freePoint_mem_circleSet hc hdis h hτ he).2.1 hx.2
    rcases (mem_both_iff hτ.ne').1
      ⟨(lowerFn_eq_zero_iff hτ).1 h1, upperFn_eq_zero_iff.1 h2⟩ with rfl | rfl
    · exact Or.inl (by push_cast; rfl)
    · exact Or.inr (Or.inl (by push_cast; rfl))
  · exact Or.inr (Or.inr hs)

/-- **At a common point** each region has point measure `1 / 4`. -/
theorem pointMeasureAt_freeRegion (i : Fin 3) {p : ℝ} (hp : p ^ 2 = 1) :
    pointMeasureAt (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) ((freeRegion c τ l i).indicator 1)
      (freePoint c l p) = 1 / 4 := by
  classical
  obtain ⟨Ψ, hΨ, hax, hq⟩ := exists_freeChart hc hdis h hτ hp
  have hreg := BP.eq_on_regions (D := (freePairData hc hdis h).addPair)
    fun x hx => eventually_indicator_freeRegion hc hdis h hτ i hx
  rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ (freePairData hc hdis h).addPair.lower)
    (b := range ∘ (freePairData hc hdis h).addPair.upper) hreg
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
  have hval : ∀ j, ((freeRegion c τ l i).indicator 1 (quadrantPoint (CornerChart.onUniv Ψ) j) : ℤ)
      = if 0 < (freeSign i).1 * ((-1 : ℝ) ^ ((j.val + 1) / 2) * p) ∧
          0 < (freeSign i).2 * (-1 : ℝ) ^ (j.val / 2) then 1 else 0 := by
    intro j
    simp only [indicator_apply, Pi.one_apply]
    exact if_congr ((hq j).2 i) rfl rfl
  simp only [hval]
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl]
  simp only [Finset.sum_insert (show (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) by decide),
    Finset.sum_insert (show (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) by decide),
    Finset.sum_insert (show (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) by decide),
    Finset.sum_singleton, ZMod.val_zero, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  rcases sq_eq_one_iff.1 hp with rfl | rfl <;> fin_cases i <;> norm_num [freeSign]

/-- Away from the two common points the regions have point measure zero. -/
theorem pointMeasureAt_freeRegion_eq_zero (i : Fin 3) {x : D.Surface}
    (hx : x ∈ circleSet (freePairData hc hdis h).addPair.lower ∩
      circleSet (freePairData hc hdis h).addPair.upper)
    (hs : x ∉ (c.coord 0).source) :
    pointMeasureAt (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) ((freeRegion c τ l i).indicator 1) x =
      0 := by
  refine BP.pointMeasureAt_eq_zero (freePairData hc hdis h).addPair
    (fun y hy => eventually_indicator_freeRegion hc hdis h hτ i hy) hx ?_
  obtain ⟨hcl, hsub⟩ := closure_freeRegion_subset hc h hτ i
  have hn : x ∉ closure (freeRegion c τ l i) := fun hxc => hs (by
    obtain ⟨e, he, rfl⟩ := hcl hxc
    exact freePoint_mem_source hc h (closedBall_radius_subset h hτ (hsub he)))
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
  exact indicator_of_notMem (fun hy' => hy (subset_closure hy')) _

/-- **The Euler measure of each region** is one half. -/
theorem eulerMeasure_freeRegion (i : Fin 3) :
    eulerMeasure (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) ((freeRegion c τ l i).indicator 1) =
      1 / 2 := by
  have hsub := freePiece_subset_closedBall h hτ i
  obtain ⟨e⟩ := nonempty_homeomorph_freePiece hτ i
  have hψ := isDisc_freePoint (c := c) hc h.pos
  obtain ⟨g⟩ := BP.nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) (3 / τ))
    (hψ.contMDiffOn.continuousOn.mono (closedBall_radius_subset h hτ))
    (hψ.injOn.mono (closedBall_radius_subset h hτ)) hsub
  refine BP.eulerMeasure_bigonRegion (freePairData hc hdis h).addPair
    (freeRegion_mem_regions hc hdis h hτ i) ⟨g.trans e⟩
    (p₀ := freePoint c l (1 : ℝ)) (p₁ := freePoint c l (-1 : ℝ)) ?_ ?_ ?_
  · intro he
    have hb := fun (p : ℝ) (hp : p ^ 2 = 1) => sign_mem_ball h hτ hp
    exact absurd (ofReal_injective (hψ.injOn (hb 1 (by norm_num)) (hb (-1) (by norm_num)) he))
      (by norm_num)
  · rintro p (rfl | rfl)
    · exact ⟨(BP.isCrossing_iff _).2 (freePoint_mem_crossings hc hdis h hτ (by norm_num)),
        pointMeasureAt_freeRegion hc hdis h hτ i (by norm_num)⟩
    · exact ⟨(BP.isCrossing_iff _).2 (freePoint_mem_crossings hc hdis h hτ (by norm_num)),
        pointMeasureAt_freeRegion hc hdis h hτ i (by norm_num)⟩
  · intro p hp h1 h2
    have hp' := (BP.isCrossing_iff _).1 hp
    rcases eq_or_notMem_source hc hdis h hτ hp' with h3 | h3 | h3
    exacts [absurd h3 h1, absurd h3 h2, pointMeasureAt_freeRegion_eq_zero hc hdis h hτ i hp' h3]

end FloerAnalysis.Link

end
