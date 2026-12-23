/-
The closed disk as a closed half disk, an edge of the triangle going to the diameter.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Straightening an edge of a triangle

A continuous bijection of the closed unit disk with its upper half takes the edge of the model
triangle between `-1` and `-i` to the diameter, the vertex `-i` to `1`, and fixes
`-1` and `i`.  It is the automorphism of the disk that takes this edge to the lower half circle,
followed by a vertical contraction of the disk to its upper half.  Two triangles that agree on this edge make up a disk
with two edges, one in each half.

## Main definitions

* `FloerAnalysis.HS.straightenEdge`: the map to the upper half.
* `FloerAnalysis.HS.foldBack`: its inverse, the same on the two halves.
-/

noncomputable section

open Complex Metric Set
open scoped Real ComplexConjugate

namespace FloerAnalysis.HS

/-- The numerator of the automorphism of the disk that takes the edge to the lower half circle. -/
def flatNum (z : ℂ) : ℂ := (3 + I) * z + (1 + I)

/-- The denominator of that automorphism. -/
def flatDen (z : ℂ) : ℂ := (1 - I) * z + (3 - I)

/-- The numerator of the inverse automorphism. -/
def bendNum (z : ℂ) : ℂ := (3 - I) * z - (1 + I)

/-- The denominator of the inverse automorphism. -/
def bendDen (z : ℂ) : ℂ := (-1 + I) * z + (3 + I)

/-- The squared moduli of numerator and denominator differ as the point does from the circle. -/
theorem normSq_flatNum_sub (z : ℂ) :
    normSq (flatNum z) - normSq (flatDen z) = 8 * (normSq z - 1) := by
  simp only [flatNum, flatDen, normSq_apply, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
    re_ofNat, im_ofNat, I_re, I_im, one_re, one_im]
  ring

/-- The same for the inverse automorphism. -/
theorem normSq_bendNum_sub (z : ℂ) :
    normSq (bendNum z) - normSq (bendDen z) = 8 * (normSq z - 1) := by
  simp only [bendNum, bendDen, normSq_apply, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
    re_ofNat, im_ofNat, I_re, I_im, one_re, one_im, neg_re, neg_im]
  ring

/-- The denominator has no zero on the closed disk. -/
theorem flatDen_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : flatDen z ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [flatDen] at h1 h2
  have hn : z.re * z.re + z.im * z.im ≤ 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [normSq_apply] at this
    nlinarith [norm_nonneg z]
  nlinarith

/-- The denominator of the inverse has no zero on the closed disk. -/
theorem bendDen_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : bendDen z ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [bendDen] at h1 h2
  have hn : z.re * z.re + z.im * z.im ≤ 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [normSq_apply] at this
    nlinarith [norm_nonneg z]
  nlinarith

/-- The automorphism of the disk that takes the edge to the lower half circle. -/
def flatMap (z : ℂ) : ℂ := flatNum z / flatDen z

/-- The inverse automorphism. -/
def bendMap (z : ℂ) : ℂ := bendNum z / bendDen z

/-- The automorphism keeps the disk and the circle. -/
theorem norm_flatMap {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖flatMap z‖ ≤ 1 ∧ (‖z‖ = 1 → ‖flatMap z‖ = 1) := by
  have h := normSq_flatNum_sub z
  have hd : 0 < ‖flatDen z‖ := norm_pos_iff.2 (flatDen_ne_zero hz)
  simp only [normSq_eq_norm_sq] at h
  rw [flatMap, norm_div, div_le_one hd, div_eq_one_iff_eq hd.ne']
  refine ⟨?_, fun h1 => ?_⟩
  · nlinarith [norm_nonneg (flatNum z), norm_nonneg z]
  · rw [h1] at h
    nlinarith [norm_nonneg (flatNum z)]

/-- The inverse keeps the disk and the circle. -/
theorem norm_bendMap {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖bendMap z‖ ≤ 1 ∧ (‖z‖ = 1 → ‖bendMap z‖ = 1) := by
  have h := normSq_bendNum_sub z
  have hd : 0 < ‖bendDen z‖ := norm_pos_iff.2 (bendDen_ne_zero hz)
  simp only [normSq_eq_norm_sq] at h
  rw [bendMap, norm_div, div_le_one hd, div_eq_one_iff_eq hd.ne']
  refine ⟨?_, fun h1 => ?_⟩
  · nlinarith [norm_nonneg (bendNum z), norm_nonneg z]
  · rw [h1] at h
    nlinarith [norm_nonneg (bendNum z)]

/-- The inverse undoes the automorphism. -/
theorem bendMap_flatMap {z : ℂ} (hz : ‖z‖ ≤ 1) : bendMap (flatMap z) = z := by
  have hd := flatDen_ne_zero hz
  have hd' := bendDen_ne_zero (norm_flatMap hz).1
  rw [bendMap, div_eq_iff hd']
  simp only [bendNum, bendDen, flatMap]
  field_simp
  simp only [flatNum, flatDen]
  ring

/-- The automorphism undoes its inverse. -/
theorem flatMap_bendMap {z : ℂ} (hz : ‖z‖ ≤ 1) : flatMap (bendMap z) = z := by
  have hd := bendDen_ne_zero hz
  have hd' := flatDen_ne_zero (norm_bendMap hz).1
  rw [flatMap, div_eq_iff hd']
  simp only [flatNum, flatDen, bendMap]
  field_simp
  simp only [bendNum, bendDen]
  ring

/-- Half the height of the disk above a point. -/
def height (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/-- A point of the closed disk lies between the half circles over its real part. -/
theorem abs_im_le_height {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.im| ≤ height z.re := by
  refine Real.abs_le_sqrt ?_
  have h := Complex.normSq_eq_norm_sq z
  rw [normSq_apply] at h
  nlinarith [norm_nonneg z]

/-- A point between the half circles over its real part is in the closed disk. -/
theorem norm_mk_le_one {x y : ℝ} (hx : x ^ 2 ≤ 1) (hy : |y| ≤ height x) :
    ‖(⟨x, y⟩ : ℂ)‖ ≤ 1 := by
  have h1 := Real.sq_sqrt (sub_nonneg.2 hx)
  have h2 : |y| ^ 2 ≤ height x ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs, height, h1] at h2
  have h := Complex.normSq_eq_norm_sq (⟨x, y⟩ : ℂ)
  rw [normSq_apply] at h
  simp only at h
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

/-- The square of the real part of a point of the disk is at most one. -/
theorem sq_re_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : z.re ^ 2 ≤ 1 := by
  have := (Complex.abs_re_le_norm z).trans hz
  rwa [sq_le_one_iff_abs_le_one]

/-- A point of the circle lies on one of the half circles over its real part. -/
theorem abs_im_eq_height {z : ℂ} (hz : ‖z‖ = 1) : |z.im| = height z.re := by
  rw [← Real.sqrt_sq_eq_abs, height]
  congr 1
  have h := Complex.normSq_eq_norm_sq z
  rw [normSq_apply, hz] at h
  nlinarith

/-- The bijection of the closed disk with its upper half that takes the edge from `-1` to `-i` to
the diameter. -/
def straightenEdge (z : ℂ) : ℂ :=
  ⟨(flatMap z).re, ((flatMap z).im + height (flatMap z).re) / 2⟩

/-- The inverse of `straightenEdge` on the upper half, extended symmetrically to the lower one. -/
def foldBack (z : ℂ) : ℂ :=
  bendMap ⟨z.re, 2 * |z.im| - height z.re⟩

/-- The image is in the upper half disk. -/
theorem straightenEdge_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖straightenEdge z‖ ≤ 1 ∧ 0 ≤ (straightenEdge z).im := by
  have hw := (norm_flatMap hz).1
  have h := abs_le.1 (abs_im_le_height hw)
  refine ⟨norm_mk_le_one (sq_re_le_one hw) ?_, ?_⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [straightenEdge]
    linarith

/-- The intermediate point of `foldBack` is in the disk. -/
theorem norm_unfold_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(⟨z.re, 2 * |z.im| - height z.re⟩ : ℂ)‖ ≤ 1 :=
  norm_mk_le_one (sq_re_le_one hz) (abs_le.2
    ⟨by linarith [abs_nonneg z.im], by linarith [abs_im_le_height hz]⟩)

/-- The inverse is in the disk. -/
theorem norm_foldBack {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖foldBack z‖ ≤ 1 :=
  (norm_bendMap (norm_unfold_le hz)).1

/-- The inverse does not tell the halves apart. -/
theorem foldBack_conj (z : ℂ) : foldBack (conj z) = foldBack z := by
  simp [foldBack]

/-- The inverse undoes the straightening. -/
theorem foldBack_straightenEdge {z : ℂ} (hz : ‖z‖ ≤ 1) : foldBack (straightenEdge z) = z := by
  have h := (straightenEdge_mem hz).2
  have e : (⟨(straightenEdge z).re, 2 * |(straightenEdge z).im| - height (straightenEdge z).re⟩ : ℂ)
      = flatMap z := by
    refine Complex.ext rfl ?_
    rw [abs_of_nonneg h]
    simp only [straightenEdge]
    ring
  rw [foldBack, e, bendMap_flatMap hz]

/-- On the upper half the straightening undoes the inverse. -/
theorem straightenEdge_foldBack {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : 0 ≤ z.im) :
    straightenEdge (foldBack z) = z := by
  simp only [straightenEdge, foldBack, flatMap_bendMap (norm_unfold_le hz)]
  refine Complex.ext rfl ?_
  simp only [abs_of_nonneg hi]
  ring

/-- The straightening is continuous on the closed disk. -/
theorem continuousOn_straightenEdge : ContinuousOn straightenEdge (closedBall 0 1) := by
  have hf : ContinuousOn flatMap (closedBall 0 1) :=
    ContinuousOn.div (by unfold flatNum; fun_prop) (by unfold flatDen; fun_prop) fun z hz =>
      flatDen_ne_zero (mem_closedBall_zero_iff.1 hz)
  have hg : Continuous fun w : ℂ => (⟨w.re, (w.im + height w.re) / 2⟩ : ℂ) := by
    have : (fun w : ℂ => (⟨w.re, (w.im + height w.re) / 2⟩ : ℂ)) =
        fun w => equivRealProdCLM.symm (w.re, (w.im + height w.re) / 2) :=
      funext fun w => by apply Complex.ext <;> simp
    rw [this]
    unfold height
    fun_prop
  exact hg.comp_continuousOn hf

/-- The inverse is continuous on the closed disk. -/
theorem continuousOn_foldBack : ContinuousOn foldBack (closedBall 0 1) := by
  have hb : ContinuousOn bendMap (closedBall 0 1) :=
    ContinuousOn.div (by unfold bendNum; fun_prop) (by unfold bendDen; fun_prop) fun z hz =>
      bendDen_ne_zero (mem_closedBall_zero_iff.1 hz)
  have hg : Continuous fun w : ℂ => (⟨w.re, 2 * |w.im| - height w.re⟩ : ℂ) := by
    have : (fun w : ℂ => (⟨w.re, 2 * |w.im| - height w.re⟩ : ℂ)) =
        fun w => equivRealProdCLM.symm (w.re, 2 * |w.im| - height w.re) :=
      funext fun w => by apply Complex.ext <;> simp
    rw [this]
    unfold height
    fun_prop
  exact hb.comp hg.continuousOn fun z hz =>
    mem_closedBall_zero_iff.2 (norm_unfold_le (mem_closedBall_zero_iff.1 hz))

/-- The values of the automorphism on the circle. -/
theorem flatMap_mul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    0 < 3 + 2 * z.re + z.im ∧
      (flatMap z).re * (3 + 2 * z.re + z.im) = 1 + 2 * z.re - z.im ∧
      (flatMap z).im * (3 + 2 * z.re + z.im) = 2 * (1 + z.re + z.im) := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hpos : 0 < 3 + 2 * z.re + z.im := by
    nlinarith [sq_nonneg (z.re + 1), sq_nonneg (z.im + 1), sq_nonneg z.im]
  have hd := flatDen_ne_zero hz.le
  have hN : normSq (flatDen z) = 4 * (3 + 2 * z.re + z.im) := by
    simp [flatDen, normSq_apply]
    nlinarith
  refine ⟨hpos, ?_, ?_⟩
  · rw [flatMap, div_re, hN]
    field_simp
    simp [flatDen, flatNum]
    nlinarith
  · rw [flatMap, div_im, hN]
    field_simp
    simp [flatDen, flatNum]
    nlinarith

/-- The values of the inverse automorphism on the circle. -/
theorem bendMap_mul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    0 < 3 - z.re - 2 * z.im ∧
      (bendMap z).re * (3 - z.re - 2 * z.im) = 2 * (z.re + z.im - 1) ∧
      (bendMap z).im * (3 - z.re - 2 * z.im) = 2 * z.im - z.re - 1 := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hpos : 0 < 3 - z.re - 2 * z.im := by
    nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.im - 1), sq_nonneg z.re]
  have hd := bendDen_ne_zero hz.le
  have hN : normSq (bendDen z) = 4 * (3 - z.re - 2 * z.im) := by
    simp [bendDen, normSq_apply]
    nlinarith
  refine ⟨hpos, ?_, ?_⟩
  · rw [bendMap, div_re, hN]
    field_simp
    simp [bendDen, bendNum]
    nlinarith
  · rw [bendMap, div_im, hN]
    field_simp
    simp [bendDen, bendNum]
    nlinarith

/-- The edge from `-1` to `-i` goes to the diameter. -/
theorem straightenEdge_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (hr : z.re ≤ 0) (hi : z.im ≤ 0) :
    (straightenEdge z).im = 0 := by
  obtain ⟨hpos, -, him⟩ := flatMap_mul_of_norm_eq_one hz
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have h0 : 1 + z.re + z.im ≤ 0 := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hr hi]
  have h1 : (flatMap z).im ≤ 0 := by nlinarith
  simp only [straightenEdge, ← abs_im_eq_height ((norm_flatMap hz.le).2 hz), abs_of_nonpos h1]
  ring

/-- The two other edges go to the upper half circle. -/
theorem straightenEdge_of_upper {z : ℂ} (hz : ‖z‖ = 1) (h : 0 ≤ z.re ∨ 0 ≤ z.im) :
    straightenEdge z = flatMap z ∧ ‖straightenEdge z‖ = 1 := by
  obtain ⟨hpos, -, him⟩ := flatMap_mul_of_norm_eq_one hz
  have hn := (norm_flatMap hz.le).2 hz
  have h1 : 0 ≤ (flatMap z).im := by
    have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq hz)
    have hi := abs_le.1 ((Complex.abs_im_le_norm z).trans_eq hz)
    have : 0 ≤ 1 + z.re + z.im := by rcases h with h | h <;> linarith
    nlinarith
  have e : straightenEdge z = flatMap z := by
    refine Complex.ext rfl ?_
    simp only [straightenEdge, ← abs_im_eq_height hn, abs_of_nonneg h1]
    ring
  exact ⟨e, e ▸ hn⟩

/-- The straightening takes the right edge to the right quarter of the circle. -/
theorem straightenEdge_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) (hr : 0 ≤ z.re) :
    0 ≤ (straightenEdge z).re := by
  obtain ⟨hpos, hre, -⟩ := flatMap_mul_of_norm_eq_one hz
  have hi := abs_le.1 ((Complex.abs_im_le_norm z).trans_eq hz)
  change 0 ≤ (flatMap z).re
  nlinarith

/-- The straightening takes the edge from `i` to `-1` to the left quarter of the circle. -/
theorem straightenEdge_re_nonpos {z : ℂ} (hz : ‖z‖ = 1) (hr : z.re ≤ 0) (hi : 0 ≤ z.im) :
    (straightenEdge z).re ≤ 0 := by
  obtain ⟨hpos, hre, -⟩ := flatMap_mul_of_norm_eq_one hz
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have h1 : 1 + 2 * z.re - z.im ≤ 0 := by nlinarith
  change (flatMap z).re ≤ 0
  nlinarith

/-- The inverse takes the circle to the two other edges, its right half to the right edge and its
left half to the edge from `i` to `-1`. -/
theorem foldBack_circle {z : ℂ} (hz : ‖z‖ = 1) :
    ‖foldBack z‖ = 1 ∧ (0 ≤ z.re → 0 ≤ (foldBack z).re) ∧
      (z.re ≤ 0 → (foldBack z).re ≤ 0 ∧ 0 ≤ (foldBack z).im) := by
  have e : (⟨z.re, 2 * |z.im| - height z.re⟩ : ℂ) = ⟨z.re, |z.im|⟩ :=
    Complex.ext rfl (by rw [← abs_im_eq_height hz]; ring)
  have hn : ‖(⟨z.re, |z.im|⟩ : ℂ)‖ = 1 := by
    rw [← hz, Complex.norm_def, Complex.norm_def, normSq_apply, normSq_apply, abs_mul_abs_self]
  obtain ⟨hpos, hre, him⟩ := bendMap_mul_of_norm_eq_one hn
  simp only at hpos hre him
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have ha := abs_mul_abs_self z.im
  have h0 := abs_nonneg z.im
  have hr1 := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq hz)
  have hi1 := (Complex.abs_im_le_norm z).trans_eq hz
  simp only [foldBack, e]
  refine ⟨(norm_bendMap hn.le).2 hn, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · have : 0 ≤ z.re + |z.im| - 1 := by nlinarith
    nlinarith
  · nlinarith
  · have : 0 ≤ 2 * |z.im| - z.re - 1 := by nlinarith
    nlinarith

/-- The inverse takes the diameter to the edge from `-1` to `-i`. -/
theorem foldBack_diameter {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : z.im = 0) :
    ‖foldBack z‖ = 1 ∧ (foldBack z).re ≤ 0 ∧ (foldBack z).im ≤ 0 := by
  have hs := Real.sq_sqrt (sub_nonneg.2 (sq_re_le_one hz))
  have h0 : 0 ≤ height z.re := Real.sqrt_nonneg _
  have hn : ‖(⟨z.re, -height z.re⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, normSq_apply, Real.sqrt_eq_one]
    simp only [height] at hs ⊢
    nlinarith
  obtain ⟨hpos, hre, him⟩ := bendMap_mul_of_norm_eq_one hn
  simp only at hpos hre him
  have hr1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  simp only [foldBack, hi, abs_zero, mul_zero, zero_sub]
  refine ⟨(norm_bendMap hn.le).2 hn, ?_, ?_⟩ <;> nlinarith

/-- The vertex `-i` goes to `1`. -/
theorem straightenEdge_neg_I : straightenEdge (-I) = 1 := by
  obtain ⟨-, hre, him⟩ := flatMap_mul_of_norm_eq_one (z := -I) (by simp)
  rw [(straightenEdge_of_upper (z := -I) (by simp) (Or.inl (by simp))).1]
  simp at hre him
  norm_num at hre him
  apply Complex.ext <;> simp <;> linarith

/-- The vertex `i` stays. -/
theorem straightenEdge_I : straightenEdge I = I := by
  obtain ⟨-, hre, him⟩ := flatMap_mul_of_norm_eq_one (z := I) (by simp)
  rw [(straightenEdge_of_upper (z := I) (by simp) (Or.inr (by simp))).1]
  simp at hre him
  norm_num at hre him
  apply Complex.ext <;> simp <;> linarith

/-- The vertex `-1` stays. -/
theorem straightenEdge_neg_one : straightenEdge (-1) = -1 := by
  obtain ⟨-, hre, him⟩ := flatMap_mul_of_norm_eq_one (z := -1) (by simp)
  rw [(straightenEdge_of_upper (z := -1) (by simp) (Or.inr (by simp))).1]
  simp at hre him
  norm_num at hre him
  apply Complex.ext <;> simp <;> linarith

/-- Both poles fold back to `i`. -/
theorem foldBack_I : foldBack I = I := by
  conv_lhs => rw [← straightenEdge_I]
  exact foldBack_straightenEdge (by simp)

/-- The lower pole folds back to `i`, too. -/
theorem foldBack_neg_I : foldBack (-I) = I := by
  rw [← conj_I, foldBack_conj, foldBack_I]

end FloerAnalysis.HS
