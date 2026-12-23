/-
Slam dunks about the holes of a rectangle as one surgery map.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.SlamBlock.Rings
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.SlamBlock.Turn

/-!
# The block of slam dunks

Near a rectangle with `g` holes in the plane `x₁ = 0` there is a surgery map of the sphere to
itself on `g` rings about the holes and `g` meridians of the rings, with the coefficients `0 / 1`,
that is the identity away from the rectangle.  A chart `b` of space carries a box about the
rectangle into the surroundings, the slots `x₀ = i` to upright pieces of the meridians, and on
the rectangle the surgery map undoes it.

## Main definitions

* `FieldTheoryResults.Orbifold.holedRect g`: the rectangle with the holes.
* `FieldTheoryResults.Orbifold.markedBox g`: the box about it.

## Main results

* `FieldTheoryResults.Orbifold.exists_slamBlock`: the surgery map.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Complex (I)
open Knot (Link Tube stereoInv radialShrink)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The rectangle `[-1/2, g - 1/2] × [-1/2, 1/2]` of the plane `x₁ = 0` without the open discs of
radius `1/4` about `0, …, g - 1`. -/
def holedRect (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 1 = 0 ∧ x 0 ∈ Icc (-1 / 2 : ℝ) ((g : ℝ) - 1 / 2) ∧ x 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
    ∀ i : Fin g, 1 / 16 ≤ (x 0 - (i : ℕ)) ^ 2 + (x 2) ^ 2}

/-- The box about the holed rectangle. -/
def markedBox (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc (-1 : ℝ) g ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1}

/-- The surroundings of the holed rectangle in its plane. -/
def slotFrame (g : ℕ) (η : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc (-1 / 2 - η) ((g : ℝ) - 1 / 2 + η) ∧ |z.im| ≤ 1 / 2 + η ∧
    ∀ i : Fin g, 1 / 4 - η ≤ ‖z - (i : ℕ)‖}

variable {g : ℕ} {η : ℝ}

/-- The surroundings are compact. -/
theorem isCompact_slotFrame : IsCompact (slotFrame g η) := by
  refine ((isCompact_Icc.prod isCompact_Icc).image
    Complex.equivRealProdCLM.symm.continuous).of_isClosed_subset ?_ fun z hz =>
      ⟨(z.re, z.im), ⟨hz.1, abs_le.1 hz.2.1⟩, Complex.equivRealProdCLM.symm_apply_apply z⟩
  simp only [slotFrame, ofPred_and, ofPred_forall]
  exact (isClosed_Icc.preimage Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_im.abs continuous_const).inter
      (isClosed_iInter fun i => isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm))

/-- Points of the surroundings at small heights are close to the holed rectangle. -/
theorem slotEquiv_mem_thickening (hη : 0 ≤ η) (hη20 : η ≤ 1 / 20) {z : ℂ} {s d : ℝ}
    (hz : z ∈ slotFrame g η) (hd : 5 * η + |s| < d) :
    slotEquiv (z, s) ∈ thickening d (holedRect g) := by
  obtain ⟨⟨hz0, hz1⟩, hz2, hz3⟩ := hz
  obtain ⟨hz2, hz2'⟩ := abs_le.1 hz2
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  set z' : ℂ := ⟨max (-1 / 2) (min z.re (g - 1 / 2)), max (-1 / 2) (min z.im (1 / 2))⟩ with hz'
  have hre : z'.re ∈ Icc (-1 / 2 : ℝ) (g - 1 / 2) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have him : z'.im ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hclamp : ∀ {a b x : ℝ}, a ≤ b → a - η ≤ x → x ≤ b + η → |x - max a (min x b)| ≤ η := by
    intro a b x hab h1 h2
    rw [abs_le]
    rcases le_total x b with hb | hb
    · rw [min_eq_left hb]
      rcases le_total a x with ha | ha
      · rw [max_eq_right ha]
        constructor <;> linarith
      · rw [max_eq_left ha]
        constructor <;> linarith
    · rw [min_eq_right hb, max_eq_right hab]
      constructor <;> linarith
  have hdist : ‖z - z'‖ ≤ 2 * η := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := hclamp (a := -1 / 2) (b := g - 1 / 2) (x := z.re) (by linarith) hz0 hz1
    have h2 := hclamp (a := -1 / 2) (b := 1 / 2) (x := z.im) (by norm_num) (by linarith) hz2'
    simp only [Complex.sub_re, Complex.sub_im, hz']
    linarith
  obtain ⟨w, hw0, hw1, hw2, hw⟩ : ∃ w : ℂ, w.re ∈ Icc (-1 / 2 : ℝ) (g - 1 / 2) ∧
      w.im ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ (∀ i : Fin g, 1 / 4 ≤ ‖w - (i : ℕ)‖) ∧
      ‖z - w‖ ≤ 5 * η := by
    by_cases hh : ∀ i : Fin g, 1 / 4 ≤ ‖z' - (i : ℕ)‖
    · exact ⟨z', hre, him, hh, hdist.trans (by linarith)⟩
    push Not at hh
    obtain ⟨k, hk⟩ := hh
    have htri := norm_sub_le_norm_sub_add_norm_sub z z' ((k : ℕ) : ℂ)
    have hpos : 0 < ‖z' - (k : ℕ)‖ := by linarith [hz3 k]
    set c : ℝ := 1 / 4 / ‖z' - (k : ℕ)‖ with hc
    set w : ℂ := (k : ℕ) + c • (z' - (k : ℕ)) with hw
    have hwn : ‖w - (k : ℕ)‖ = 1 / 4 := by
      rw [hw, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hc,
        div_mul_cancel₀ _ hpos.ne']
    have hwz : ‖z' - w‖ ≤ 3 * η := by
      rw [show z' - w = (1 - c) • (z' - (k : ℕ)) by rw [hw, sub_smul, one_smul]; ring, norm_smul,
        Real.norm_eq_abs, abs_of_nonpos, neg_mul, sub_mul, one_mul, hc,
        div_mul_cancel₀ _ hpos.ne']
      · linarith [hz3 k]
      · rw [sub_nonpos, hc, one_le_div hpos]
        exact hk.le
    have hk' : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    have hwre := abs_le.1 ((Complex.abs_re_le_norm (w - (k : ℕ))).trans_eq hwn)
    have hwim := abs_le.1 ((Complex.abs_im_le_norm (w - (k : ℕ))).trans_eq hwn)
    simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
      sub_zero] at hwre hwim
    refine ⟨w, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun i => ?_,
      (norm_sub_le_norm_sub_add_norm_sub z z' w).trans (by linarith)⟩
    rcases eq_or_ne i k with rfl | hik
    · exact hwn.ge
    · have h1 : (1 : ℝ) ≤ ‖((k : ℕ) : ℂ) - (i : ℕ)‖ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        rcases lt_or_gt_of_ne (Fin.val_ne_iff.2 hik) with h | h
        · have h' : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
        · have h' : ((k : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
          exact le_trans (by linarith) (neg_le_abs _)
      have h2 := norm_sub_le_norm_sub_add_norm_sub ((k : ℕ) : ℂ) w ((i : ℕ) : ℂ)
      rw [norm_sub_rev ((k : ℕ) : ℂ) w, hwn] at h2
      linarith
  refine mem_thickening_iff.2 ⟨slotEquiv (w, 0), ⟨?_, ?_, ?_, fun i => ?_⟩, ?_⟩
  · simp [slotEquiv_apply]
  · simpa [slotEquiv_apply] using hw0
  · simpa [slotEquiv_apply] using hw1
  · have h := pow_le_pow_left₀ (by norm_num) (hw2 i) 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp [slotEquiv_apply] at h ⊢
    nlinarith
  · have e : dist (slotEquiv (z, s)) (slotEquiv (w, 0)) ^ 2 = ‖z - w‖ ^ 2 + s ^ 2 := by
      rw [dist_eq_norm, Knot.norm_sq_eq_sum_three, Complex.sq_norm, Complex.normSq_apply]
      simp [slotEquiv_apply]
      ring
    have hle : dist (slotEquiv (z, s)) (slotEquiv (w, 0)) ≤ ‖z - w‖ + |s| := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [e, add_sq, sq_abs]
      have := mul_nonneg (norm_nonneg (z - w)) (abs_nonneg s)
      linarith
    linarith

/-- The distances to the centre that separate the rings from the rectangle. -/
theorem exists_oval_radii (hη : 0 < η) (hη20 : η ≤ 1 / 20) :
    ∃ l m : ℝ, 0 < l ∧ l < m ∧
      (∀ k v, l ≤ ‖v‖ → 1 / 4 - η ≤ ‖ovalChart η k v - k‖) ∧
      ∀ k v, 1 / 4 ≤ ‖ovalChart η k v - k‖ → m < ‖v‖ := by
  set α : ℝ := ((1 / 4 - η) / (1 / 2 - η)) ^ 2 with hα
  set β : ℝ := (1 / 4 / (1 / 2 + η)) ^ 2 with hβ
  have hα0 : 0 < α := pow_pos (div_pos (by linarith) (by linarith)) 2
  have hαβ : α < β := by
    refine pow_lt_pow_left₀ ?_ (div_nonneg (by linarith) (by linarith)) two_ne_zero
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hβ1 : β < 1 := by
    refine pow_lt_one₀ (by positivity) ?_ two_ne_zero
    rw [div_lt_one (by linarith)]
    linarith
  set a : ℝ := α / (1 - α) with ha
  set b : ℝ := β / (1 - β) with hb
  have ha0 : 0 < a := div_pos hα0 (by linarith)
  have hab : a < b := by
    rw [ha, hb, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hs : √a < √b := Real.sqrt_lt_sqrt ha0.le hab
  refine ⟨√a, (√a + √b) / 2, Real.sqrt_pos.2 ha0, by linarith, fun k v hv => ?_,
    fun k v hv => ?_⟩
  · have h1 : a ≤ Complex.normSq v := by
      rw [← Complex.sq_norm, ← Real.sq_sqrt ha0.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    have h2 := (le_normSq_iff_shrink (by linarith) v).1 h1
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [Complex.sq_norm]
    refine le_trans ?_ (normSq_ovalChart_sub hη.le v).1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    rw [hα, ← mul_pow, mul_div_cancel₀ _ (by linarith)]
  · have h1 : β ≤ Complex.normSq (radialShrink 1 v) := by
      have h := pow_le_pow_left₀ (by norm_num) hv 2
      rw [Complex.sq_norm] at h
      have h' := h.trans (normSq_ovalChart_sub hη.le v).2
      rw [hβ, div_pow, div_le_iff₀ (by positivity)]
      linarith
    have h2 := (le_normSq_iff_shrink hβ1 v).2 h1
    rw [← Complex.sq_norm] at h2
    have h3 : √b ≤ ‖v‖ := (Real.sqrt_le_left (norm_nonneg _)).2 h2
    linarith

/-- Discs far up in the coordinate of an oval lie near its upper end. -/
theorem exists_lt_ovalChart_im (hη : 0 < η) {m : ℝ} (hm : 0 < m) :
    ∃ P, m < P ∧ ∀ (k : ℕ) u, ‖u - (P : ℂ) * I‖ ≤ m →
      1 / 2 + η / 2 < (ovalChart η (k : ℂ) u).im := by
  set Y : ℝ := 1 / 2 + η / 2 with hY
  set B : ℝ := (1 / 2 + η) ^ 2 - Y ^ 2 with hB
  have hB0 : 0 < B := by rw [hB, hY]; nlinarith
  set M : ℝ := Y ^ 2 * (1 + m ^ 2) / B with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨m + M + 1, by linarith, fun k u hu => ?_⟩
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hu)
  have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hu)
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero]
    at hre him
  have ht : M + 1 ≤ u.im := by linarith
  have hkey : Y ^ 2 * (1 + Complex.normSq u) < ((1 / 2 + η) * u.im) ^ 2 := by
    have h1 : u.re ^ 2 ≤ m ^ 2 := sq_le_sq' hre.1 hre.2
    have h2 : u.im ≤ u.im ^ 2 := by nlinarith
    have h3 : Y ^ 2 * (1 + m ^ 2) = M * B := (div_mul_cancel₀ _ hB0.ne').symm
    have h4 : M * B < u.im ^ 2 * B := mul_lt_mul_of_pos_right (by linarith) hB0
    rw [Complex.normSq_apply]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg Y)]
  have hN : 0 < 1 + Complex.normSq u := by positivity [Complex.normSq_nonneg u]
  rw [ovalChart_im, radialShrink, one_mul, Complex.smul_im, smul_eq_mul, Complex.natCast_im,
    zero_add, ← mul_assoc, mul_comm (1 / 2 + η), mul_assoc, ← div_eq_inv_mul,
    lt_div_iff₀ (Real.sqrt_pos.2 hN)]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) (by linarith)) ?_
  rwa [mul_pow, Real.sq_sqrt hN.le]

/-- The points of an oval out of its smaller disc are in the surroundings. -/
theorem ovalChart_mem_slotFrame (hη : 0 ≤ η) (i : Fin g) {v : ℂ}
    (hv : 1 / 4 - η ≤ ‖ovalChart η ((i : ℕ) : ℂ) v - (i : ℕ)‖) :
    ovalChart η ((i : ℕ) : ℂ) v ∈ slotFrame g η := by
  obtain ⟨h1, h1'⟩ := abs_lt.1 (abs_shrink_re_lt v)
  obtain ⟨h2, h2'⟩ := abs_lt.1 (abs_shrink_im_lt v)
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [ovalChart_re, Complex.natCast_re]
    constructor <;> nlinarith
  · rw [ovalChart_im, Complex.natCast_im, abs_le]
    constructor <;> nlinarith
  · rcases eq_or_ne k i with rfl | hk
    · exact hv
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, ovalChart_re, Complex.natCast_re, Complex.natCast_re]
    rcases lt_or_gt_of_ne (Fin.val_ne_iff.2 hk) with h | h
    · have h' : ((k : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      exact le_trans (by nlinarith) (le_abs_self _)
    · have h' : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
      exact le_trans (by nlinarith) (neg_le_abs _)

/-- A point of a rectangle about the holes that is in no oval is in the surroundings. -/
theorem mem_slotFrame_of_notMem (hη : 0 ≤ η) (hη4 : η < 1 / 4) {z : ℂ}
    (hz : z.re ∈ Icc (-1 / 2 - η) ((g : ℝ) - 1 / 2 + η)) (hz' : |z.im| ≤ 1 / 2 + η)
    (h : ∀ i : Fin g, z ∉ range (ovalChart η ((i : ℕ) : ℂ))) : z ∈ slotFrame g η := by
  refine ⟨hz, hz', fun i => le_of_not_gt fun hlt => h i ?_⟩
  refine mem_range.2 (exists_ovalChart_eq hη (by linarith) ?_)
  have hn := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply] at hn
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    sub_zero] at hn ⊢
  rw [div_pow, div_pow]
  have hc : (0 : ℝ) < 1 / 2 - η := by linarith
  have hle : 1 / 2 - η ≤ 1 / 2 + η := by linarith
  have hY : z.im ^ 2 / (1 / 2 + η) ^ 2 ≤ z.im ^ 2 / (1 / 2 - η) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg z.im) (pow_pos hc 2) (pow_le_pow_left₀ hc.le hle 2)
  have hX : ((z.re - (i : ℕ)) ^ 2 + z.im ^ 2) / (1 / 2 - η) ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hc 2)]
    nlinarith
  rw [add_div] at hX
  linarith

/-- **The chart of the block.**  It squeezes the coordinates of the plane into a rectangle about
the holes, applies `β` and scales the height by `τ`. -/
theorem exists_blockChart (g : ℕ) {τ : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) (hτ : 0 < τ)
    (β : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {Z : Set ℂ} (hZ : IsClosed Z)
    (hZ0 : ((-1 / 2 : ℝ) : ℂ) ∉ Z) (hβ : ∀ z ∉ Z, β z = z) :
    ∃ b : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)),
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) b ∧
      (∀ x, b x 1 = τ * x 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x 0 ∈ Icc (-1 / 2 : ℝ) ((g : ℝ) - 1 / 2) → x 2 ∈ Icc
          (-1 / 2 : ℝ) (1 / 2) →
        b x = slotEquiv (β ⟨x 0, x 2⟩, τ * x 1)) ∧
      ∀ x ∈ markedBox g, ∃ z : ℂ, z.re ∈ Icc (-1 / 2 - η / 2) ((g : ℝ) - 1 / 2 + η / 2) ∧
        |z.im| ≤ 1 / 2 + η / 2 ∧ b x = slotEquiv (β z, τ * x 1) := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  obtain ⟨qx, hqx, hqx'⟩ := exists_squeeze (A := -1 / 2 - η / 4) (B := g - 1 / 2 + η / 4)
    (by linarith) zero_le_one (δ := η / 4) (by linarith)
  obtain ⟨qy, hqy, hqy'⟩ := exists_squeeze (A := -1 / 2 - η / 4) (B := 1 / 2 + η / 4)
    (by linarith) zero_le_one (δ := η / 4) (by linarith)
  have hx := contMDiff_iff_contDiff.1 qx.contMDiff
  have hy := contMDiff_iff_contDiff.1 qy.contMDiff
  have hb := contMDiff_iff_contDiff.1 β.contMDiff
  have hx' := contMDiff_iff_contDiff.1 qx.symm.contMDiff
  have hy' := contMDiff_iff_contDiff.1 qy.symm.contMDiff
  have hb' := contMDiff_iff_contDiff.1 β.symm.contMDiff
  let e := Complex.equivRealProdCLM
  let F : ℂ × ℝ → ℂ × ℝ := fun p => (β (e.symm (qx p.1.re, qy p.1.im)), τ * p.2)
  let G : ℂ × ℝ → ℂ × ℝ := fun p =>
    (e.symm (qx.symm (β.symm p.1).re, qy.symm (β.symm p.1).im), p.2 / τ)
  have hF : ContDiff ℝ ∞ F :=
    (hb.comp (e.symm.contDiff.comp ((hx.comp (Complex.reCLM.contDiff.comp contDiff_fst)).prodMk
      (hy.comp (Complex.imCLM.contDiff.comp contDiff_fst))))).prodMk
      (contDiff_const.mul contDiff_snd)
  have hG : ContDiff ℝ ∞ G :=
    (e.symm.contDiff.comp
      ((hx'.comp (Complex.reCLM.contDiff.comp (hb'.comp contDiff_fst))).prodMk
        (hy'.comp (Complex.imCLM.contDiff.comp (hb'.comp contDiff_fst))))).prodMk
      (contDiff_snd.div_const τ)
  have hre : ∀ a c : ℝ, (e.symm (a, c)).re = a ∧ (e.symm (a, c)).im = c := fun a c => by
    simp [e]
  have hGF : ∀ p, G (F p) = p := fun p => by
    simp [F, G, hre, hτ.ne']
    exact Prod.ext (e.symm_apply_apply p.1) rfl
  have hFG : ∀ p, F (G p) = p := fun p => by
    simp only [F, G, (hre _ _).1, (hre _ _).2, qx.apply_symm_apply, qy.apply_symm_apply]
    refine Prod.ext ?_ (mul_div_cancel₀ _ hτ.ne')
    show β (e.symm ((β.symm p.1).re, (β.symm p.1).im)) = p.1
    rw [show e.symm ((β.symm p.1).re, (β.symm p.1).im) = β.symm p.1 from
      e.symm_apply_apply _, β.apply_symm_apply]
  let b : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun x => slotEquiv (F (slotEquiv.symm x))
      invFun := fun x => slotEquiv (G (slotEquiv.symm x))
      left_inv := fun x => by simp [hGF]
      right_inv := fun x => by simp [hFG]
      contMDiff_toFun := (slotEquiv.contDiff.comp (hF.comp slotEquiv.symm.contDiff)).contMDiff
      contMDiff_invFun := (slotEquiv.contDiff.comp (hG.comp slotEquiv.symm.contDiff)).contMDiff }
  have hbx : ∀ x : EuclideanSpace ℝ (Fin 3), b x = slotEquiv
      (β (e.symm (qx (x 0), qy (x 2))), τ * x 1) := fun x => by
    show slotEquiv (F (slotEquiv.symm x)) = _
    simp [F, slotEquiv_symm_apply]
  have hb1 : ∀ x, b x 1 = τ * x 1 := fun x => by simp [hbx, slotEquiv_apply]
  refine ⟨b, ?_, hb1, fun x h0 h2 => ?_, fun x hx => ?_⟩
  · -- `b` is linear near a point out of `Z`
    set p : ℂ × ℝ := (((-1 / 2 : ℝ) : ℂ), 0) with hp
    have hev : (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᶠ[𝓝 (slotEquiv p)] fun x
        =>
        slotEquiv ((slotEquiv.symm x).1, τ * (slotEquiv.symm x).2) := by
      have hc : ContinuousAt (fun x : (EuclideanSpace ℝ (Fin 3)) => (slotEquiv.symm x).1)
          (slotEquiv p) :=
        (continuous_fst.comp slotEquiv.symm.continuous).continuousAt
      have h0 : (slotEquiv.symm (slotEquiv p)).1 = ((-1 / 2 : ℝ) : ℂ) := by
        rw [slotEquiv.symm_apply_apply]
      have hU : ∀ᶠ x in 𝓝 (slotEquiv p), (slotEquiv.symm x).1 ∈ Zᶜ ∧
          (slotEquiv.symm x).1.re ∈ Ioo (-1 / 2 - η / 4) ((g : ℝ) - 1 / 2 + η / 4) ∧
          (slotEquiv.symm x).1.im ∈ Ioo (-1 / 2 - η / 4) (1 / 2 + η / 4) := by
        refine Filter.Eventually.and (hc.preimage_mem_nhds (hZ.isOpen_compl.mem_nhds (h0 ▸ hZ0)))
          (Filter.Eventually.and
            ((Complex.continuous_re.continuousAt.comp hc).preimage_mem_nhds (Ioo_mem_nhds ?_ ?_))
            ((Complex.continuous_im.continuousAt.comp hc).preimage_mem_nhds
              (Ioo_mem_nhds ?_ ?_))) <;>
          simp only [Function.comp_apply, h0, Complex.ofReal_re, Complex.ofReal_im] <;> linarith
      filter_upwards [hU] with x hx
      obtain ⟨hxZ, hx0, hx2⟩ := hx
      rw [slotEquiv_symm_apply] at hxZ hx0 hx2 ⊢
      rw [hbx, hqx _ (Ioo_subset_Icc_self hx0), hqy _ (Ioo_subset_Icc_self hx2)]
      exact congrArg slotEquiv (Prod.ext (hβ _ hxZ) rfl)
    intro x
    refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := univ) isPreconnected_univ
      (fun y _ => b.contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => ((b.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (mem_univ (slotEquiv p)) ?_ (mem_univ x)
    let D : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
      (ContinuousLinearMap.id ℝ ℂ).prodMap (τ • ContinuousLinearMap.id ℝ ℝ)
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
      (slotEquiv : ℂ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3))).comp
          (D.comp (slotEquiv.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ))
    have hA : (fun x => slotEquiv ((slotEquiv.symm x).1, τ * (slotEquiv.symm x).2)) = A :=
      funext fun x => rfl
    rw [hA] at hev
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev.symm
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [A.fderiv]
    show 0 < LinearMap.det ((slotEquiv.toLinearEquiv : ℂ × ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) ∘ₗ
      (D : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ∘ₗ (slotEquiv.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ ×
          ℝ))
    rw [LinearMap.det_conj]
    show 0 < LinearMap.det ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap (τ • LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    simpa using hτ
  · rw [hbx, hqx _ ⟨by linarith [h0.1], by linarith [h0.2]⟩,
      hqy _ ⟨by linarith [h2.1], by linarith [h2.2]⟩]
    rfl
  · obtain ⟨⟨ha, ha'⟩, -, hc⟩ := hx
    obtain ⟨hc, hc'⟩ := abs_le.1 hc
    obtain ⟨h1, h1'⟩ := hqx' (x 0) ⟨by linarith, by linarith⟩
    obtain ⟨h2, h2'⟩ := hqy' (x 2) ⟨by linarith, by linarith⟩
    refine ⟨e.symm (qx (x 0), qy (x 2)), ?_, ?_, hbx x⟩
    · rw [(hre _ _).1]
      exact ⟨by linarith, by linarith⟩
    · rw [(hre _ _).2, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- The turned points at the angle `0` of the rings, from the radius `m` on. -/
theorem turnPoint_ring {h m : ℝ} {H κ : ℝ → ℝ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) g}
    (T : Tube L)
    (hT : ∀ i x, T i x = ringMap η h H κ ((i : ℕ) : ℂ) x) (hκ : κ 0 = 0)
    (hH : ∀ x, m ≤ x → H x = x) (i : Fin g) {u : ℂ} (hu : m ≤ ‖u‖) :
    turnPoint T i (0, u) = slotEquiv (ovalChart η ((i : ℕ) : ℂ) u, 0) := by
  simp [turnPoint, hT, ringMap, hκ, hH _ hu, Complex.norm_mul_exp_arg_mul_I]

/-- A meridian circle near the middle height, in the flattened coordinate: it is upright at `a`
or lies below `0`. -/
theorem flatten_radius {a t : ℝ} {κ : ℝ → ℝ} (ha : 0 < a)
    (hκ : ∀ y, |y| ≤ a / 2 → κ y = a - √(a ^ 2 - y ^ 2)) (ht : |a * Real.sin t| ≤ a / 2) :
    0 < Real.cos t ∧ a * Real.cos t + κ (a * Real.sin t) = a ∨
      Real.cos t < 0 ∧ a * Real.cos t + κ (a * Real.sin t) ≤ 0 := by
  have hs : |Real.sin t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ha] at ht
    exact le_of_mul_le_mul_left (ht.trans_eq (by ring)) ha
  have hκt : κ (a * Real.sin t) = a - a * |Real.cos t| := by
    rw [hκ _ ht, show a ^ 2 - (a * Real.sin t) ^ 2 = (a * Real.cos t) ^ 2 by
      rw [mul_pow, mul_pow, Real.sin_sq]; ring, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos ha]
  have hc : 1 / 2 < |Real.cos t| := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_abs (Real.sin t), sq_abs (Real.cos t),
      abs_nonneg (Real.sin t), abs_nonneg (Real.cos t)]
  rw [hκt]
  rcases le_or_gt 0 (Real.cos t) with h | h
  · rw [abs_of_nonneg h] at hc ⊢
    exact Or.inl ⟨by linarith, by ring⟩
  · rw [abs_of_neg h] at hc ⊢
    exact Or.inr ⟨h, by nlinarith⟩

/-- The heights up to `arctan (a / 2)` are those of points near the front of the circle. -/
theorem exists_sin_arctan {a y : ℝ} (ha : 0 < a) (hy : |y| ≤ Real.arctan (a / 2)) :
    ∃ t, 0 < Real.cos t ∧ |a * Real.sin t| ≤ a / 2 ∧ Real.arctan (a * Real.sin t) = y := by
  obtain ⟨hy0, hy1⟩ := abs_le.1 hy
  have hp := Real.arctan_lt_pi_div_two (a / 2)
  have htan : Real.arctan (Real.tan y) = y := Real.arctan_tan (by linarith) (by linarith)
  have h2 : |Real.tan y| ≤ a / 2 := abs_le.2
    ⟨Real.arctan_strictMono.le_iff_le.1 (by rw [Real.arctan_neg, htan]; exact hy0),
      Real.arctan_strictMono.le_iff_le.1 (by rwa [htan])⟩
  have h1 : |Real.tan y / a| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    linarith
  obtain ⟨h1', h1''⟩ := abs_le.1 h1
  have hsin : a * Real.sin (Real.arcsin (Real.tan y / a)) = Real.tan y := by
    rw [Real.sin_arcsin (by linarith) (by linarith), mul_div_cancel₀ _ ha.ne']
  refine ⟨Real.arcsin (Real.tan y / a), ?_, by rwa [hsin], by rwa [hsin]⟩
  rw [Real.cos_arcsin]
  exact Real.sqrt_pos.2 (by nlinarith)

/-- The meridian of a ring in the coordinates of its oval. -/
theorem slamLink_ring_natAdd {h : ℝ} {H κ : ℝ → ℝ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) g}
    (T : Tube L)
    (hT : ∀ i x, T i x = ringMap η h H κ ((i : ℕ) : ℂ) x) {q : ℂ} (hq : q ≠ 0) (i : Fin g)
    (t : ℝ) :
    slamLink T hq (Fin.natAdd g i) t =
      slotEquiv (ovalChart η ((i : ℕ) : ℂ)
        ((H (‖q‖ * Real.cos t + κ (‖q‖ * Real.sin t)) : ℂ) * Complex.exp (q.arg * I)),
        h * Real.arctan (‖q‖ * Real.sin t)) := by
  rw [slamLink_natAdd, turnPoint, hT, ringMap]
  simp only [neg_neg, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]

/-- **The block of slam dunks about the holes of a rectangle.** -/
theorem exists_slamBlock (g : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (g + g)) (T : Tube L.toSphere)
      (σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (b : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)))
          (K : Set (EuclideanSpace ℝ (Fin 3))),
      IsCompact K ∧ K ⊆ thickening d (holedRect g) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1
        (Manifold.sphereOrientation 3) σ ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) b ∧
      (∀ c, range (T c) ⊆ stereoInv '' K) ∧ (∀ y ∉ stereoInv '' K, σ y = y) ∧
      b '' markedBox g ⊆ K ∧
      (∀ c t, L c t ∈ b '' markedBox g →
        ∃ i : Fin g, ∃ s : ℝ, L c t = b !₂[((i : ℕ) : ℝ), s, 0]) ∧
      (∀ i : Fin g, ∀ s ∈ Icc (-1 : ℝ) 1, ∃ t,
        L (Fin.natAdd g i) t = b !₂[((i : ℕ) : ℝ), s, 0] ∧
          0 < deriv (fun t => b.symm (L (Fin.natAdd g i) t)) t 1) ∧
      ∀ x ∈ holedRect g, (∀ c, stereoInv (b x) ∉ range (T c)) ∧
        σ (stereoInv (b x)) = stereoInv x := by
  obtain ⟨η, hη, hη20, hηd⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 20 ∧ 20 * η ≤ d :=
    ⟨min (1 / 20) (d / 20), lt_min (by norm_num) (by linarith), min_le_left _ _,
      by linarith [min_le_right (1 / 20 : ℝ) (d / 20)]⟩
  set h : ℝ := d / 8 with hh_def
  have hh : 0 < h := by positivity
  -- the radii, the move of the plane and the rings
  obtain ⟨l, m, hl, hlm, hin, hout⟩ := exists_oval_radii hη hη20
  obtain ⟨H, hH, hHl, hH', hHm, hH0⟩ := exists_ringProfile hl hlm
  have hHpos : ∀ x, 0 < H x := fun x => hl.trans (hHl x)
  have hm : 0 < m := hl.trans hlm
  obtain ⟨P, hP, hPY⟩ := exists_lt_ovalChart_im hη hm
  obtain ⟨ψ, R, hR, hdet, hψ⟩ := exists_push ((P : ℂ) * I) hm
  have hPn : ‖(P : ℂ) * I‖ = P := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (hm.trans hP).le]
  have hψ0 : ψ 0 = (P : ℂ) * I := by rw [hψ 0 (by simpa using hm.le), zero_add]
  have h0 : ψ 0 ≠ 0 := by
    rw [hψ0, ← norm_pos_iff, hPn]
    linarith
  set q : ℂ := ψ.symm 0 with hqdef
  have hψq : ψ q = 0 := ψ.apply_symm_apply 0
  have hqm : m < ‖q‖ := lt_of_not_ge fun hle => by
    have e := hψ q hle
    rw [hψq, eq_comm, add_eq_zero_iff_eq_neg] at e
    rw [e, norm_neg, hPn] at hle
    linarith
  have hq : q ≠ 0 := norm_pos_iff.1 (hm.trans hqm)
  set a : ℝ := ‖q‖ with ha_def
  have ha : 0 < a := hm.trans hqm
  obtain ⟨κ, hκ, hκ0, hκeq⟩ := exists_flatten ha
  obtain ⟨L₀, T₀, hT₀, hTo⟩ :=
    exists_ringTube g hη.le (by linarith) hh hH hHpos hH' hκ
  -- the chart
  obtain ⟨β, hβin, hβout⟩ := exists_plug (Finset.range g) (fun i : ℕ => ovalChart η (i : ℂ))
    (fun i => isOpenEmbedding_ovalChart hη.le (by linarith) i) (fun _ => contDiff_ovalChart)
    (fun _ v => bijective_fderiv_ovalChart (abs_lt.2 ⟨by linarith, by linarith⟩) v)
    (fun i j v w e => (ovalChart_injective hη.le (by linarith) e).1) ψ.symm
    (isCompact_closedBall (0 : ℂ) R) fun v hv => by
      rw [mem_closedBall, dist_zero_right, not_le] at hv
      exact ψ.injective ((ψ.apply_symm_apply v).trans (hR v hv).symm)
  set Z : Set ℂ := ⋃ i ∈ Finset.range g, ovalChart η (i : ℂ) '' closedBall 0 R with hZ
  have hZc : IsClosed Z := isClosed_biUnion_finset fun i _ =>
    ((isCompact_closedBall _ _).image contDiff_ovalChart.continuous).isClosed
  have hβZ : ∀ z ∉ Z, β z = z := fun z hz =>
    hβout z fun i hi hmem => hz (mem_biUnion hi hmem)
  have hZ0 : ((-1 / 2 : ℝ) : ℂ) ∉ Z := fun hmem => by
    obtain ⟨i, -, v, -, e⟩ := mem_iUnion₂.1 hmem
    have := congrArg Complex.re e
    rw [ovalChart_re, Complex.natCast_re, Complex.ofReal_re] at this
    obtain ⟨h1, -⟩ := abs_lt.1 (abs_shrink_re_lt v)
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  set τ : ℝ := h * Real.arctan (a / 2) with hτ_def
  have hA0 : 0 < Real.arctan (a / 2) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (by linarith)
  have hτ : 0 < τ := mul_pos hh hA0
  have hτh : τ ≤ 2 * h := by
    rw [hτ_def, mul_comm 2 h]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.arctan_lt_pi_div_two (a / 2), Real.pi_lt_four]) hh.le
  obtain ⟨b, hbo, hb1, hbrect, hbbox⟩ :=
    exists_blockChart g hη (by linarith) hτ β hZc hZ0 hβZ
  have hbslot : ∀ (i : Fin g) (s : ℝ),
      b !₂[((i : ℕ) : ℝ), s, 0] = slotEquiv (ovalChart η ((i : ℕ) : ℂ) q, τ * s) := fun i s => by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [hbrect _ (show ((i : ℕ) : ℝ) ∈ Icc (-1 / 2 : ℝ) ((g : ℝ) - 1 / 2) from
      ⟨by linarith, by linarith⟩) (show (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) by norm_num)]
    show slotEquiv (β ⟨((i : ℕ) : ℝ), 0⟩, τ * s) = _
    rw [show (⟨((i : ℕ) : ℝ), 0⟩ : ℂ) = ovalChart η ((i : ℕ) : ℂ) 0 by
      rw [ovalChart_zero]; rfl, hβin _ (Finset.mem_range.2 i.isLt), hqdef]
  -- a point of the rectangle about the holes is in no oval or is pushed off the small discs
  have hcase : ∀ z : ℂ, |z.im| ≤ 1 / 2 + η / 2 →
      (∀ i : Fin g, z ∉ range (ovalChart η ((i : ℕ) : ℂ))) ∧ β z = z ∨
      ∃ (i : Fin g) (v : ℂ), z = ovalChart η ((i : ℕ) : ℂ) v ∧
        β z = ovalChart η ((i : ℕ) : ℂ) (ψ.symm v) ∧ m < ‖ψ.symm v‖ := by
    intro z hz
    by_cases hr : ∃ i : Fin g, z ∈ range (ovalChart η ((i : ℕ) : ℂ))
    · obtain ⟨i, v, rfl⟩ := hr
      refine Or.inr ⟨i, v, rfl, hβin _ (Finset.mem_range.2 i.isLt) v,
        lt_of_not_ge fun hle => ?_⟩
      have e := hψ _ hle
      rw [ψ.apply_symm_apply] at e
      have := hPY i v (by rw [e, add_sub_cancel_right]; exact hle)
      linarith [(abs_le.1 hz).2]
    · push Not at hr
      refine Or.inl ⟨hr, hβout z fun i hi hmem => ?_⟩
      obtain ⟨v, -, e⟩ := hmem
      exact hr ⟨i, Finset.mem_range.1 hi⟩ ⟨v, e⟩
  -- the surroundings
  set K : Set (EuclideanSpace ℝ (Fin 3)) := slotEquiv '' (slotFrame g η ×ˢ Icc (-(2 * h)) (2 * h))
      with hK
  have hring : ∀ i x, T₀ i x ∈ K := fun i x => by
    rw [hT₀, ringMap]
    refine ⟨_, ⟨ovalChart_mem_slotFrame hη.le i (hin _ _ ?_), ?_⟩, rfl⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
        Real.norm_of_nonneg (hHpos _).le]
      exact (hHl _).le
    · constructor <;> nlinarith [Real.arctan_lt_pi_div_two x.2.im,
        Real.neg_pi_div_two_lt_arctan x.2.im, Real.pi_lt_four]
  -- the surgery
  obtain ⟨T', hT'⟩ : ∃ T' : Tube (slamLink T₀.toSphere hq), Manifold3.IsSurgeryMap
      (Manifold.sphereOrientation 3) T' 0 1 (Manifold.sphereOrientation 3)
        (slamMap T₀.toSphere ψ) ∧ (∀ c x, ∃ i p, T' c x = T₀.toSphere i p) ∧
      ∀ c x i p, p.2 ≠ 0 → T' c x = turnPoint T₀.toSphere i p →
        ‖p.2‖ < m ∨ ‖ψ p.2‖ < m :=
    exists_tube_isSurgeryMap_slamMap T₀.toSphere hTo ψ hR hdet h0 hq hψq hm
  have eL : slamLink T₀.toSphere hq = (slamLink T₀ hq).toSphere := by
    refine Knot.Link.ext (Fin.addCases (fun i t => ?_) fun i t => ?_)
    · simp [slamLink_castAdd]
    · simp only [slamLink_natAdd, Knot.Link.toSphere_apply]
      rfl
  revert T'
  rw [eL]
  rintro T' ⟨hsurg, hrange, hnear⟩
  have hTK : ∀ i p, T₀.toSphere i p ∈ stereoInv '' K := fun i p => mem_image_of_mem _ (hring i p)
  have hturn := fun i u (hu : m ≤ ‖u‖) => turnPoint_ring T₀ hT₀ hκ0 hHm i hu
  refine ⟨slamLink T₀ hq, T', slamMap T₀.toSphere ψ, b, K,
    (isCompact_slotFrame.prod isCompact_Icc).image slotEquiv.continuous, ?_, hsurg, hbo,
    fun c => ?_, fun y hy => slamMap_eq_self _ _ fun i p _ e => absurd (e ▸ hTK i _) hy,
    ?_, ?_, fun i s hs => ?_, fun x hx => ?_⟩
  · rintro - ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    refine slotEquiv_mem_thickening hη.le hη20 hz ?_
    have := abs_le.2 hs
    linarith
  · rintro - ⟨x, rfl⟩
    obtain ⟨i, p, e⟩ := hrange c x
    exact e ▸ hTK i p
  · rintro - ⟨x, hx, rfl⟩
    obtain ⟨z, hz0, hz2, hbz⟩ := hbbox x hx
    rw [hbz]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rcases hcase z hz2 with ⟨hr, e⟩ | ⟨i, v, -, e, hv⟩ <;> rw [e]
      · exact mem_slotFrame_of_notMem hη.le (by linarith)
          ⟨by linarith [hz0.1], by linarith [hz0.2]⟩ (hz2.trans (by linarith)) hr
      · exact ovalChart_mem_slotFrame hη.le i (hin _ _ (hlm.trans hv).le)
    · obtain ⟨h1, h1'⟩ := abs_le.1 hx.2.1
      constructor <;> nlinarith
  · intro c t
    rintro ⟨x, hx, e⟩
    obtain ⟨z, -, hz2, hbz⟩ := hbbox x hx
    rw [hbz] at e
    -- the point of the link in the coordinates of its oval
    have hpt : ∀ (i : Fin g) (u : ℂ) (y : ℝ),
        slotEquiv (β z, τ * x 1) = slotEquiv (ovalChart η ((i : ℕ) : ℂ) u, y) →
        ∃ v, z = ovalChart η ((i : ℕ) : ℂ) v ∧ ψ.symm v = u ∧ m < ‖u‖ ∧ τ * x 1 = y := by
      intro i u y e'
      obtain ⟨ez, ey⟩ := Prod.ext_iff.1 (slotEquiv.injective e')
      rcases hcase z hz2 with ⟨hr, eβ⟩ | ⟨j, v, hzv, eβ, hv⟩ <;> rw [eβ] at ez
      · exact absurd ⟨u, ez.symm⟩ (hr i)
      · obtain ⟨hji, hvu⟩ := ovalChart_injective hη.le (by linarith) ez
        obtain rfl : j = i := Fin.ext hji
        exact ⟨v, hzv, hvu, hvu ▸ hv, ey⟩
    revert e
    refine Fin.addCases (fun i e => ?_) (fun i e => ?_) c
    · rw [slamLink_castAdd, ← T₀.core, hT₀, ringMap] at e
      obtain ⟨v, -, -, hu, -⟩ := hpt i _ _ e
      simp [hκ0, abs_of_pos (hHpos 0)] at hu
      linarith
    · rw [slamLink_ring_natAdd T₀ hT₀] at e ⊢
      obtain ⟨v, hzv, hvu, hu, hy⟩ := hpt i _ _ e
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
        Real.norm_of_nonneg (hHpos _).le] at hu
      obtain ⟨h1, h1'⟩ := abs_le.1 hx.2.1
      have hy' : Real.arctan (a * Real.sin t) = Real.arctan (a / 2) * x 1 :=
        mul_left_cancel₀ hh.ne' (by rw [← hy, hτ_def]; ring)
      have hsin : |a * Real.sin t| ≤ a / 2 := by
        refine abs_le.2 ⟨Real.arctan_strictMono.le_iff_le.1 ?_,
          Real.arctan_strictMono.le_iff_le.1 ?_⟩
        · rw [Real.arctan_neg, hy']
          nlinarith
        · rw [hy']
          nlinarith
      rcases flatten_radius ha hκeq hsin with ⟨-, hr⟩ | ⟨-, hr⟩
      · refine ⟨i, x 1, ?_⟩
        rw [hbslot, hr, hHm a hqm.le, hy, ha_def, Complex.norm_mul_exp_arg_mul_I]
      · have := (strictMono_of_deriv_pos hH').monotone hr
        linarith
  · -- the upright piece of a meridian
    have hya : |Real.arctan (a / 2) * s| ≤ Real.arctan (a / 2) := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_of_le_one_right hA0.le (abs_le.2 hs)
    obtain ⟨t, hcos, hsin, harc⟩ := exists_sin_arctan ha hya
    refine ⟨t, ?_, ?_⟩
    · rcases flatten_radius ha hκeq hsin with ⟨-, hr⟩ | ⟨hr, -⟩
      · rw [slamLink_ring_natAdd T₀ hT₀, hbslot, hr, hHm a hqm.le, harc, ha_def,
          Complex.norm_mul_exp_arg_mul_I, hτ_def, mul_assoc]
      · exact absurd hr hcos.le.not_gt
    · set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => b.symm (slamLink T₀ hq (Fin.natAdd g i) u)
      have hf : Differentiable ℝ f :=
        ((contMDiff_iff_contDiff.1 b.symm.contMDiff).comp
          ((slamLink T₀ hq).contDiff _)).differentiable (by simp)
      have h1 : HasDerivAt (fun u => f u 1) (deriv f t 1) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          (hf t).hasDerivAt
      have h2 : HasDerivAt (fun u => f u 1)
          (h * ((1 / (1 + (a * Real.sin t) ^ 2)) * (a * Real.cos t)) / τ) t := by
        have hfe : (fun u => f u 1) = fun u => h * Real.arctan (a * Real.sin u) / τ := by
          funext u
          have := hb1 (f u)
          rw [show b (f u) = slamLink T₀ hq (Fin.natAdd g i) u from b.apply_symm_apply _,
            slamLink_ring_natAdd T₀ hT₀] at this
          rw [eq_div_iff hτ.ne', mul_comm]
          simpa [slotEquiv_apply] using this.symm
        rw [hfe]
        exact ((((Real.hasDerivAt_sin t).const_mul a).arctan).const_mul h).div_const τ
      rw [h1.unique h2]
      positivity
  · obtain ⟨hx1, hx0, hx2, hxh⟩ := hx
    have hxe : slotEquiv ((⟨x 0, x 2⟩ : ℂ), 0) = x := by
      rw [← hx1]
      exact slotEquiv.apply_symm_apply x
    rw [hbrect x hx0 hx2, hx1, mul_zero]
    rcases hcase (⟨x 0, x 2⟩ : ℂ) (abs_le.2 ⟨by linarith [hx2.1], by linarith [hx2.2]⟩) with
      ⟨hr, e⟩ | ⟨i, v, hzv, e, hv⟩
    · rw [e]
      have hno : ∀ i p, T₀.toSphere i p ≠ stereoInv (slotEquiv ((⟨x 0, x 2⟩ : ℂ), 0)) :=
        fun i p e' => by
          have e'' : T₀ i p = _ := Knot.stereoInv_injective e'
          rw [hT₀, ringMap] at e''
          exact hr i ⟨_, (Prod.ext_iff.1 (slotEquiv.injective e'')).1⟩
      refine ⟨fun c hc => ?_, ?_⟩
      · obtain ⟨p, hp⟩ := hc
        obtain ⟨j, p', hp'⟩ := hrange c p
        exact hno j p' (hp'.symm.trans hp)
      · rw [slamMap_eq_self _ _ fun j p _ e' => absurd e' (hno j _), hxe]
    · have hvm : m < ‖v‖ := hout ((i : ℕ) : ℂ) v (by
        rw [← hzv]
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
          sub_zero]
        nlinarith [hxh i])
      have hv0 : ψ.symm v ≠ 0 := norm_pos_iff.1 (hm.trans hv)
      rw [e, ← hturn i _ hv.le]
      refine ⟨fun c hc => ?_, ?_⟩
      · obtain ⟨p, hp⟩ := hc
        rcases hnear c p i (0, ψ.symm v) hv0 hp with h' | h'
        · exact lt_asymm h' hv
        · simp only [ψ.apply_symm_apply] at h'
          exact lt_asymm h' hvm
      · show slamMap T₀.toSphere ψ (turnPoint T₀.toSphere i (0, ψ.symm v)) = _
        rw [slamMap_turnPoint _ _ _ hv0]
        show stereoInv (turnPoint T₀ i (0, ψ (ψ.symm v))) = _
        rw [ψ.apply_symm_apply, hturn i _ hvm.le, ← hzv, hxe]

end FieldTheoryResults.Orbifold

end
