/-
The fibres over the planar part of the model of a cap.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Levelled
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterPlane

/-!
# The fibres over the planar part of the model of a cap

When the senses of the kinks add up to `0` the directions of their fibres on the halved circles
extend over the disc less the halved subdiscs, with the direction `-i` on the rim.  The radial
profiles are joined by convex combinations in collars of the holes.

## Main results

* `DiscEmbedding.CapModel.exists_outerFrame`: the directions.
* `DiscEmbedding.CapModel.exists_outerFibre`: the fibres.
-/

open Set Metric Complex Finset

noncomputable section

namespace DiscEmbedding.CapModel

open StageHandle

variable {N : ℕ}

/-- The centres of the parallel subdiscs are inside by their radii and apart by two diameters. -/
theorem parallelCentre_bounds (j : Fin N) :
    ‖parallelCentre N j‖ ≤ 1 - (N : ℝ)⁻¹ ∧ ∀ k ≠ j,
      2 * (N : ℝ)⁻¹ ≤ |(parallelCentre N j - parallelCentre N k).re| := by
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Fin.pos j)
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.2
  refine ⟨?_, fun k hk => ?_⟩
  · rw [parallelCentre, norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · field_simp
      nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg _]
    · field_simp
      nlinarith
  · rw [sub_re, parallelCentre, parallelCentre, ofReal_re, ofReal_re,
      show (2 * (j : ℝ) + 1) / N - 1 - ((2 * (k : ℝ) + 1) / N - 1) =
        2 * ((j : ℝ) - k) * (N : ℝ)⁻¹ by ring, abs_mul, abs_mul, abs_two,
      abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < N))]
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right two_pos.le ?_) (by positivity)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith

/-- The weight of the collar of a hole. -/
def holeWeight (N : ℕ) (j : Fin N) (a : ℂ) : ℝ :=
  max 0 (2 - 4 * N * ‖a - parallelCentre N j‖)

theorem continuous_holeWeight (j : Fin N) : Continuous (holeWeight N j) := by
  unfold holeWeight
  fun_prop

/-- The collars of the holes are apart and off the rim. -/
theorem holeWeight_spec (j : Fin N) {a : ℂ} (h : holeWeight N j a ≠ 0) :
    ‖a - parallelCentre N j‖ < (2 * N : ℝ)⁻¹ ∧ ‖a‖ < 1 - (2 * N : ℝ)⁻¹ ∧
      ∀ k ≠ j, holeWeight N k a = 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos j)
  have hlt : ‖a - parallelCentre N j‖ < (2 * N : ℝ)⁻¹ := by
    by_contra hle
    refine h (max_eq_left ?_)
    have := mul_le_mul_of_nonneg_left (not_lt.1 hle) (by positivity : (0 : ℝ) ≤ 4 * N)
    rw [show 4 * (N : ℝ) * (2 * N : ℝ)⁻¹ = 2 by field_simp; ring] at this
    linarith
  have h2 : (N : ℝ)⁻¹ = 2 * (2 * N : ℝ)⁻¹ := by field_simp
  obtain ⟨hc, hsep⟩ := parallelCentre_bounds j
  refine ⟨hlt, ?_, fun k hk => max_eq_left ?_⟩
  · linarith [norm_le_norm_add_norm_sub' a (parallelCentre N j)]
  · have h3 : (2 * N : ℝ)⁻¹ ≤ ‖a - parallelCentre N k‖ := by
      have := (hsep k hk).trans (abs_re_le_norm _)
      linarith [norm_sub_le_norm_sub_add_norm_sub (parallelCentre N j) a (parallelCentre N k),
        norm_sub_rev (parallelCentre N j) a, inv_pos.2 hN]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * N)
    rw [show 4 * (N : ℝ) * (2 * N : ℝ)⁻¹ = 2 by field_simp; ring] at this
    linarith

theorem sum_holeWeight_le {a : ℂ} (ha : a ∈ outerDisc N) :
    ∑ j, holeWeight N j a ≤ 1 ∧ ∀ j, 0 ≤ holeWeight N j a := by
  refine ⟨?_, fun j => le_max_left _ _⟩
  by_cases h : ∃ j, holeWeight N j a ≠ 0
  · obtain ⟨j, hj⟩ := h
    rw [sum_eq_single j (fun k _ hk => (holeWeight_spec j hj).2.2 k hk) (by simp)]
    refine max_le zero_le_one ?_
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos j)
    have := mul_le_mul_of_nonneg_left ((mem_outerDisc_iff.1 ha).2 j)
      (by positivity : (0 : ℝ) ≤ 4 * N)
    rw [mul_inv_cancel₀ (by positivity)] at this
    linarith
  · push Not at h
    simp [h]

/-- The halved circle of a subdisc is the inner edge of its collar. -/
theorem holeWeight_edge (j : Fin N) {c : ℂ} (hc : ‖c‖ = 1) :
    parallelDisc N j ((1 / 2 : ℝ) • c) - parallelCentre N j = (4 * N : ℝ)⁻¹ • c ∧
      holeWeight N j (parallelDisc N j ((1 / 2 : ℝ) • c)) = 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos j)
  have e : parallelDisc N j ((1 / 2 : ℝ) • c) - parallelCentre N j = (4 * N : ℝ)⁻¹ • c := by
    rw [parallelDisc_eq, add_sub_cancel_left, smul_smul]
    congr 1
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [holeWeight, e, norm_smul, hc, mul_one, Real.norm_of_nonneg (by positivity),
    mul_inv_cancel₀ (by positivity)]
  norm_num

theorem holeWeight_rim (j : Fin N) {a : ℂ} (ha : ‖a‖ = 1) : holeWeight N j a = 0 := by
  by_contra h
  have := (holeWeight_spec j h).2.1
  linarith [inv_pos.2 (by positivity [Fin.pos j] : (0 : ℝ) < 2 * N)]

/-! ### The directions -/

theorem exp_sum_int_log {ι : Type*} (s : Finset ι) (n : ι → ℤ) {z : ι → ℂ}
    (h : ∀ k ∈ s, z k ≠ 0) : exp (∑ k ∈ s, (n k : ℂ) * log (z k)) = ∏ k ∈ s, z k ^ n k := by
  rw [Complex.exp_sum]
  exact prod_congr rfl fun k hk => by rw [exp_int_mul, exp_log (h k hk)]

theorem prod_zpow_eq_zpow_sum₀ {ι : Type*} (s : Finset ι) (n : ι → ℤ) {x : ℂ} (hx : x ≠ 0) :
    ∏ k ∈ s, x ^ n k = x ^ ∑ k ∈ s, n k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => rw [prod_insert hk, sum_insert hk, ih, zpow_add₀ hx]

/-- A cut off of a function which is continuous on the collar is continuous. -/
theorem continuousOn_weighted {E : Set ℂ} (hE : IsClosed E) {w : ℂ → ℝ} (hw : Continuous w)
    {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hB0 : ∀ a ∈ B, w a = 0) {f : ℂ → ℂ} (hf : ContinuousOn f (E ∩ A)) :
    ContinuousOn (fun a => (w a : ℂ) * f a) E := by
  have hsplit : E = E ∩ A ∪ E ∩ B := by rw [← inter_union_distrib_left, hAB, inter_univ]
  rw [hsplit]
  refine ((continuous_ofReal.comp hw).continuousOn.mul hf).union_of_isClosed ?_ (hE.inter hA)
    (hE.inter hB)
  exact (continuousOn_const (c := (0 : ℂ))).congr fun a ha => by simp [hB0 a ha.2]

theorem isClosed_outerDisc : IsClosed (outerDisc N) := isCompact_outerDisc.isClosed

/-- The correction of the product of the turns on the collar of a hole is continuous. -/
theorem continuousOn_holeCorrection (n : Fin N → ℤ) (j : Fin N) {Λ : ℂ → ℂ}
    (hΛ : ContinuousOn Λ (sphere 0 1)) :
    ContinuousOn (fun a => Λ (‖a - parallelCentre N j‖⁻¹ • (a - parallelCentre N j)) -
        ((n j : ℂ) * log (((4 * N : ℝ)⁻¹ : ℂ) ^ 2) +
          ∑ k ∈ univ.erase j, (n k : ℂ) * log ((a - parallelCentre N k) ^ 2)))
      (outerDisc N ∩ {a | ‖a - parallelCentre N j‖ ≤ (2 * N : ℝ)⁻¹}) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos j)
  set E := outerDisc N ∩ {a | ‖a - parallelCentre N j‖ ≤ (2 * N : ℝ)⁻¹}
  have hd : ContinuousOn (fun a => a - parallelCentre N j) E :=
    (continuous_id.sub continuous_const).continuousOn
  refine ContinuousOn.sub (hΛ.comp ((hd.norm.inv₀ fun a ha => ?_).smul hd) fun a ha => ?_)
    (continuousOn_const.add (continuousOn_finsetSum _ fun k hk => continuousOn_const.mul
      (ContinuousOn.clog ((continuous_id.sub continuous_const).pow 2).continuousOn fun a ha => ?_)))
  · exact ((inv_pos.2 (by positivity)).trans_le ((mem_outerDisc_iff.1 ha.1).2 j)).ne'
  · have h0 : (0 : ℝ) < ‖a - parallelCentre N j‖ :=
      (inv_pos.2 (by positivity)).trans_le ((mem_outerDisc_iff.1 ha.1).2 j)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  · have hsep := (parallelCentre_bounds j).2 k (ne_of_mem_erase hk)
    have h1 : |(a - parallelCentre N j).re| ≤ (2 * N : ℝ)⁻¹ := (abs_re_le_norm _).trans ha.2
    have h2 : (N : ℝ)⁻¹ = 2 * (2 * N : ℝ)⁻¹ := by field_simp
    have hre : (a - parallelCentre N k).re ≠ 0 := fun h => by
      simp only [sub_re] at h hsep h1
      rw [show (parallelCentre N j).re - (parallelCentre N k).re =
        -(a.re - (parallelCentre N j).re) by linarith, abs_neg] at hsep
      linarith [inv_pos.2 (by positivity : (0 : ℝ) < 2 * N)]
    rw [mem_slitPlane_iff, sq, mul_re, mul_im]
    by_cases him : (a - parallelCentre N k).im = 0
    · left
      rw [him, mul_zero, sub_zero]
      exact mul_self_pos.2 hre
    · right
      rw [show ∀ x y : ℝ, x * y + y * x = 2 * x * y by intros; ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hre) him

/-- **The directions.** -/
theorem exists_outerFrame (n : Fin N → ℤ) (hn : ∀ j, n j = 1 ∨ n j = -1) (hsum : ∑ j, n j = 0) :
    ∃ U : ℂ → ℂ, ContinuousOn U (outerDisc N) ∧ (∀ a ∈ outerDisc N, ‖U a‖ = 1) ∧
      (∀ a, ‖a‖ = 1 → U a = -I) ∧ ∀ j c, ‖c‖ = 1 →
        U (parallelDisc N j ((1 / 2 : ℝ) • c)) =
          ‖kinkFrame (n j) c‖⁻¹ • kinkFrame (n j) c := by
  classical
  choose Λ hΛ hΛe using fun j => exists_kinkFrame_eq_exp (hn j)
  set T : ℂ → ℂ := fun a => ∏ k, ((a - parallelCentre N k) ^ 2) ^ n k
  set F : Fin N → ℂ → ℂ := fun j a =>
    Λ j (‖a - parallelCentre N j‖⁻¹ • (a - parallelCentre N j)) -
      ((n j : ℂ) * log (((4 * N : ℝ)⁻¹ : ℂ) ^ 2) +
        ∑ k ∈ univ.erase j, (n k : ℂ) * log ((a - parallelCentre N k) ^ 2))
  set F₀ : ℂ → ℂ := fun a =>
    log (-I) - ∑ k, (n k : ℂ) * (2 * log (1 - parallelCentre N k / a))
  set w₀ : ℂ → ℝ := fun a => max 0 (1 - 2 * N * (1 - ‖a‖))
  set G : ℂ → ℂ := fun a =>
    T a * exp (∑ j, (holeWeight N j a : ℂ) * F j a + (w₀ a : ℂ) * F₀ a)
  have hne : ∀ a ∈ outerDisc N, ∀ k, a - parallelCentre N k ≠ 0 := fun a ha k h => by
    have := (mem_outerDisc_iff.1 ha).2 k
    rw [h, norm_zero] at this
    linarith [inv_pos.2 (by positivity [Fin.pos k] : (0 : ℝ) < 4 * N)]
  have hT : ∀ a ∈ outerDisc N, T a ≠ 0 := fun a ha =>
    prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (pow_ne_zero _ (hne a ha k))
  have hG0 : ∀ a ∈ outerDisc N, G a ≠ 0 := fun a ha => mul_ne_zero (hT a ha) (exp_ne_zero _)
  have hw₀c : Continuous w₀ := by fun_prop
  have hF₀c : ContinuousOn (fun a => (w₀ a : ℂ) * F₀ a) (outerDisc N) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp only [F₀, Finset.univ_eq_empty, sum_empty]
      exact ((continuous_ofReal.comp hw₀c).mul continuous_const).continuousOn
    have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN0
    have h2 : (N : ℝ)⁻¹ = 2 * (2 * N : ℝ)⁻¹ := by field_simp
    have h0 : (2 * N : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos (by linarith)
    refine continuousOn_weighted isClosed_outerDisc hw₀c
      (A := {a | 1 - (2 * N : ℝ)⁻¹ ≤ ‖a‖}) (B := {a | ‖a‖ ≤ 1 - (2 * N : ℝ)⁻¹})
      (isClosed_le continuous_const continuous_norm) (isClosed_le continuous_norm continuous_const)
      (Set.eq_univ_of_forall fun a : ℂ => le_total (α := ℝ) _ _) (fun a ha => max_eq_left ?_)
      (continuousOn_const.sub (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
        (continuousOn_const.mul (ContinuousOn.clog (continuousOn_const.sub
          (continuousOn_const.div continuousOn_id fun a ha h => ?_)) fun a ha => ?_))))
    · have ha' : ‖a‖ ≤ 1 - (2 * N : ℝ)⁻¹ := ha
      have := mul_le_mul_of_nonneg_left (show (2 * N : ℝ)⁻¹ ≤ 1 - ‖a‖ by linarith)
        (by positivity : (0 : ℝ) ≤ 2 * N)
      rw [mul_inv_cancel₀ (by positivity)] at this
      linarith
    · have ha' : 1 - (2 * N : ℝ)⁻¹ ≤ ‖a‖ := ha.2
      rw [show a = 0 from h, norm_zero] at ha'
      linarith
    · have ha' : 1 - (2 * N : ℝ)⁻¹ ≤ ‖a‖ := ha.2
      have hlt : ‖parallelCentre N k / a‖ < 1 := by
        rw [norm_div, div_lt_one (by linarith)]
        linarith [(parallelCentre_bounds k).1, inv_pos.2 (by positivity : (0 : ℝ) < 2 * N)]
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      rw [sub_re, one_re]
      linarith [(re_le_norm (parallelCentre N k / a)).trans_lt hlt]
  have hFc : ∀ j, ContinuousOn (fun a => (holeWeight N j a : ℂ) * F j a) (outerDisc N) := fun j =>
    continuousOn_weighted isClosed_outerDisc (continuous_holeWeight j)
      (A := {a | ‖a - parallelCentre N j‖ ≤ (2 * N : ℝ)⁻¹})
      (B := {a | (2 * N : ℝ)⁻¹ ≤ ‖a - parallelCentre N j‖})
      (isClosed_le (by fun_prop) continuous_const) (isClosed_le continuous_const (by fun_prop))
      (Set.eq_univ_of_forall fun a : ℂ => le_total (α := ℝ) _ _)
      (fun a ha => by_contra fun h => absurd (holeWeight_spec j h).1 (not_lt.2 ha))
      (continuousOn_holeCorrection n j (hΛ j))
  have hGc : ContinuousOn G (outerDisc N) := by
    refine (continuousOn_finsetProd _ fun k _ => ContinuousOn.zpow₀ (by fun_prop) (n k)
      fun a ha => Or.inl (pow_ne_zero _ (hne a ha k))).mul ?_
    exact Complex.continuous_exp.comp_continuousOn
      ((continuousOn_finsetSum _ fun j _ => hFc j).add hF₀c)
  refine ⟨fun a => ‖G a‖⁻¹ • G a, (hGc.norm.inv₀ fun a ha => norm_ne_zero_iff.2 (hG0 a ha)).smul
    hGc, fun a ha => ?_, fun a ha => ?_, fun j c hc => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hG0 a ha))]
  · have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
    have hk : ∀ k, 1 - parallelCentre N k / a ≠ 0 := fun k h => by
      have := congrArg norm (sub_eq_zero.1 h)
      rw [norm_one, norm_div, ha, div_one] at this
      linarith [(parallelCentre_bounds k).1,
        inv_pos.2 (Nat.cast_pos.2 (Fin.pos k) : (0 : ℝ) < N)]
    have hw : w₀ a = 1 := by simp [w₀, ha]
    have e : G a = -I := by
      simp only [G, holeWeight_rim _ ha, ofReal_zero, zero_mul, sum_const_zero, zero_add, hw,
        ofReal_one, one_mul, F₀]
      have e1 : exp (∑ k, (n k : ℂ) * (2 * log (1 - parallelCentre N k / a))) =
          ∏ k, ((1 - parallelCentre N k / a) ^ 2) ^ n k := by
        rw [Complex.exp_sum]
        refine prod_congr rfl fun k _ => ?_
        rw [exp_int_mul, two_mul, exp_add, exp_log (hk k), ← sq]
      have e2 : T a = exp (∑ k, (n k : ℂ) * (2 * log (1 - parallelCentre N k / a))) := by
        rw [e1]
        show ∏ k, ((a - parallelCentre N k) ^ 2) ^ n k = _
        rw [prod_congr rfl fun k _ => show ((a - parallelCentre N k) ^ 2) ^ n k =
            (a ^ 2) ^ n k * ((1 - parallelCentre N k / a) ^ 2) ^ n k by
            rw [← mul_zpow, ← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ ha0],
          prod_mul_distrib, prod_zpow_eq_zpow_sum₀ _ _ (pow_ne_zero _ ha0), hsum, zpow_zero,
          one_mul]
      rw [exp_sub, exp_log (neg_ne_zero.2 I_ne_zero), ← e2]
      exact mul_div_cancel₀ _ (hT a (mem_outerDisc_iff.2 ⟨ha.le, fun k => le_of_not_gt fun hlt =>
        not_lt.2 (inv_pos.2 (by positivity [Fin.pos k] : (0 : ℝ) < 4 * N)).le (by
          linarith [norm_le_norm_add_norm_sub' a (parallelCentre N k), (parallelCentre_bounds k).1,
            show (4 * N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ from inv_anti₀ (Nat.cast_pos.2 (Fin.pos k))
              (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg _])])⟩))
    show ‖G a‖⁻¹ • G a = -I
    rw [e, norm_neg, norm_I, inv_one, one_smul]
  · obtain ⟨ea, hw1⟩ := holeWeight_edge j hc
    set a := parallelDisc N j ((1 / 2 : ℝ) • c)
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos j)
    have hs : ‖a - parallelCentre N j‖⁻¹ • (a - parallelCentre N j) = c := by
      rw [ea, norm_smul, hc, mul_one, Real.norm_of_nonneg (by positivity),
        inv_smul_smul₀ (by positivity)]
    obtain ⟨-, hrim, hoth⟩ := holeWeight_spec j (a := a) (by rw [hw1]; exact one_ne_zero)
    have hw : w₀ a = 0 := max_eq_left <| by
      have := mul_le_mul_of_nonneg_left (show (2 * N : ℝ)⁻¹ ≤ 1 - ‖a‖ by linarith)
        (by positivity : (0 : ℝ) ≤ 2 * N)
      rw [mul_inv_cancel₀ (by positivity)] at this
      linarith
    have hz : ∀ k ∈ univ.erase j, (a - parallelCentre N k) ^ 2 ≠ 0 := fun k hk =>
      pow_ne_zero _ fun h => by
        have := (parallelCentre_bounds j).2 k (ne_of_mem_erase hk)
        have h' := ea
        rw [sub_eq_zero.1 h] at h'
        rw [show parallelCentre N j - parallelCentre N k = -((4 * N : ℝ)⁻¹ • c) by
          rw [← h']; ring] at this
        have h3 := this.trans (abs_re_le_norm _)
        rw [norm_neg, norm_smul, hc, mul_one, Real.norm_of_nonneg (by positivity), mul_inv] at h3
        linarith [inv_pos.2 hN]
    have e : G a = kinkFrame (n j) c := by
      simp only [G, hw, ofReal_zero, zero_mul, add_zero]
      rw [sum_eq_single j (fun k _ hk => by rw [hoth k hk, ofReal_zero, zero_mul]) (by simp),
        hw1, ofReal_one, one_mul, exp_sub, exp_add, exp_sum_int_log _ _ hz, hs, exp_int_mul,
        exp_log (pow_ne_zero _ (by exact_mod_cast (by positivity : (4 * N : ℝ)⁻¹ ≠ 0))), hΛe j c hc]
      show (∏ k, ((a - parallelCentre N k) ^ 2) ^ n k) * _ = _
      rw [← mul_prod_erase univ _ (mem_univ j), ea, real_smul, mul_pow, mul_zpow]
      have hQ : (∏ k ∈ univ.erase j, ((a - parallelCentre N k) ^ 2) ^ n k) ≠ 0 :=
        prod_ne_zero_iff.2 fun k hk => zpow_ne_zero _ (hz k hk)
      push_cast
      have h4 : ((4 * N : ℂ)⁻¹ ^ 2) ^ n j ≠ 0 := zpow_ne_zero _
        (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (by positivity : (4 * N : ℝ) ≠ 0))))
      generalize ((4 * N : ℂ)⁻¹ ^ 2) ^ n j = X at h4 ⊢
      field_simp
    show ‖G a‖⁻¹ • G a = _
    rw [e]

/-! ### The radii -/

/-- The radius of the fibre of the levelled kink at a hole, over the radius of the frame. -/
def holeFactor (t : ℝ) (b : ℂ) : ℝ :=
  (1 + levelPush b * max 0 (1 - t * ‖levelBase b‖)) * (t * (levelRadius b)⁻¹)

/-- The fibre of the levelled kink is a rotated radial map. -/
theorem holeFibre_eq {g : ℂ} (hg : g ≠ 0) (b : ℂ) :
    pushBall (levelPush b) (g * levelBase b) = (‖g‖⁻¹ • g) * (holeFactor ‖g‖ b • b) := by
  rw [pushBall, norm_mul, holeFactor, levelBase]
  simp only [real_smul]
  push_cast
  have : (‖g‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hg)
  field_simp

theorem continuous_holeFactor : Continuous fun q : ℝ × ℂ => holeFactor q.1 q.2 := by
  unfold holeFactor levelPush
  have h1 : Continuous fun q : ℝ × ℂ => levelRadius q.2 :=
    continuous_levelRadius.comp continuous_snd
  have h2 : Continuous fun q : ℝ × ℂ => ‖levelBase q.2‖ :=
    (continuous_levelBase.comp continuous_snd).norm
  have h3 : Continuous fun q : ℝ × ℂ => (levelRadius q.2)⁻¹ :=
    h1.inv₀ fun q => (levelRadius_pos _).ne'
  fun_prop

/-- The radius grows with the level, and is small. -/
theorem holeFactor_spec {t : ℝ} (ht : t ∈ Ioc 0 boxWidth) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    0 < holeFactor t b ∧ holeFactor t b * ‖b‖ ≤ 1 / 4 ∧ ∀ b' : ℂ, ‖b'‖ ≤ 1 → ‖b‖ < ‖b'‖ →
      holeFactor t b * ‖b‖ < holeFactor t b' * ‖b'‖ := by
  obtain ⟨h0, h1⟩ := ht
  rw [boxWidth] at h1
  have key : ∀ x : ℂ, ‖x‖ ≤ 1 → (‖x‖ ≤ 1 / 2 ∧ holeFactor t x * ‖x‖ = 2 * t * ‖x‖) ∨
      (1 / 2 ≤ ‖x‖ ∧ holeFactor t x * ‖x‖ = (1 + (2 * ‖x‖ - 1) / 4 * (1 - t)) * t) := by
    intro x hx
    rcases le_total ‖x‖ (1 / 2) with h | h
    · left
      refine ⟨h, ?_⟩
      rw [holeFactor, levelPush, show levelRadius x = 1 / 2 from max_eq_left h]
      ring
    · right
      refine ⟨h, ?_⟩
      have hr : levelRadius x = ‖x‖ := max_eq_right h
      have h0' : (0 : ℝ) < ‖x‖ := by linarith
      rw [holeFactor, levelPush, levelBase, hr, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ h0'.ne', mul_one, max_eq_right (by linarith)]
      field_simp
  have hp := mul_nonneg (levelPush_mem hb).1 (le_max_left 0 (1 - t * ‖levelBase b‖))
  refine ⟨mul_pos (by linarith) (mul_pos h0
    (inv_pos.2 (levelRadius_pos b))), ?_, fun b' hb' hlt => ?_⟩
  · rcases key b hb with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> nlinarith [norm_nonneg b,
      mul_nonneg (sub_nonneg.2 hb) (mul_nonneg h0.le (show (0 : ℝ) ≤ 1 - t by linarith)),
      mul_pos h0 h0]
  · rcases key b hb with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases key b' hb' with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e, e'] <;> nlinarith [mul_pos h0 (show (0 : ℝ) < 1 - t by linarith),
        mul_pos (mul_pos h0 (show (0 : ℝ) < 1 - t by linarith)) (sub_pos.2 hlt),
        mul_pos h0 (sub_pos.2 hlt), mul_pos (mul_pos h0 h0) (sub_pos.2 hlt)]

/-- The profile at a hole is continuous over the collar. -/
theorem continuousOn_holeRadius {n : ℤ} (hn : n = 1 ∨ n = -1) (j : Fin N) :
    ContinuousOn (fun q : ℂ × ℂ => holeFactor
      ‖kinkFrame n (‖q.1 - parallelCentre N j‖⁻¹ • (q.1 - parallelCentre N j))‖ q.2)
      (outerDisc N ×ˢ closedBall 0 1) := by
  have hpos : ∀ a ∈ outerDisc N, (0 : ℝ) < ‖a - parallelCentre N j‖ := fun a ha =>
    (inv_pos.2 (by positivity [Fin.pos j] : (0 : ℝ) < 4 * N)).trans_le
      ((mem_outerDisc_iff.1 ha).2 j)
  have hd : ContinuousOn (fun a => a - parallelCentre N j) (outerDisc N) :=
    (continuous_id.sub continuous_const).continuousOn
  have hu : ContinuousOn (fun a => ‖a - parallelCentre N j‖⁻¹ • (a - parallelCentre N j))
      (outerDisc N) := (hd.norm.inv₀ fun a ha => (hpos a ha).ne').smul hd
  have hm : MapsTo (fun a => ‖a - parallelCentre N j‖⁻¹ • (a - parallelCentre N j)) (outerDisc N)
      (sphere (0 : ℂ) 1) := fun a ha => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos a ha).ne']
  have hg := ((continuousOn_kinkFrame hn).comp hu hm).norm
  have hq : ContinuousOn (fun q : ℂ × ℂ => ‖kinkFrame n
      (‖q.1 - parallelCentre N j‖⁻¹ • (q.1 - parallelCentre N j))‖)
      (outerDisc N ×ˢ closedBall 0 1) := hg.comp continuous_fst.continuousOn fun q hq => hq.1
  generalize hF : (fun q : ℂ × ℂ => ‖kinkFrame n
      (‖q.1 - parallelCentre N j‖⁻¹ • (q.1 - parallelCentre N j))‖) = G at hq
  have hG := hq.prodMk (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ)).continuousOn
  have := continuous_holeFactor.comp_continuousOn hG
  subst hF
  exact this

/-- **The fibres.** -/
theorem exists_outerFibre (n : Fin N → ℤ) (hn : ∀ j, n j = 1 ∨ n j = -1) (hsum : ∑ j, n j = 0)
    {lam : ℂ → ℝ} (hlam : ContinuousOn lam (outerDisc N)) (hpos : ∀ a ∈ outerDisc N, 0 < lam a)
    {e : ℝ} (he : 0 < e) :
    ∃ Φ : ℂ → ℂ → ℂ,
      ContinuousOn (fun q : ℂ × ℂ => Φ q.1 q.2) (outerDisc N ×ˢ closedBall 0 1) ∧
      (∀ a ∈ outerDisc N, InjOn (Φ a) (closedBall 0 1) ∧ Φ a 0 = 0 ∧
        ∀ b, ‖b‖ ≤ 1 → ‖Φ a b‖ ≤ max (lam a) (e / 4)) ∧
      (∀ a, ‖a‖ = 1 → ∀ b, Φ a b = lam a • (-I * b)) ∧
      ∀ j c, ‖c‖ = 1 → ∀ b,
        Φ (parallelDisc N j ((1 / 2 : ℝ) • c)) b =
          e • pushBall (levelPush b) (kinkFrame (n j) c * levelBase b) := by
  classical
  obtain ⟨U, hU, hU1, hUr, hUh⟩ := exists_outerFrame n hn hsum
  set dir : Fin N → ℂ → ℂ := fun j a =>
    ‖a - parallelCentre N j‖⁻¹ • (a - parallelCentre N j)
  have hdir : ∀ a ∈ outerDisc N, ∀ j, ‖dir j a‖ = 1 := fun a ha j => by
    have := (inv_pos.2 (by positivity [Fin.pos j] : (0 : ℝ) < 4 * N)).trans_le
      ((mem_outerDisc_iff.1 ha).2 j)
    simp only [dir, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ this.ne'
  set K : ℂ → ℂ → ℝ := fun a b =>
    ∑ j, holeWeight N j a * (e * holeFactor ‖kinkFrame (n j) (dir j a)‖ b) +
      (1 - ∑ j, holeWeight N j a) * lam a
  have hrad : ∀ a ∈ outerDisc N, ∀ j, ‖kinkFrame (n j) (dir j a)‖ ∈ Ioc 0 boxWidth :=
    fun a ha j => kinkFrame_spec _ (hdir a ha j)
  have hK : ∀ a ∈ outerDisc N, ∀ b : ℂ, ‖b‖ ≤ 1 → 0 < K a b ∧
      K a b * ‖b‖ ≤ max (lam a) (e / 4) ∧
      ∀ b' : ℂ, ‖b'‖ ≤ 1 → ‖b‖ < ‖b'‖ → K a b * ‖b‖ < K a b' * ‖b'‖ := by
    intro a ha b hb
    obtain ⟨hs, hw⟩ := sum_holeWeight_le ha
    have hspec := fun j => holeFactor_spec (hrad a ha j) hb
    have hl := hpos a ha
    by_cases h : ∃ j, holeWeight N j a ≠ 0
    · obtain ⟨j, hj⟩ := h
      have h0 : ∀ k, k ≠ j → holeWeight N k a = 0 := (holeWeight_spec j hj).2.2
      have e1 : ∀ b, K a b = holeWeight N j a * (e * holeFactor ‖kinkFrame (n j) (dir j a)‖ b) +
          (1 - holeWeight N j a) * lam a := fun b => by
        simp only [K]
        rw [Finset.sum_eq_single j (fun k _ hk => by rw [h0 k hk, zero_mul]) (by simp),
          Finset.sum_eq_single j (fun k _ hk => h0 k hk) (by simp)]
      rw [sum_eq_single j (fun k _ hk => h0 k hk) (by simp)] at hs
      obtain ⟨p1, p2, p3⟩ := hspec j
      have hwj : 0 < holeWeight N j a := lt_of_le_of_ne (hw j) (Ne.symm hj)
      refine ⟨?_, ?_, fun b' hb' hlt => ?_⟩ <;> rw [e1]
      · exact add_pos_of_pos_of_nonneg (mul_pos hwj (mul_pos he p1))
          (mul_nonneg (by linarith) hl.le)
      · have q1 : e * holeFactor ‖kinkFrame (n j) (dir j a)‖ b * ‖b‖ ≤ max (lam a) (e / 4) := by
          refine le_trans ?_ (le_max_right _ _)
          rw [mul_assoc]
          linarith [mul_le_mul_of_nonneg_left p2 he.le]
        have q2 : lam a * ‖b‖ ≤ max (lam a) (e / 4) :=
          (mul_le_of_le_one_right hl.le hb).trans (le_max_left _ _)
        nlinarith [mul_le_mul_of_nonneg_left q1 hwj.le,
          mul_le_mul_of_nonneg_left q2 (sub_nonneg.2 hs)]
      · rw [e1]
        nlinarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (p3 b' hb' hlt) he) hwj,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hs) hl.le) (sub_pos.2 hlt).le]
    · push Not at h
      have e1 : ∀ b, K a b = lam a := fun b => by simp [K, h]
      refine ⟨(e1 b).symm ▸ hl, ?_, fun b' _ hlt => ?_⟩
      · rw [e1]
        exact (mul_le_of_le_one_right hl.le hb).trans (le_max_left _ _)
      · rw [e1, e1]
        exact mul_lt_mul_of_pos_left hlt hl
  refine ⟨fun a b => U a * (K a b • b), ?_, fun a ha => ⟨fun b hb b' hb' h => ?_, by simp,
    fun b hb => ?_⟩, fun a ha b => ?_, fun j c hc b => ?_⟩
  · have hfst : MapsTo (Prod.fst : ℂ × ℂ → ℂ) (outerDisc N ×ˢ closedBall 0 1) (outerDisc N) :=
      fun q hq => hq.1
    refine (hU.comp continuousOn_fst hfst).mul ?_
    suffices h : ContinuousOn (fun q : ℂ × ℂ => K q.1 q.2) (outerDisc N ×ˢ closedBall 0 1) from
      h.smul (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ)).continuousOn
    show ContinuousOn (fun q : ℂ × ℂ => ∑ j, holeWeight N j q.1 *
        (e * holeFactor ‖kinkFrame (n j) (dir j q.1)‖ q.2) +
      (1 - ∑ j, holeWeight N j q.1) * lam q.1) _
    refine ContinuousOn.add (continuousOn_finsetSum _ fun j _ => ?_) ?_
    · exact ((continuous_holeWeight j).comp continuous_fst).continuousOn.mul
        (continuousOn_const.mul (continuousOn_holeRadius (hn j) j))
    · exact (continuous_const.sub (continuous_finsetSum _ fun j _ =>
        (continuous_holeWeight j).comp continuous_fst)).continuousOn.mul
          (hlam.comp continuousOn_fst hfst)
  · rw [mem_closedBall_zero_iff] at hb hb'
    have hU0 : U a ≠ 0 := norm_ne_zero_iff.1 (by rw [hU1 a ha]; exact one_ne_zero)
    have h' : K a b • b = K a b' • b' := mul_left_cancel₀ hU0 h
    have hn : K a b * ‖b‖ = K a b' * ‖b'‖ := by
      have := congrArg norm h'
      rwa [norm_smul, norm_smul, Real.norm_of_nonneg (hK a ha b hb).1.le,
        Real.norm_of_nonneg (hK a ha b' hb').1.le] at this
    have heq : ‖b‖ = ‖b'‖ := le_antisymm
      (not_lt.1 fun hlt => ((hK a ha b' hb').2.2 b hb hlt).ne hn.symm)
      (not_lt.1 fun hlt => ((hK a ha b hb).2.2 b' hb' hlt).ne hn)
    rcases eq_or_ne ‖b‖ 0 with h0 | h0
    · rw [norm_eq_zero.1 h0, norm_eq_zero.1 (heq.symm.trans h0)]
    · rw [← heq] at hn
      rw [mul_right_cancel₀ h0 hn] at h'
      exact smul_right_injective ℂ (hK a ha b' hb').1.ne' h'
  · rw [norm_mul, hU1 a ha, one_mul, norm_smul, Real.norm_of_nonneg (hK a ha b hb).1.le]
    exact (hK a ha b hb).2.1
  · show U a * (K a b • b) = _
    simp only [K, holeWeight_rim _ ha, zero_mul, Finset.sum_const_zero, zero_add, sub_zero, one_mul,
      hUr a ha, mul_smul_comm]
  · obtain ⟨ea, hw⟩ := holeWeight_edge j hc
    set a := parallelDisc N j ((1 / 2 : ℝ) • c)
    have h0 : ∀ k, k ≠ j → holeWeight N k a = 0 :=
      (holeWeight_spec j (a := a) (by rw [hw]; exact one_ne_zero)).2.2
    have hd : dir j a = c := by
      simp only [dir]
      rw [ea, norm_smul, hc, mul_one, Real.norm_of_nonneg (by positivity),
        inv_smul_smul₀ (by positivity [Fin.pos j])]
    show U a * (K a b • b) = _
    simp only [K]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [h0 k hk, zero_mul]) (by simp),
      Finset.sum_eq_single j (fun k _ hk => h0 k hk) (by simp), hw, hd, one_mul, sub_self,
      zero_mul, add_zero, hUh j c hc,
      holeFibre_eq (norm_pos_iff.1 (kinkFrame_spec (n j) hc).1), mul_smul, mul_smul_comm]

end DiscEmbedding.CapModel
