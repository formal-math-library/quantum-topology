/-
A cube is carried onto one side of the seam, smoothly near given curves in it.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.InterchangeSide
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth placement of a cube beside a seam

The part of the cube on one side of the seam of a sum is a cube, parametrised on the boundary by
the piecewise linear coordinates of the sum.  Given a compact set in the cube which meets the
boundary only on the top and bottom near the feet, this parametrisation extends by a horizontal
homeomorphism which on that set is given by a smooth function increasing in the first coordinate.

## Main results

* `FiniteTypeFoundations.exists_smoothStretch`.
* `FiniteTypeFoundations.exists_leftPlacement`, `FiniteTypeFoundations.exists_rightPlacement`.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- A smooth increasing function which is the identity up to `11/24` and is below `1/2` at `1`. -/
theorem exists_smoothStretch : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ u, 0 < deriv s u) ∧
    (∀ u ≤ 11 / 24, s u = u) ∧ s 1 < 1 / 2 := by
  set c : ℝ := 11 / 24 with hc
  let w : ℝ → ℝ := fun u => 1 - 19 / 20 * Real.smoothTransition ((u - c) * 100)
  have hw : ContDiff ℝ ∞ w :=
    contDiff_const.sub (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)))
  let s : ℝ → ℝ := fun u => c + ∫ t in c..u, w t
  have hs : ∀ u, HasDerivAt s (w u) u := fun u =>
    (hw.continuous.integral_hasStrictDerivAt c u).hasDerivAt.const_add c
  have hle : ∀ u, w u ≤ 1 := fun u => by
    simp only [w]
    linarith [Real.smoothTransition.nonneg ((u - c) * 100)]
  have hint : ∀ a b, IntervalIntegrable w volume a b := fun a b =>
    hw.continuous.intervalIntegrable a b
  refine ⟨s, contDiff_infty_iff_deriv.2 ⟨fun u => (hs u).differentiableAt, ?_⟩, fun u => ?_,
    fun u hu => ?_, ?_⟩
  · rwa [show deriv s = w from funext fun u => (hs u).deriv]
  · rw [(hs u).deriv]
    simp only [w]
    linarith [Real.smoothTransition.le_one ((u - c) * 100)]
  · show c + ∫ t in c..u, w t = u
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun t ht => ?_)]
    · simp
    · rw [uIcc_of_ge hu] at ht
      simp only [w, Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht.2) (by norm_num : (0 : ℝ) ≤ 100))]
      ring
  · show c + ∫ t in c..1, w t < 1 / 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint c (c + 1 / 100))
      (hint (c + 1 / 100) 1)]
    have h1 : ∫ t in c..(c + 1 / 100), w t ≤ 1 / 100 :=
      (intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
        fun t _ => hle t).trans_eq (by simp)
    have h2 : ∫ t in (c + 1 / 100)..1, w t = (1 - (c + 1 / 100)) * (1 / 20) := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 / 20 : ℝ)) (fun t ht => ?_)]
      · simp
      · rw [uIcc_of_le (by norm_num [c])] at ht
        have ht1 : (1 : ℝ) ≤ (t - c) * 100 := by
          have := ht.1
          simp only [hc] at this ⊢
          linarith
        simp only [w, Real.smoothTransition.one_of_one_le ht1]
        norm_num
    rw [h2]
    norm_num [c] at h1 ⊢
    linarith

variable {g f h k : ℕ}

/-- **A cube becomes the left of the seam.**  The boundary map of the left summand extends to the
cube, horizontally, and on the given compact set by a smooth function `φ`. -/
theorem exists_leftPlacement (g f h k : ℕ) {C : Set Space} (hC : IsCompact C)
    (hin : ∀ q ∈ C, |q 0| < 1 ∧ |q 1| < 1 ∧ |q 2| ≤ 1)
    (htop : ∀ q ∈ C, q 2 = 1 → ((g : ℝ) + 1) / 2 * (q 0 + 1) ≤ g + 5 / 12)
    (hbot : ∀ q ∈ C, q 2 = -1 → ((f : ℝ) + 1) / 2 * (q 0 + 1) ≤ f + 5 / 12) :
    ∃ (φ : ℝ × ℝ → ℝ) (H : Space → Space), ContDiff ℝ ∞ φ ∧
      (∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun t => φ (t, z)) x) ∧
      Continuous H ∧ (∀ q, H q 1 = q 1 ∧ H q 2 = q 2) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, StrictMono fun x => H !₂[x, y, z] 0) ∧
      (∀ q, |q 0| = 1 ∨ |q 1| = 1 ∨ |q 2| = 1 → |q 2| ≤ 1 →
        H q 0 = sideLeftCoord g f h k (q 0) (q 2)) ∧
      ∀ q ∈ C, H q 0 = φ (q 0, q 2) := by
  obtain ⟨s, hs, hs', hsid, hs1⟩ := exists_smoothStretch
  -- a margin
  obtain ⟨δ, hδ, hmargin⟩ := hC.exists_forall_le' (a := (0 : ℝ))
    (f := fun q : Space => min (min (1 - |q 0|) (1 - |q 1|))
      (min (max (1 - q 2) ((g : ℝ) + 11 / 24 - ((g : ℝ) + 1) / 2 * (q 0 + 1)))
        (max (1 + q 2) ((f : ℝ) + 11 / 24 - ((f : ℝ) + 1) / 2 * (q 0 + 1)))))
    (by fun_prop) (fun q hq => by
      obtain ⟨h0, h1, h2⟩ := hin q hq
      refine lt_min (lt_min (by linarith) (by linarith)) (lt_min ?_ ?_) <;> rw [lt_max_iff]
      · rcases (abs_le.1 h2).2.lt_or_eq with e | e
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith [htop q hq e])
      · rcases (abs_le.1 h2).1.lt_or_eq with e | e
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith [hbot q hq e.symm]))
  set η : ℝ := min δ 1 with hηdef
  have hη : 0 < η := lt_min hδ one_pos
  -- the smooth coordinate of a face
  let ℓ : ℕ → ℕ → ℝ → ℝ := fun n m x =>
    2 * ((n : ℝ) + s (((n : ℝ) + 1) / 2 * (x + 1) - n)) / ((n : ℝ) + m + 1) - 1
  have hℓ : ∀ n m, ContDiff ℝ ∞ (ℓ n m) := fun n m =>
    (((contDiff_const.mul (contDiff_const.add (hs.comp ((contDiff_const.mul
      (contDiff_id.add contDiff_const)).sub contDiff_const)))).div_const _).sub contDiff_const)
  have hℓd : ∀ (n m : ℕ) x, 0 < deriv (ℓ n m) x := fun n m x => by
    have hd := ((hs.differentiable (by norm_num)
      (((n : ℝ) + 1) / 2 * (x + 1) - n)).hasDerivAt).comp x
        ((((hasDerivAt_id' x).add_const (1 : ℝ)).const_mul (((n : ℝ) + 1) / 2)).sub_const (n : ℝ))
    have hd' := (((hd.const_add (n : ℝ)).const_mul (2 : ℝ)).div_const ((n : ℝ) + m + 1)).sub_const
      (1 : ℝ)
    refine lt_of_lt_of_eq ?_ hd'.deriv.symm
    have := hs' (((n : ℝ) + 1) / 2 * (x + 1) - n)
    positivity
  have hℓm : ∀ n m, StrictMono (ℓ n m) := fun n m => strictMono_of_deriv_pos (hℓd n m)
  have hℓeq : ∀ (n m : ℕ) x, ((n : ℝ) + 1) / 2 * (x + 1) ≤ n + 11 / 24 →
      ℓ n m x = leftCoord n m x := fun n m x hx => by
    simp only [ℓ, leftCoord, leftStretch_of_le hx,
      hsid (((n : ℝ) + 1) / 2 * (x + 1) - n) (by linarith)]
    ring
  have hgap : ∀ n m : ℕ, 0 ≤ leftCoord n m 1 - ℓ n m 1 := fun n m => by
    rw [leftCoord, show ((n : ℝ) + 1) / 2 * (1 + 1) = n + 1 by ring, leftStretch_end]
    simp only [ℓ, show ((n : ℝ) + 1) / 2 * (1 + 1) - n = 1 by ring]
    have : (0 : ℝ) < (n : ℝ) + m + 1 := by positivity
    rw [sub_sub_sub_cancel_right, ← sub_div]
    exact div_nonneg (by linarith) this.le
  -- cut-off functions
  let e : ℝ → ℝ := fun x => max 0 (1 - (1 - x) / η)
  let a : ℝ → ℝ := fun z => min 1 (max 0 (1 - (1 - z) / η))
  let c : ℝ → ℝ := fun y => max 0 (min 1 ((1 - |y|) / η))
  have he : Monotone e := fun u v huv => by
    refine max_le_max le_rfl ?_
    gcongr
  let L : ℕ → ℕ → ℝ → ℝ → ℝ := fun n m t x =>
    t * leftCoord n m x + (1 - t) * (ℓ n m x + (leftCoord n m 1 - ℓ n m 1) * e x)
  have hL : ∀ n m t, 0 ≤ t → t ≤ 1 → StrictMono (L n m t) := fun n m t h0 h1 =>
    strictMono_mean (strictMono_leftCoord n m)
      ((hℓm n m).add_monotone (he.const_mul (hgap n m))) h0 h1
  have hL0 : ∀ n m t, L n m t (-1) = -1 := fun n m t => by
    have he0 : e (-1) = 0 := max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ hη]
      linarith [min_le_right δ 1])
    have hp : ((n : ℝ) + 1) / 2 * (-1 + 1) ≤ n + 11 / 24 := by
      simp; positivity
    simp only [L, he0, hℓeq n m (-1) hp, leftCoord_neg_one]
    ring
  have hL1 : ∀ n m t, L n m t 1 = leftCoord n m 1 := fun n m t => by
    have he1 : e 1 = 1 := by simp [e]
    simp only [L, he1]
    ring
  let A : ℝ → ℝ → ℝ := fun x z =>
    (1 + z) / 2 * L g h (a z) x + (1 - (1 + z) / 2) * L f k (a (-z)) x
  let H : Space → Space := fun q =>
    !₂[c (q 1) * A (q 0) (q 2) + (1 - c (q 1)) * sideLeftCoord g f h k (q 0) (q 2), q 1, q 2]
  refine ⟨fun p => (1 + p.2) / 2 * ℓ g h p.1 + (1 - p.2) / 2 * ℓ f k p.1, H, ?_, fun x z hz => ?_,
    ?_, fun q => ⟨rfl, rfl⟩, fun y hy z hz => ?_, fun q hq hz => ?_, fun q hq => ?_⟩
  · exact (((contDiff_const.add contDiff_snd).div_const _).mul ((hℓ g h).comp contDiff_fst)).add
      (((contDiff_const.sub contDiff_snd).div_const _).mul ((hℓ f k).comp contDiff_fst))
  · have hd := (((hℓ g h).differentiable (by norm_num) x).hasDerivAt.const_mul ((1 + z) / 2)).fun_add
      (((hℓ f k).differentiable (by norm_num) x).hasDerivAt.const_mul ((1 - z) / 2))
    rw [hd.deriv]
    rcases hz.1.eq_or_lt with rfl | hlt
    · norm_num; exact hℓd f k x
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hℓd g h x))
        (mul_nonneg (by linarith [hz.2]) (hℓd f k x).le)
  · have := fun n m => (hℓ n m).continuous
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simp only [A, L, a, c, e, sideLeftCoord]
      fun_prop
    · show Continuous fun q : Space => q 1
      fun_prop
    · show Continuous fun q : Space => q 2
      fun_prop
  · have hA : StrictMono fun x => A x z :=
      strictMono_mean (hL g h _ (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _))
        (hL f k _ (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _))
        (by linarith [hz.1]) (by linarith [hz.2])
    show StrictMono fun x => c y * A x z + (1 - c y) * sideLeftCoord g f h k x z
    exact strictMono_mean hA (strictMono_sideLeftCoord (abs_le.2 hz))
      (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
  · show c (q 1) * A (q 0) (q 2) + (1 - c (q 1)) * sideLeftCoord g f h k (q 0) (q 2) = _
    by_cases hy : |q 1| = 1
    · simp [c, hy]
    · suffices A (q 0) (q 2) = sideLeftCoord g f h k (q 0) (q 2) by rw [this]; ring
      rcases hq with hx | hy' | hz1
      · rcases (abs_eq zero_le_one).1 hx with hx | hx <;>
          simp only [A, hx, hL0, hL1, sideLeftCoord, leftCoord_neg_one] <;> ring
      · exact absurd hy' hy
      · rcases (abs_eq zero_le_one).1 hz1 with hz1 | hz1
        · have ha : a 1 = 1 := by simp [a]
          simp only [A, hz1, ha, L, sideLeftCoord]
          ring
        · have ha : a (- -1) = 1 := by simp [a]
          simp only [A, hz1, ha, L, sideLeftCoord]
          ring
  · show c (q 1) * A (q 0) (q 2) + (1 - c (q 1)) * sideLeftCoord g f h k (q 0) (q 2) = _
    have hm : η ≤ _ := (min_le_left δ 1).trans (hmargin q hq)
    simp only [le_min_iff] at hm
    obtain ⟨⟨hx, hy⟩, htop', hbot'⟩ := hm
    have hc : c (q 1) = 1 := by
      simp only [c]
      rw [min_eq_left ((one_le_div hη).2 hy), max_eq_right zero_le_one]
    have he0 : e (q 0) = 0 := max_eq_left (by
      rw [sub_nonpos, one_le_div hη]
      linarith [le_abs_self (q 0)])
    have hface : ∀ (n m : ℕ) z,
        η ≤ max (1 - z) ((n : ℝ) + 11 / 24 - ((n : ℝ) + 1) / 2 * (q 0 + 1)) →
        L n m (a z) (q 0) = ℓ n m (q 0) := fun n m z hz => by
      rcases le_max_iff.1 hz with hz | hz
      · have : a z = 0 := by
          simp only [a]
          rw [max_eq_left (by rw [sub_nonpos, one_le_div hη]; exact hz), min_eq_right zero_le_one]
        simp [L, this, he0]
      · simp [L, he0, hℓeq n m (q 0) (by linarith)]
        ring
    simp only [hc, A, hface g h (q 2) htop', hface f k (-q 2) (by rwa [sub_neg_eq_add])]
    ring

/-- The right summand is the mirror of a left one. -/
theorem rightCoord_eq_neg_leftCoord (g h : ℕ) (x : ℝ) :
    rightCoord g h x = -leftCoord h g (-x) := by
  have e : ∀ X : ℝ, rightStretch g X = g + h + 1 - leftStretch h (h + 1 - X) := fun X => by
    simp only [rightStretch, leftStretch]
    rw [← max_sub_sub_left]
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [rightCoord, leftCoord, e]
  rw [show ((h : ℝ) + 1) / 2 * (-x + 1) = h + 1 - ((h : ℝ) + 1) / 2 * (x + 1) by ring]
  field_simp
  ring

/-- The right piece of the side is the mirror of a left one. -/
theorem sideRightCoord_eq_neg_sideLeftCoord (g f h k : ℕ) (x z : ℝ) :
    sideRightCoord g f h k x z = -sideLeftCoord h k g f (-x) z := by
  simp only [sideRightCoord, sideLeftCoord, rightCoord_eq_neg_leftCoord]
  ring

/-- The mirror of the first axis. -/
private def flipX (q : Space) : Space :=
  !₂[-q 0, q 1, q 2]

/-- **A cube becomes the right of the seam.** -/
theorem exists_rightPlacement (g f h k : ℕ) {C : Set Space} (hC : IsCompact C)
    (hin : ∀ q ∈ C, |q 0| < 1 ∧ |q 1| < 1 ∧ |q 2| ≤ 1)
    (htop : ∀ q ∈ C, q 2 = 1 → 7 / 12 ≤ ((h : ℝ) + 1) / 2 * (q 0 + 1))
    (hbot : ∀ q ∈ C, q 2 = -1 → 7 / 12 ≤ ((k : ℝ) + 1) / 2 * (q 0 + 1)) :
    ∃ (φ : ℝ × ℝ → ℝ) (H : Space → Space), ContDiff ℝ ∞ φ ∧
      (∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun t => φ (t, z)) x) ∧
      Continuous H ∧ (∀ q, H q 1 = q 1 ∧ H q 2 = q 2) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, StrictMono fun x => H !₂[x, y, z] 0) ∧
      (∀ q, |q 0| = 1 ∨ |q 1| = 1 ∨ |q 2| = 1 → |q 2| ≤ 1 →
        H q 0 = sideRightCoord g f h k (q 0) (q 2)) ∧
      ∀ q ∈ C, H q 0 = φ (q 0, q 2) := by
  have hflip : Continuous flipX := by unfold flipX; fun_prop
  obtain ⟨φ, H, hφ, hd, hH, hH12, hmono, hside, hCeq⟩ := exists_leftPlacement h k g f
    (hC.image hflip)
    (by rintro _ ⟨q, hq, rfl⟩; simpa [flipX] using hin q hq)
    (by
      rintro _ ⟨q, hq, rfl⟩ e
      show ((h : ℝ) + 1) / 2 * (-q 0 + 1) ≤ _
      linarith [htop q hq e])
    (by
      rintro _ ⟨q, hq, rfl⟩ e
      show ((k : ℝ) + 1) / 2 * (-q 0 + 1) ≤ _
      linarith [hbot q hq e])
  refine ⟨fun p => -φ (-p.1, p.2), fun q => flipX (H (flipX q)),
    (hφ.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg, fun x z hz => ?_, hflip.comp
      (hH.comp hflip), fun q => ⟨(hH12 _).1, (hH12 _).2⟩, fun y hy z hz u v huv => ?_,
    fun q hq hz => ?_, fun q hq => ?_⟩
  · have hd' := (((hφ.comp (contDiff_id.prodMk contDiff_const :
        ContDiff ℝ ∞ fun t : ℝ => (t, z))).differentiable (by norm_num) (-x)).hasDerivAt.comp x
          (hasDerivAt_neg x)).neg
    have hp := hd (-x) z hz
    show 0 < deriv (fun t => -φ (-t, z)) x
    refine lt_of_lt_of_eq ?_ hd'.deriv.symm
    simpa [Function.comp_def] using hp
  · show -H (flipX !₂[u, y, z]) 0 < -H (flipX !₂[v, y, z]) 0
    have := hmono y hy z hz (neg_lt_neg huv)
    simpa [flipX] using this
  · show -H (flipX q) 0 = _
    rw [hside (flipX q) (by simpa [flipX] using hq) hz, sideRightCoord_eq_neg_sideLeftCoord]
    rfl
  · show -H (flipX q) 0 = _
    rw [hCeq _ ⟨q, hq, rfl⟩]
    rfl

end FiniteTypeFoundations

end
