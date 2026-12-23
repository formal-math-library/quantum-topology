/-
The end of a finger of a block seen along the verticals.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Rify

/-!
# A cone with a deepened bottom

The cone at the end of a finger stands on a disc that is parallel to the verticals.  Pushing the
bottom of the cone down along the finger, least at the rim and most over the line that the
strands of the finger follow, gives a set that meets each vertical line in an interval round
that line, symmetric near the strands.

Coordinates are those relative to the finger: `x` across it in the plane of the picture, `y`
along it, `z` towards the eye.

## Main definitions

* `Canon.CraneYetter.capHalf`, `capMiddle`: the half width of the disc and the line in it;
* `Canon.CraneYetter.capShare`: how much of the disc a vertical line of the deepened cone spans;
* `Canon.CraneYetter.capLow`, `capHigh`: the ends of its interval, from the line;
* `Canon.CraneYetter.capPush`: the push along the finger.

## Main results

* `Canon.CraneYetter.mem_deepCone_iff`: the deepened cone on a vertical line.
-/

open Set Real Filter Topology

noncomputable section

namespace Canon.CraneYetter

/-- Clamped to the unit interval. -/
def unitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Half the length of the vertical chord of the disc at the bottom of a cone. -/
def capHalf (x : ℝ) : ℝ := √((3 / 80) ^ 2 - x ^ 2)

/-- The line through the middles of the strands in the disc at the bottom of a cone. -/
def capMiddle (x : ℝ) : ℝ :=
  -(9 / 1000 * unitClamp (200 * (16 / 1000 - |x|)) + 15 / 1000 * unitClamp (2000 / 27 * (3 / 80 - |x|)))

/-- The radius of the cone at a height. -/
def coneRadiusAt (y : ℝ) : ℝ := max 0 (3 / 80 - 6 / 5 * (y - 383 / 16))

/-- The share of the chord of the disc spanned at a point of the plane of the picture. -/
def capShare (x y : ℝ) : ℝ :=
  if y ≤ 383 / 16 then max 0 (1 - (383 / 16 - y) / capHalf x)
  else √(coneRadiusAt y ^ 2 - x ^ 2) / capHalf x

/-- The middle of a vertical interval of the deepened cone. -/
def capCentre (x y : ℝ) : ℝ :=
  if y ≤ 383 / 16 then capMiddle x else capMiddle x * capShare x y

/-- The interval reaches this far below its middle. -/
def capLow (x y : ℝ) : ℝ := (capHalf x + capMiddle x) * capShare x y

/-- The interval reaches this far above its middle. -/
def capHigh (x y : ℝ) : ℝ :=
  capLow x y - 2 * capMiddle x *
    if y ≤ 383 / 16 then max 0 (2 * capShare x y - 1) else capShare x y

/-- The depth to which the bottom of the cone is pushed at a point of its disc. -/
def capDepth (x z : ℝ) : ℝ :=
  capHalf x * max 0 (1 - max ((capMiddle x - z) / (capHalf x + capMiddle x))
    (min ((z - capMiddle x) / (capHalf x + capMiddle x))
      ((z - 3 * capMiddle x) / (capHalf x - 3 * capMiddle x))))

/-- The top of the cone over a point of its disc. -/
def coneTop (x z : ℝ) : ℝ := 383 / 16 + max 0 (5 / 6 * (3 / 80 - √(x ^ 2 + z ^ 2)))

/-- The push along the finger at a point. -/
def capPush (x y z : ℝ) : ℝ :=
  capDepth x z * if y ≤ 383 / 16 then max 0 (1 - 4 * (383 / 16 - y))
    else max 0 (1 - (y - 383 / 16) / (coneTop x z - 383 / 16))

theorem unitClamp_mem (t : ℝ) : unitClamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

@[fun_prop]
theorem continuous_unitClamp : Continuous unitClamp := by unfold unitClamp; fun_prop

@[fun_prop]
theorem continuous_capHalf : Continuous capHalf := by unfold capHalf; fun_prop

@[fun_prop]
theorem continuous_capMiddle : Continuous capMiddle := by unfold capMiddle; fun_prop

theorem capHalf_nonneg (x : ℝ) : 0 ≤ capHalf x := sqrt_nonneg _

theorem capHalf_le (x : ℝ) : capHalf x ≤ 3 / 80 :=
  (sqrt_le_left (by norm_num)).2 (by nlinarith)

theorem capHalf_pos {x : ℝ} (hx : |x| < 3 / 80) : 0 < capHalf x :=
  sqrt_pos.2 (by rw [← sq_abs x]; nlinarith [abs_nonneg x])

theorem sq_capHalf {x : ℝ} (hx : |x| ≤ 3 / 80) : capHalf x ^ 2 = (3 / 80) ^ 2 - x ^ 2 :=
  sq_sqrt (by rw [← sq_abs x]; nlinarith [abs_nonneg x])

theorem capHalf_eq_zero {x : ℝ} (hx : 3 / 80 ≤ |x|) : capHalf x = 0 :=
  sqrt_eq_zero'.2 (by rw [← sq_abs x]; nlinarith [abs_nonneg x])

theorem capMiddle_nonpos (x : ℝ) : capMiddle x ≤ 0 := by
  have h₁ := (unitClamp_mem (200 * (16 / 1000 - |x|))).1
  have h₂ := (unitClamp_mem (2000 / 27 * (3 / 80 - |x|))).1
  simp only [capMiddle]
  linarith

theorem capMiddle_eq_zero {x : ℝ} (hx : 3 / 80 ≤ |x|) : capMiddle x = 0 := by
  simp only [capMiddle, unitClamp]
  rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  norm_num

theorem neg_capMiddle_lt {x : ℝ} (hx : |x| < 3 / 80) : -capMiddle x < capHalf x := by
  have h0 := abs_nonneg x
  refine lt_sqrt_of_sq_lt ?_
  rw [← sq_abs x]
  have h₁ := unitClamp_mem (200 * (16 / 1000 - |x|))
  have h₂ := unitClamp_mem (2000 / 27 * (3 / 80 - |x|))
  have hnn : 0 ≤ -capMiddle x := neg_nonneg.2 (capMiddle_nonpos x)
  rcases le_total |x| (16 / 1000) with h | h
  · have : -capMiddle x ≤ 24 / 1000 := by simp only [capMiddle]; linarith [h₁.2, h₂.2]
    nlinarith
  have e : unitClamp (200 * (16 / 1000 - |x|)) = 0 := by
    simp only [unitClamp]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rcases le_total |x| (24 / 1000) with h' | h'
  · have : -capMiddle x ≤ 15 / 1000 := by simp only [capMiddle]; linarith [h₁.2, h₂.2, e]
    nlinarith
  · have e₂ : unitClamp (2000 / 27 * (3 / 80 - |x|)) = 2000 / 27 * (3 / 80 - |x|) := by
      simp only [unitClamp]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    simp only [capMiddle, e, e₂] at hnn ⊢
    nlinarith

theorem capHalf_add_capMiddle_nonneg (x : ℝ) : 0 ≤ capHalf x + capMiddle x := by
  rcases lt_or_ge |x| (3 / 80) with h | h
  · linarith [neg_capMiddle_lt h]
  · rw [capHalf_eq_zero h, capMiddle_eq_zero h, add_zero]

theorem capShare_nonneg (x y : ℝ) : 0 ≤ capShare x y := by
  unfold capShare
  split_ifs
  · exact le_max_left _ _
  · exact div_nonneg (sqrt_nonneg _) (capHalf_nonneg x)

theorem capShare_le_one (x y : ℝ) : capShare x y ≤ 1 := by
  unfold capShare
  split_ifs with h
  · exact max_le zero_le_one (sub_le_self _ (div_nonneg (by linarith) (capHalf_nonneg x)))
  · refine div_le_one_of_le₀ ?_ (capHalf_nonneg x)
    refine sqrt_le_sqrt (sub_le_sub_right ?_ _)
    refine pow_le_pow_left₀ (le_max_left _ _) (max_le (by norm_num) ?_) 2
    linarith [not_le.1 h]

theorem capLow_nonneg (x y : ℝ) : 0 ≤ capLow x y :=
  mul_nonneg (capHalf_add_capMiddle_nonneg x) (capShare_nonneg x y)

theorem capLow_le_capHigh (x y : ℝ) : capLow x y ≤ capHigh x y := by
  have : 0 ≤ if y ≤ 383 / 16 then max 0 (2 * capShare x y - 1) else capShare x y := by
    split_ifs
    · exact le_max_left _ _
    · exact capShare_nonneg x y
  have := mul_nonpos_of_nonpos_of_nonneg (capMiddle_nonpos x) this
  simp only [capHigh]
  linarith

/-- The share times the half chord depends continuously on the point. -/
theorem continuous_capHalf_mul_capShare :
    Continuous fun p : ℝ × ℝ => capHalf p.1 * capShare p.1 p.2 := by
  have e : (fun p : ℝ × ℝ => capHalf p.1 * capShare p.1 p.2) = fun p =>
      if p.2 ≤ 383 / 16 then max 0 (capHalf p.1 - (383 / 16 - p.2))
      else √(coneRadiusAt p.2 ^ 2 - p.1 ^ 2) := by
    funext p
    rcases eq_or_ne (capHalf p.1) 0 with h0 | h0
    · split_ifs with h
      · rw [h0, zero_mul, max_eq_left (by linarith)]
      · rw [h0, zero_mul]
        refine (le_antisymm (le_of_le_of_eq ?_ h0) (sqrt_nonneg _)).symm
        refine sqrt_le_sqrt (sub_le_sub_right (pow_le_pow_left₀ (le_max_left _ _)
          (max_le (by norm_num) (by linarith [not_le.1 h])) 2) _)
    · simp only [capShare]
      split_ifs
      · rw [mul_max_of_nonneg _ _ (capHalf_nonneg _), mul_zero, mul_sub, mul_one,
          mul_div_cancel₀ _ h0]
      · rw [mul_div_cancel₀ _ h0]
  rw [e]
  refine Continuous.if_le (by fun_prop) (by unfold coneRadiusAt; fun_prop) continuous_snd
    continuous_const fun p hp => ?_
  rw [hp, sub_self, sub_zero, max_eq_right (capHalf_nonneg _), capHalf, coneRadiusAt]
  norm_num

/-- A bounded multiple of a continuous function which vanishes where the factor jumps. -/
theorem continuousAt_mul_of_bounded {α : Type*} [TopologicalSpace α] {f b : α → ℝ} {a : α}
    (hf : ContinuousAt f a) (h0 : f a = 0) (hb : ∀ x, |b x| ≤ 1) :
    ContinuousAt (fun x => f x * b x) a := by
  have h : Tendsto (fun x => |f x|) (𝓝 a) (𝓝 0) := by
    have := hf.abs.tendsto
    rwa [h0, abs_zero] at this
  rw [ContinuousAt, h0, zero_mul]
  exact squeeze_zero_norm (fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb x)) h

/-- The middle times the share depends continuously on the point. -/
theorem continuous_capMiddle_mul_capShare :
    Continuous fun p : ℝ × ℝ => capMiddle p.1 * capShare p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  rcases lt_or_ge |a.1| (3 / 80) with h | h
  · have hne : ∀ᶠ p in 𝓝 a, capHalf p.1 ≠ 0 :=
      (continuous_fst.abs.continuousAt.eventually_lt continuousAt_const h).mono fun p hp =>
        (capHalf_pos hp).ne'
    have hd : ContinuousAt (fun p : ℝ × ℝ =>
        capMiddle p.1 / capHalf p.1 * (capHalf p.1 * capShare p.1 p.2)) a :=
      ((continuous_capMiddle.comp continuous_fst).continuousAt.div
        (continuous_capHalf.comp continuous_fst).continuousAt (capHalf_pos h).ne').mul
        continuous_capHalf_mul_capShare.continuousAt
    exact hd.congr (hne.mono fun p hp => by field_simp)
  · exact continuousAt_mul_of_bounded (continuous_capMiddle.comp continuous_fst).continuousAt
      (capMiddle_eq_zero h) fun p =>
        abs_le.2 ⟨by linarith [capShare_nonneg p.1 p.2], capShare_le_one _ _⟩

@[fun_prop]
theorem continuous_capLow : Continuous fun p : ℝ × ℝ => capLow p.1 p.2 := by
  refine (continuous_capHalf_mul_capShare.add continuous_capMiddle_mul_capShare).congr fun p => ?_
  simp [capLow, add_mul]

@[fun_prop]
theorem continuous_capHigh : Continuous fun p : ℝ × ℝ => capHigh p.1 p.2 := by
  have e : ∀ p : ℝ × ℝ, capMiddle p.1 *
      (if p.2 ≤ 383 / 16 then max 0 (2 * capShare p.1 p.2 - 1) else capShare p.1 p.2) =
      if p.2 ≤ 383 / 16 then min 0 (2 * (capMiddle p.1 * capShare p.1 p.2) - capMiddle p.1)
      else capMiddle p.1 * capShare p.1 p.2 := fun p => by
    split_ifs
    · have hm := capMiddle_nonpos p.1
      rcases le_total (2 * capShare p.1 p.2 - 1) 0 with h | h
      · rw [max_eq_left h, min_eq_left (by nlinarith), mul_zero]
      · rw [max_eq_right h, min_eq_right (by nlinarith)]
        ring
    · rfl
  have hm : Continuous fun p : ℝ × ℝ => capMiddle p.1 *
      (if p.2 ≤ 383 / 16 then max 0 (2 * capShare p.1 p.2 - 1) else capShare p.1 p.2) := by
    simp only [e]
    refine Continuous.if_le ?_ continuous_capMiddle_mul_capShare continuous_snd continuous_const
      fun p hp => ?_
    · exact continuous_const.min ((continuous_const.mul continuous_capMiddle_mul_capShare).sub
        (continuous_capMiddle.comp continuous_fst))
    · rcases lt_or_ge |p.1| (3 / 80) with h | h
      · have : capShare p.1 p.2 = 1 := by simp [capShare, hp]
        rw [this, mul_one, min_eq_right (by linarith [capMiddle_nonpos p.1])]
        ring
      · simp [capMiddle_eq_zero h]
  refine (continuous_capLow.sub (continuous_const (y := (2 : ℝ)).mul hm)).congr fun p => ?_
  simp only [capHigh, Pi.sub_apply, Pi.mul_apply]
  ring

theorem capDepth_nonneg (x z : ℝ) : 0 ≤ capDepth x z :=
  mul_nonneg (capHalf_nonneg x) (le_max_left _ _)

theorem capDepth_le (x z : ℝ) : capDepth x z ≤ capHalf x := by
  refine mul_le_of_le_one_right (capHalf_nonneg x) (max_le zero_le_one (sub_le_self _ ?_))
  have h := capHalf_add_capMiddle_nonneg x
  rcases le_total z (capMiddle x) with hz | hz
  · exact le_max_of_le_left (div_nonneg (by linarith) h)
  · refine le_max_of_le_right (le_min (div_nonneg (by linarith) h) (div_nonneg ?_ ?_))
    · linarith [capMiddle_nonpos x]
    · linarith [capMiddle_nonpos x]

/-- Outside the disc nothing is pushed. -/
theorem capDepth_eq_zero {x z : ℝ} (h : (3 / 80) ^ 2 ≤ x ^ 2 + z ^ 2) : capDepth x z = 0 := by
  rcases lt_or_ge |x| (3 / 80) with hx | hx
  · have hw := sq_capHalf hx.le
    have hn := capHalf_nonneg x
    have hm := capMiddle_nonpos x
    have hlt := neg_capMiddle_lt hx
    have : capHalf x ≤ |z| := (le_abs_self _).trans (sq_le_sq.1 (by linarith))
    refine mul_eq_zero_of_right _ (max_eq_left (sub_nonpos.2 ?_))
    rcases le_abs.1 this with h' | h'
    · exact le_max_of_le_right (le_min ((one_le_div (by linarith)).2 (by linarith))
        ((one_le_div (by linarith)).2 (by linarith)))
    · exact le_max_of_le_left ((one_le_div (by linarith)).2 (by linarith))
  · exact mul_eq_zero_of_left (capHalf_eq_zero hx) _

/-- **The deepened cone on a vertical line.** -/
theorem mem_deepCone_iff (x y z : ℝ) :
    ((3 / 80 : ℝ) ^ 2 > x ^ 2 + z ^ 2 ∧ 383 / 16 - capDepth x z < y ∧ y < coneTop x z) ↔
      capCentre x y - capLow x y < z ∧ z < capCentre x y + capHigh x y := by
  rcases lt_or_ge |x| (3 / 80) with hx | hx
  swap
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · nlinarith [h.1, sq_abs x, abs_nonneg x, sq_nonneg z]
    · simp only [capCentre, capLow, capHigh, capHalf_eq_zero hx, capMiddle_eq_zero hx, zero_mul,
        mul_zero, zero_add, sub_zero, ite_self] at h
      linarith
  have hw := sq_capHalf hx.le
  have hpos := capHalf_pos hx
  have hm := capMiddle_nonpos x
  have hlt := neg_capMiddle_lt hx
  set w := capHalf x with hwdef
  set f := capMiddle x with hfdef
  have htop : y < coneTop x z → y ≤ 383 / 16 ∨ √(x ^ 2 + z ^ 2) < coneRadiusAt y := fun h => by
    refine (le_or_gt y (383 / 16)).imp id fun hy => lt_max_of_lt_right ?_
    have : y - 383 / 16 < 5 / 6 * (3 / 80 - √(x ^ 2 + z ^ 2)) := by
      simp only [coneTop] at h
      rcases lt_max_iff.1 (show y - 383 / 16 < max 0 (5 / 6 * (3 / 80 - √(x ^ 2 + z ^ 2))) by
        linarith) with h' | h'
      · linarith
      · exact h'
    linarith
  by_cases hy : y ≤ 383 / 16
  · have key : 383 / 16 - capDepth x z < y ↔
        max ((f - z) / (w + f)) (min ((z - f) / (w + f)) ((z - 3 * f) / (w - 3 * f))) <
          1 - (383 / 16 - y) / w := by
      simp only [capDepth, ← hwdef, ← hfdef]
      have hr : 0 ≤ (383 / 16 - y) / w := div_nonneg (by linarith) hpos.le
      constructor <;> intro h
      · have h' : (383 / 16 - y) / w < max 0 (1 - max ((f - z) / (w + f))
            (min ((z - f) / (w + f)) ((z - 3 * f) / (w - 3 * f)))) := by
          rw [div_lt_iff₀ hpos, mul_comm]
          linarith
        rcases lt_max_iff.1 h' with h' | h' <;> linarith
      · have h' : (383 / 16 - y) / w < max 0 (1 - max ((f - z) / (w + f))
            (min ((z - f) / (w + f)) ((z - 3 * f) / (w - 3 * f)))) :=
          lt_max_of_lt_right (by linarith)
        rw [div_lt_iff₀ hpos, mul_comm] at h'
        linarith
    simp only [capCentre, capLow, capHigh, capShare, hy, if_true, ← hwdef, ← hfdef]
    set t := 1 - (383 / 16 - y) / w with ht
    have hmax : ∀ u : ℝ, u < max 0 t ↔ u < 0 ∨ u < t := fun u => lt_max_iff
    constructor
    · rintro ⟨-, h, -⟩
      rw [key, max_lt_iff, min_lt_iff, div_lt_iff₀ (by linarith), div_lt_iff₀ (by linarith),
        div_lt_iff₀ (by linarith)] at h
      have ht0 : 0 < t := by
        by_contra ht'
        obtain ⟨h₁, h₂⟩ := h
        rcases h₂ with h₂ | h₂ <;> nlinarith [not_lt.1 ht']
      rw [max_eq_right ht0.le]
      refine ⟨by linarith [h.1], ?_⟩
      rcases h.2 with h₂ | h₂
      · nlinarith [le_max_left (0 : ℝ) (2 * t - 1)]
      · nlinarith [le_max_right (0 : ℝ) (2 * t - 1)]
    · intro h
      have ht0 : 0 < t := by
        by_contra ht'
        rw [max_eq_left (not_lt.1 ht'), mul_zero, max_eq_left (by norm_num)] at h
        linarith [h.1, h.2]
      rw [max_eq_right ht0.le] at h
      have hh : max ((f - z) / (w + f)) (min ((z - f) / (w + f)) ((z - 3 * f) / (w - 3 * f))) <
          t := by
        rw [max_lt_iff, min_lt_iff, div_lt_iff₀ (by linarith), div_lt_iff₀ (by linarith),
          div_lt_iff₀ (by linarith)]
        refine ⟨by linarith [h.1], ?_⟩
        rcases le_total (2 * t - 1) 0 with h2 | h2
        · rw [max_eq_left h2] at h
          exact .inl (by linarith [h.2])
        · rw [max_eq_right h2] at h
          exact .inr (by linarith [h.2])
      have hd := key.2 hh
      have hdisc : x ^ 2 + z ^ 2 < (3 / 80) ^ 2 := by
        by_contra hc
        rw [capDepth_eq_zero (not_lt.1 hc)] at hd
        linarith
      refine ⟨hdisc, hd, ?_⟩
      have : √(x ^ 2 + z ^ 2) < 3 / 80 := (sqrt_lt' (by norm_num)).2 hdisc
      have := le_max_right (0 : ℝ) (5 / 6 * (3 / 80 - √(x ^ 2 + z ^ 2)))
      simp only [coneTop]
      linarith
  · rw [not_le] at hy
    have hd := capDepth_nonneg x z
    have hR : coneRadiusAt y ≤ 3 / 80 := max_le (by norm_num) (by linarith)
    have hR0 : 0 ≤ coneRadiusAt y := le_max_left _ _
    have e : ∀ u : ℝ, u * (√(coneRadiusAt y ^ 2 - x ^ 2) / w) * w =
        u * √(coneRadiusAt y ^ 2 - x ^ 2) := fun u => by field_simp
    have hz : |z| < √(coneRadiusAt y ^ 2 - x ^ 2) ↔ √(x ^ 2 + z ^ 2) < coneRadiusAt y := by
      rw [lt_sqrt (abs_nonneg z), sqrt_lt (by positivity) hR0, sq_abs]
      constructor <;> intro <;> linarith
    simp only [capCentre, capLow, capHigh, capShare, not_le.2 hy, if_false, ← hwdef, ← hfdef]
    set s := √(coneRadiusAt y ^ 2 - x ^ 2) with hs
    have e₁ : f * (s / w) - (w + f) * (s / w) = -s := by field_simp; ring
    have e₂ : f * (s / w) + ((w + f) * (s / w) - 2 * f * (s / w)) = s := by field_simp; ring
    rw [e₁, e₂, ← abs_lt]
    refine ⟨fun h => hz.2 ((htop h.2.2).resolve_left (not_le.2 hy)), fun h => ?_⟩
    have hr := hz.1 h
    have hdisc : x ^ 2 + z ^ 2 < (3 / 80) ^ 2 :=
      (sqrt_lt' (by norm_num)).1 (hr.trans_le hR)
    refine ⟨hdisc, by linarith, ?_⟩
    rcases lt_max_iff.1 (hr : √(x ^ 2 + z ^ 2) < max 0 (3 / 80 - 6 / 5 * (y - 383 / 16)))
      with h' | h'
    · linarith [sqrt_nonneg (x ^ 2 + z ^ 2)]
    · have := le_max_right (0 : ℝ) (5 / 6 * (3 / 80 - √(x ^ 2 + z ^ 2)))
      simp only [coneTop]
      linarith

/-- The depth depends continuously on the point of the disc. -/
@[fun_prop]
theorem continuous_capDepth : Continuous fun p : ℝ × ℝ => capDepth p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  rcases lt_or_ge |a.1| (3 / 80) with h | h
  · have h1 : capHalf a.1 + capMiddle a.1 ≠ 0 := by linarith [neg_capMiddle_lt h]
    have h2 : capHalf a.1 - 3 * capMiddle a.1 ≠ 0 := by
      linarith [capMiddle_nonpos a.1, capHalf_pos h]
    unfold capDepth
    fun_prop (disch := assumption)
  · exact continuousAt_mul_of_bounded (continuous_capHalf.comp continuous_fst).continuousAt
      (capHalf_eq_zero h) fun p => by
        have h0 := le_max_left (0 : ℝ) (1 - max ((capMiddle p.1 - p.2) / (capHalf p.1 + capMiddle p.1))
          (min ((p.2 - capMiddle p.1) / (capHalf p.1 + capMiddle p.1))
            ((p.2 - 3 * capMiddle p.1) / (capHalf p.1 - 3 * capMiddle p.1))))
        rw [abs_of_nonneg h0]
        refine max_le zero_le_one (sub_le_self _ ?_)
        have hn := capHalf_add_capMiddle_nonneg p.1
        have hm := capMiddle_nonpos p.1
        rcases le_total p.2 (capMiddle p.1) with hz | hz
        · exact le_max_of_le_left (div_nonneg (by linarith) hn)
        · exact le_max_of_le_right (le_min (div_nonneg (by linarith) hn)
            (div_nonneg (by linarith) (by linarith)))

end Canon.CraneYetter

end
