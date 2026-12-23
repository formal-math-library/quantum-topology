import Canon.CyclicExpansion.Proofs.Existence.ColourRule
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Parameters for two strands, two turns and a crossing

The two turns `4 x ^ 2 = saddleProfile y` are the curves `u ↦ (turnAbscissa u, ± turnHeight u)`;
the abscissa is `u` near the middle and `± 1 / 2` from `|u| = 2 / 5` on, and the height increases
with `|u|`. The same abscissa, read as a function of the ordinate, gives two lines crossing at the
origin which follow the strands away from it, and `turnWidth`, `modelHeight` are the parameters of
the two smoothings of this crossing, at the scale `1 / 8`.

## Main results

* `Canon.Saddle.sq_turnAbscissa`: the turns lie on the level set.
* `Canon.Saddle.monotoneOn_turnHeight`, `Canon.Saddle.mul_le_turnHeight_sub`: the height increases.
* `Canon.Saddle.turnPair_eq`: the parameters fill the level set.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon.Saddle

open Skein (bend)

/-- A smooth step from `0` at `l` to `1` at `h`. -/
def ramp (l h u : ℝ) : ℝ := smoothTransition ((u - l) / (h - l))

/-- The step at both signs, an even function. -/
def sideStep (l h u : ℝ) : ℝ := ramp l h u + ramp l h (-u)

/-- The step with the sign of the variable, an odd function. -/
def signStep (l h u : ℝ) : ℝ := ramp l h u - ramp l h (-u)

theorem contDiff_ramp (l h : ℝ) : ContDiff ℝ ∞ (ramp l h) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem contDiff_sideStep (l h : ℝ) : ContDiff ℝ ∞ (sideStep l h) :=
  (contDiff_ramp l h).add ((contDiff_ramp l h).comp contDiff_neg)

theorem contDiff_signStep (l h : ℝ) : ContDiff ℝ ∞ (signStep l h) :=
  (contDiff_ramp l h).sub ((contDiff_ramp l h).comp contDiff_neg)

theorem ramp_nonneg (l h u : ℝ) : 0 ≤ ramp l h u := smoothTransition.nonneg _

theorem ramp_le_one (l h u : ℝ) : ramp l h u ≤ 1 := smoothTransition.le_one _

variable {l h u v : ℝ}

theorem ramp_eq_zero (hlh : l < h) (hu : u ≤ l) : ramp l h u = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_eq_one (hlh : l < h) (hu : h ≤ u) : ramp l h u = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem ramp_pos (hlh : l < h) (hu : l < u) : 0 < ramp l h u :=
  smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))

theorem monotone_ramp (hlh : l < h) : Monotone (ramp l h) := fun a b hab =>
  smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem sideStep_neg (l h u : ℝ) : sideStep l h (-u) = sideStep l h u := by
  rw [sideStep, sideStep, neg_neg, add_comm]

theorem signStep_neg (l h u : ℝ) : signStep l h (-u) = -signStep l h u := by
  rw [signStep, signStep, neg_neg, neg_sub]

theorem sideStep_of_nonneg (hl : 0 ≤ l) (hlh : l < h) (hu : 0 ≤ u) :
    sideStep l h u = ramp l h u := by
  rw [sideStep, ramp_eq_zero hlh (show -u ≤ l by linarith), add_zero]

theorem signStep_of_nonneg (hl : 0 ≤ l) (hlh : l < h) (hu : 0 ≤ u) :
    signStep l h u = ramp l h u := by
  rw [signStep, ramp_eq_zero hlh (show -u ≤ l by linarith), sub_zero]

theorem sideStep_eq_zero (hlh : l < h) (hu : |u| ≤ l) : sideStep l h u = 0 := by
  rw [sideStep, ramp_eq_zero hlh ((le_abs_self u).trans hu),
    ramp_eq_zero hlh ((neg_le_abs u).trans hu), add_zero]

theorem sideStep_eq_one (hl : 0 ≤ l) (hlh : l < h) (hu : h ≤ |u|) : sideStep l h u = 1 := by
  rcases le_total 0 u with h0 | h0
  · rw [sideStep_of_nonneg hl hlh h0, ramp_eq_one hlh (by rwa [abs_of_nonneg h0] at hu)]
  · rw [← sideStep_neg, sideStep_of_nonneg hl hlh (by linarith),
      ramp_eq_one hlh (by rwa [abs_of_nonpos h0] at hu)]

theorem sideStep_mem_Icc (hl : 0 ≤ l) (hlh : l < h) (u : ℝ) : sideStep l h u ∈ Icc (0 : ℝ) 1 := by
  rcases le_total 0 u with h0 | h0
  · rw [sideStep_of_nonneg hl hlh h0]; exact ⟨ramp_nonneg .., ramp_le_one ..⟩
  · rw [← sideStep_neg, sideStep_of_nonneg hl hlh (by linarith)]
    exact ⟨ramp_nonneg .., ramp_le_one ..⟩

/-- The point at which the smooth transition takes the value `q`. -/
def inverseTransition (q : ℝ) : ℝ :=
  2 / (log (1 / q - 1) + 2 + √(log (1 / q - 1) ^ 2 + 4))

theorem inverseTransition_den_pos (L : ℝ) : 0 < L + 2 + √(L ^ 2 + 4) := by
  have h := sq_sqrt (show (0 : ℝ) ≤ L ^ 2 + 4 by positivity)
  nlinarith [sqrt_nonneg (L ^ 2 + 4)]

theorem smoothTransition_inverseTransition {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    inverseTransition q ∈ Ioo (0 : ℝ) 1 ∧ smoothTransition (inverseTransition q) = q := by
  have hp : 0 < 1 / q - 1 := by rw [sub_pos, lt_div_iff₀ hq]; linarith
  set L := log (1 / q - 1) with hL
  have hs := sq_sqrt (show (0 : ℝ) ≤ L ^ 2 + 4 by positivity)
  have hd := inverseTransition_den_pos L
  set X := inverseTransition q with hX
  have hXd : X * (L + 2 + √(L ^ 2 + 4)) = 2 := div_mul_cancel₀ _ hd.ne'
  have hX0 : 0 < X := div_pos two_pos hd
  have hX1 : X < 1 := by
    rw [hX, inverseTransition, div_lt_one hd]
    nlinarith [sqrt_nonneg (L ^ 2 + 4)]
  refine ⟨⟨hX0, hX1⟩, ?_⟩
  have hquad : L * (X * (1 - X)) = 1 - 2 * X := by
    have hS : √(L ^ 2 + 4) * X = 2 - X * (L + 2) := by linear_combination hXd
    have h2 : (L ^ 2 + 4) * X ^ 2 = (2 - X * (L + 2)) ^ 2 := by
      rw [← hS, mul_pow, hs]
    linear_combination h2 / 4
  have hLX : L = X⁻¹ - (1 - X)⁻¹ := by
    have : (1 : ℝ) - X ≠ 0 := by linarith
    field_simp
    linear_combination hquad
  have hexp : exp (-(1 - X)⁻¹) = exp (-X⁻¹) * (1 / q - 1) := by
    rw [← exp_log hp, ← hL, ← exp_add]
    congr 1
    rw [hLX]
    ring
  rw [smoothTransition, expNegInvGlue, expNegInvGlue, if_neg hX0.not_ge,
    if_neg (show ¬(1 - X ≤ 0) by linarith), hexp]
  have := exp_pos (-X⁻¹)
  field_simp
  ring

theorem monotoneOn_inverseTransition : MonotoneOn inverseTransition (Ioo 0 1) := by
  intro a ha b hb hab
  by_contra h
  have h' := smoothTransition.monotone (not_le.1 h).le
  rw [(smoothTransition_inverseTransition ha.1 ha.2).2,
    (smoothTransition_inverseTransition hb.1 hb.2).2] at h'
  exact h (by rw [le_antisymm hab h'])

theorem half_le_inverseTransition {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    1 / 2 ≤ inverseTransition q := by
  by_contra h
  have := smoothTransition_lt_half (not_le.1 h)
  rw [(smoothTransition_inverseTransition (by linarith) hq1).2] at this
  linarith

theorem contDiffAt_inverseTransition {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ContDiffAt ℝ ∞ inverseTransition q := by
  have hp : 0 < 1 / q - 1 := by rw [sub_pos, lt_div_iff₀ hq]; linarith
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ => log (1 / y - 1)) q :=
    ((contDiffAt_const.div contDiffAt_id hq.ne').sub contDiffAt_const).log hp.ne'
  exact contDiffAt_const.div ((hl.add contDiffAt_const).add
    (((hl.pow 2).add contDiffAt_const).sqrt (by positivity)))
    (inverseTransition_den_pos _).ne'

/-- The square of the parameter, held below `1 / 4`. -/
def clampSq (u : ℝ) : ℝ :=
  (1 - sideStep (2 / 5) (9 / 20) u) * u ^ 2 + sideStep (2 / 5) (9 / 20) u * (11 / 50)

theorem clampSq_mem (u : ℝ) : clampSq u ∈ Ico (0 : ℝ) (1 / 4) := by
  obtain ⟨h0, h1⟩ := sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 2 / 5)
    (by norm_num : (2 / 5 : ℝ) < 9 / 20) u
  rw [clampSq]
  rcases le_or_gt (9 / 20) |u| with h | h
  · rw [sideStep_eq_one (by norm_num) (by norm_num) h]
    norm_num
  · have hu : u ^ 2 < 81 / 400 := by nlinarith [sq_abs u, abs_nonneg u]
    constructor <;> nlinarith [sq_nonneg u]

theorem monotoneOn_clampSq : MonotoneOn clampSq (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  have e : ∀ x, 0 ≤ x → clampSq x = x ^ 2 + ramp (2 / 5) (9 / 20) x * (11 / 50 - x ^ 2) :=
    fun x hx => by rw [clampSq, sideStep_of_nonneg (by norm_num) (by norm_num) hx]; ring
  rw [e a ha, e b hb]
  have hr := monotone_ramp (show (2 / 5 : ℝ) < 9 / 20 by norm_num) hab
  have hb1 := ramp_le_one (2 / 5) (9 / 20) b
  have ha0 := ramp_nonneg (2 / 5) (9 / 20) a
  have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  rcases le_or_gt (9 / 20) a with h | h
  · rw [ramp_eq_one (by norm_num) h, ramp_eq_one (by norm_num) (h.trans hab)]
    linarith
  · have : 0 ≤ 11 / 50 - a ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hr) this, mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hsq)]

/-- The height over the middle: on it `saddleProfile` is four times the square. -/
def turnCore (u : ℝ) : ℝ := √(inverseTransition ((4 * clampSq u + 1) / 2) / 2)

theorem mem_Ioo_turnValue (u : ℝ) :
    (4 * clampSq u + 1) / 2 ∈ Ico (1 / 2 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := clampSq_mem u
  constructor <;> linarith

theorem turnCore_mem (u : ℝ) : turnCore u ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  obtain ⟨h0, h1⟩ := mem_Ioo_turnValue u
  have h := half_le_inverseTransition h0 h1
  have h' := (smoothTransition_inverseTransition (by linarith) h1).1.2
  exact ⟨le_sqrt_of_sq_le (by linarith), (sqrt_le_iff).2 ⟨by norm_num, by linarith⟩⟩

theorem saddleProfile_turnCore (u : ℝ) : saddleProfile (turnCore u) = 4 * clampSq u := by
  obtain ⟨h0, h1⟩ := mem_Ioo_turnValue u
  obtain ⟨hm, he⟩ := smoothTransition_inverseTransition (by linarith) h1
  rw [saddleProfile, turnCore, sq_sqrt (by linarith [hm.1]),
    show (2 : ℝ) * (inverseTransition ((4 * clampSq u + 1) / 2) / 2) =
      inverseTransition ((4 * clampSq u + 1) / 2) by ring, he]
  ring

theorem contDiff_turnCore : ContDiff ℝ ∞ turnCore := by
  have hc : ContDiff ℝ ∞ fun u => (4 * clampSq u + 1) / 2 := by
    unfold clampSq
    have := contDiff_sideStep (2 / 5) (9 / 20)
    fun_prop
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  obtain ⟨h0, h1⟩ := mem_Ioo_turnValue u
  refine (((contDiffAt_inverseTransition (by linarith) h1).comp u hc.contDiffAt).div_const
    2).sqrt ?_
  have := half_le_inverseTransition h0 h1
  simp only [Function.comp_apply]
  linarith

theorem monotoneOn_turnCore : MonotoneOn turnCore (Ici 0) := fun a ha b hb hab => by
  refine sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ two_pos.le)
  obtain ⟨ha0, ha1⟩ := mem_Ioo_turnValue a
  obtain ⟨hb0, hb1⟩ := mem_Ioo_turnValue b
  exact monotoneOn_inverseTransition ⟨by linarith, ha1⟩ ⟨by linarith, hb1⟩
    (by linarith [monotoneOn_clampSq ha hb hab])

/-- The height along a turn. -/
def turnHeight (u : ℝ) : ℝ :=
  (1 - sideStep (3 / 10) (2 / 5) u) * turnCore u + u * signStep (3 / 10) (2 / 5) u +
    9 / 20 * sideStep (3 / 10) (2 / 5) u

theorem contDiff_turnHeight : ContDiff ℝ ∞ turnHeight := by
  unfold turnHeight
  have := contDiff_sideStep (3 / 10) (2 / 5)
  have := contDiff_signStep (3 / 10) (2 / 5)
  have := contDiff_turnCore
  fun_prop

theorem turnCore_neg (u : ℝ) : turnCore (-u) = turnCore u := by
  rw [turnCore, turnCore, clampSq, clampSq, sideStep_neg, neg_sq]

theorem turnHeight_neg (u : ℝ) : turnHeight (-u) = turnHeight u := by
  rw [turnHeight, turnHeight, sideStep_neg, turnCore_neg, signStep_neg]
  ring

theorem turnHeight_abs (u : ℝ) : turnHeight |u| = turnHeight u := by
  rcases abs_choice u with e | e <;> rw [e]
  exact turnHeight_neg u

theorem turnHeight_of_nonneg (hu : 0 ≤ u) : turnHeight u =
    turnCore u + ramp (3 / 10) (2 / 5) u * (u + 9 / 20 - turnCore u) := by
  rw [turnHeight, sideStep_of_nonneg (by norm_num) (by norm_num) hu,
    signStep_of_nonneg (by norm_num) (by norm_num) hu]
  ring

theorem turnHeight_of_le (hu : |u| ≤ 3 / 10) : turnHeight u = turnCore u := by
  rw [← turnHeight_abs, turnHeight_of_nonneg (abs_nonneg u), ramp_eq_zero (by norm_num) hu,
    zero_mul, add_zero]
  rcases abs_choice u with e | e <;> rw [e]
  exact turnCore_neg u

theorem turnHeight_of_ge (hu : 2 / 5 ≤ |u|) : turnHeight u = |u| + 9 / 20 := by
  rw [← turnHeight_abs, turnHeight_of_nonneg (abs_nonneg u), ramp_eq_one (by norm_num) hu]
  ring

theorem mul_le_turnHeight_sub (hu : 3 / 10 ≤ u) (huv : u ≤ v) :
    ramp (3 / 10) (2 / 5) v * (v - u) ≤ turnHeight v - turnHeight u := by
  have hu0 : 0 ≤ u := by linarith
  rw [turnHeight_of_nonneg hu0, turnHeight_of_nonneg (hu0.trans huv)]
  have hT := monotoneOn_turnCore hu0 (hu0.trans huv : (0 : ℝ) ≤ v) huv
  have hr := monotone_ramp (show (3 / 10 : ℝ) < 2 / 5 by norm_num) huv
  have hv := ramp_le_one (3 / 10) (2 / 5) v
  have : 0 ≤ u + 9 / 20 - turnCore u := by linarith [(turnCore_mem u).2]
  nlinarith [mul_nonneg (sub_nonneg.2 hr) this, mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hT)]

theorem monotoneOn_turnHeight : MonotoneOn turnHeight (Ici 0) := by
  have low : ∀ x, 0 ≤ x → x ≤ 3 / 10 → turnHeight x = turnCore x := fun x hx hx' =>
    turnHeight_of_le (by rwa [abs_of_nonneg hx])
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  rcases le_or_gt b (3 / 10) with h | h
  · rw [low a ha (hab.trans h), low b hb h]
    exact monotoneOn_turnCore ha hb hab
  rcases le_or_gt (3 / 10) a with h' | h'
  · linarith [mul_le_turnHeight_sub h' hab,
      mul_nonneg (ramp_nonneg (3 / 10) (2 / 5) b) (sub_nonneg.2 hab)]
  · have h1 := mul_le_turnHeight_sub (le_refl (3 / 10)) h.le
    rw [low _ (by norm_num) le_rfl] at h1
    rw [low a ha h'.le]
    linarith [monotoneOn_turnCore ha (by norm_num : (0 : ℝ) ≤ 3 / 10) h'.le,
      mul_nonneg (ramp_nonneg (3 / 10) (2 / 5) b) (sub_nonneg.2 h.le)]

theorem half_le_turnHeight (u : ℝ) : 1 / 2 ≤ turnHeight u := by
  rw [← turnHeight_abs]
  refine le_trans ?_ (monotoneOn_turnHeight (le_refl (0 : ℝ)) (abs_nonneg u) (abs_nonneg u))
  rw [turnHeight_of_le (by norm_num)]
  exact (turnCore_mem 0).1

theorem turnHeight_pos (u : ℝ) : 0 < turnHeight u :=
  lt_of_lt_of_le (by norm_num) (half_le_turnHeight u)

theorem saddleProfile_mono {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : saddleProfile a ≤ saddleProfile b := by
  have := smoothTransition.monotone (mul_le_mul_of_nonneg_left h (two_pos (α := ℝ)).le)
  rw [saddleProfile, saddleProfile]
  linarith

theorem saddleProfile_turnHeight_of_le (hu : |u| ≤ 3 / 10) :
    saddleProfile (turnHeight u) = 4 * u ^ 2 := by
  rw [turnHeight_of_le hu, saddleProfile_turnCore, clampSq,
    sideStep_eq_zero (by norm_num) (hu.trans (by norm_num))]
  ring

theorem pos_saddleProfile_turnHeight (hu : u ≠ 0) : 0 < saddleProfile (turnHeight u) := by
  rcases le_or_gt |u| (3 / 10) with h | h
  · rw [saddleProfile_turnHeight_of_le h]
    positivity
  · refine lt_of_lt_of_le ?_ (saddleProfile_mono (a := turnHeight (3 / 10)) (pow_le_pow_left₀
      (turnHeight_pos _).le (turnHeight_abs u ▸ monotoneOn_turnHeight
        (by norm_num : (0 : ℝ) ≤ 3 / 10) (abs_nonneg u) h.le) 2))
    rw [saddleProfile_turnHeight_of_le (by norm_num)]
    norm_num

/-- The abscissa along a turn, and along the lines of the crossing. -/
def turnAbscissa (u : ℝ) : ℝ :=
  (1 - sideStep (1 / 10) (1 / 5) u) * u +
    signStep (1 / 10) (1 / 5) u * √(saddleProfile (turnHeight u) / 4)

theorem turnAbscissa_neg (u : ℝ) : turnAbscissa (-u) = -turnAbscissa u := by
  rw [turnAbscissa, turnAbscissa, sideStep_neg, signStep_neg, turnHeight_neg]
  ring

theorem turnAbscissa_of_nonneg (hu : 0 ≤ u) : turnAbscissa u =
    u + ramp (1 / 10) (1 / 5) u * (√(saddleProfile (turnHeight u) / 4) - u) := by
  rw [turnAbscissa, sideStep_of_nonneg (by norm_num) (by norm_num) hu,
    signStep_of_nonneg (by norm_num) (by norm_num) hu]
  ring

theorem turnAbscissa_of_le (hu : |u| ≤ 3 / 10) : turnAbscissa u = u := by
  have key : ∀ x, 0 ≤ x → x ≤ 3 / 10 → turnAbscissa x = x := fun x hx hx' => by
    rw [turnAbscissa_of_nonneg hx,
      saddleProfile_turnHeight_of_le (by rwa [abs_of_nonneg hx]), mul_div_cancel_left₀ _
        (by norm_num : (4 : ℝ) ≠ 0), sqrt_sq hx, sub_self, mul_zero, add_zero]
  rcases le_total 0 u with h | h
  · exact key u h (by rwa [abs_of_nonneg h] at hu)
  · have := key (-u) (by linarith) (by rwa [abs_of_nonpos h] at hu)
    rw [turnAbscissa_neg] at this
    linarith

theorem sq_turnAbscissa (u : ℝ) : 4 * turnAbscissa u ^ 2 = saddleProfile (turnHeight u) := by
  rcases le_or_gt |u| (3 / 10) with h | h
  · rw [turnAbscissa_of_le h, saddleProfile_turnHeight_of_le h]
  · have hne : u ≠ 0 := fun e => by norm_num [e] at h
    have hp := (pos_saddleProfile_turnHeight hne).le
    rw [turnAbscissa, sideStep_eq_one (by norm_num) (by norm_num) (by linarith)]
    have hs : signStep (1 / 10) (1 / 5) u ^ 2 = 1 := by
      rcases le_total 0 u with h0 | h0
      · rw [abs_of_nonneg h0] at h
        rw [signStep_of_nonneg (by norm_num) (by norm_num) h0,
          ramp_eq_one (by norm_num) (by linarith), one_pow]
      · rw [abs_of_nonpos h0] at h
        rw [← neg_sq, ← signStep_neg, signStep_of_nonneg (by norm_num) (by norm_num) (by linarith),
          ramp_eq_one (by norm_num) (by linarith), one_pow]
    rw [sub_self, zero_mul, zero_add, mul_pow, hs, one_mul, sq_sqrt (by linarith)]
    ring

theorem turnAbscissa_pos (hu : 0 < u) : 0 < turnAbscissa u := by
  rw [turnAbscissa_of_nonneg hu.le]
  have h := sqrt_pos.2 (div_pos (pos_saddleProfile_turnHeight hu.ne') (by norm_num : (0 : ℝ) < 4))
  have h0 := ramp_nonneg (1 / 10) (1 / 5) u
  have h1 := ramp_le_one (1 / 10) (1 / 5) u
  rcases eq_or_lt_of_le h1 with e | e
  · rw [e]; linarith
  · nlinarith [mul_nonneg h0 h.le]

theorem turnAbscissa_eq_zero_iff : turnAbscissa u = 0 ↔ u = 0 := by
  refine ⟨fun e => ?_, fun e => by rw [e]; exact turnAbscissa_of_le (by norm_num)⟩
  rcases lt_trichotomy u 0 with h | h | h
  · have := turnAbscissa_pos (neg_pos.2 h)
    rw [turnAbscissa_neg] at this
    linarith
  · exact h
  · linarith [turnAbscissa_pos h]

theorem turnAbscissa_of_ge (hu : 2 / 5 ≤ u) : turnAbscissa u = 1 / 2 := by
  have h := sq_turnAbscissa u
  rw [turnHeight_of_ge (by rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)]), saddleProfile,
    smoothTransition.one_of_one_le (by nlinarith [abs_nonneg u, le_abs_self u])] at h
  nlinarith [turnAbscissa_pos (show 0 < u by linarith)]

theorem turnAbscissa_sq_le (u : ℝ) : turnAbscissa u ^ 2 ≤ 1 / 4 := by
  have h := sq_turnAbscissa u
  rw [saddleProfile] at h
  linarith [smoothTransition.le_one (2 * turnHeight u ^ 2)]

theorem abs_turnAbscissa_le (u : ℝ) : |turnAbscissa u| ≤ 1 / 2 :=
  abs_le_of_sq_le_sq (by linarith [turnAbscissa_sq_le u]) (by norm_num)

theorem contDiff_turnAbscissa : ContDiff ℝ ∞ turnAbscissa := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  have ha : ContDiffAt ℝ ∞ (fun x => (1 - sideStep (1 / 10) (1 / 5) x) * x) u :=
    ((contDiff_const.sub (contDiff_sideStep _ _)).mul contDiff_id).contDiffAt
  rcases eq_or_ne u 0 with rfl | hu
  · refine ha.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)] with x hx
    rw [Real.ball_eq_Ioo, mem_Ioo] at hx
    rw [turnAbscissa, signStep, ramp_eq_zero (by norm_num) (by linarith),
      ramp_eq_zero (by norm_num) (by linarith), sub_zero, zero_mul, add_zero]
  · have hh : ContDiff ℝ ∞ fun x => saddleProfile (turnHeight x) / 4 := by
      unfold saddleProfile
      have := smoothTransition.contDiff (n := ⊤)
      exact ((contDiff_const.mul (smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_turnHeight.pow 2)))).sub contDiff_const).div_const 4
    exact ha.add ((contDiff_signStep _ _).contDiffAt.mul (hh.contDiffAt.sqrt
      (by have := pos_saddleProfile_turnHeight hu; positivity)))

/-- The height along an arc of the smoothing across the crossing, moved up by `9 / 20`
between `1 / 2` and `9 / 10`. -/
def modelHeight (u : ℝ) : ℝ :=
  √(u ^ 2 + bend ((8 * u) ^ 2) / 16) + 9 / 20 * sideStep (1 / 2) (9 / 10) u

/-- The distance from the axis along an arc of the other smoothing. -/
def turnWidth (y : ℝ) : ℝ := √(turnAbscissa y ^ 2 + bend ((8 * y) ^ 2) / 16)

theorem sq_add_bend_div_pos (u : ℝ) : 0 < u ^ 2 + bend ((8 * u) ^ 2) / 16 := by
  nlinarith [Skein.sq_add_bend_pos (8 * u)]

theorem modelHeight_neg (u : ℝ) : modelHeight (-u) = modelHeight u := by
  rw [modelHeight, modelHeight, sideStep_neg, neg_sq, mul_neg, neg_sq]

theorem modelHeight_pos (u : ℝ) : 0 < modelHeight u :=
  add_pos_of_pos_of_nonneg (sqrt_pos.2 (sq_add_bend_div_pos u))
    (mul_nonneg (by norm_num) (sideStep_mem_Icc (by norm_num) (by norm_num) u).1)

theorem contDiff_modelHeight : ContDiff ℝ ∞ modelHeight := by
  have hb : ContDiff ℝ ∞ fun u : ℝ => u ^ 2 + bend ((8 * u) ^ 2) / 16 :=
    (contDiff_id.pow 2).add ((Skein.contDiff_bend.comp
      ((contDiff_const.mul contDiff_id).pow 2)).div_const 16)
  exact (hb.sqrt fun u => (sq_add_bend_div_pos u).ne').add
    (contDiff_const.mul (contDiff_sideStep _ _))

theorem bend_eight_eq_zero (hu : 1 / 16 ≤ |u|) : bend ((8 * u) ^ 2) = 0 :=
  Skein.bend_eq_zero (by nlinarith [sq_abs u, abs_nonneg u])

theorem modelHeight_of_ge (hu : 1 / 16 ≤ |u|) :
    modelHeight u = |u| + 9 / 20 * sideStep (1 / 2) (9 / 10) u := by
  rw [modelHeight, bend_eight_eq_zero hu, zero_div, add_zero, sqrt_sq_eq_abs]

theorem modelHeight_lt (hu : |u| < 1 / 16) : modelHeight u < 1 / 10 := by
  rw [modelHeight, sideStep_eq_zero (by norm_num) (by linarith), mul_zero, add_zero,
    sqrt_lt' (by norm_num)]
  nlinarith [Skein.bend_le ((8 * u) ^ 2), sq_abs u, abs_nonneg u]

theorem sub_le_modelHeight_sub (hu : 0 ≤ u) (huv : u ≤ v) (hv : 1 / 10 ≤ v) :
    v - max u (1 / 10) ≤ modelHeight v - modelHeight u := by
  have hm := monotone_ramp (show (1 / 2 : ℝ) < 9 / 10 by norm_num) huv
  rw [modelHeight_of_ge (u := v) (by rw [abs_of_nonneg (hu.trans huv)]; linarith),
    abs_of_nonneg (hu.trans huv), sideStep_of_nonneg (by norm_num) (by norm_num) (hu.trans huv)]
  rcases le_or_gt (1 / 16) u with h | h
  · rw [modelHeight_of_ge (u := u) (by rwa [abs_of_nonneg hu]), abs_of_nonneg hu,
      sideStep_of_nonneg (by norm_num) (by norm_num) hu]
    linarith [le_max_left u (1 / 10)]
  · have := modelHeight_lt (u := u) (by rwa [abs_of_nonneg hu])
    linarith [le_max_right u (1 / 10), mul_nonneg (show (0 : ℝ) ≤ 9 / 20 by norm_num)
      (ramp_nonneg (1 / 2) (9 / 10) v)]

theorem sq_turnWidth (y : ℝ) : turnWidth y ^ 2 = turnAbscissa y ^ 2 + bend ((8 * y) ^ 2) / 16 :=
  sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (Skein.bend_nonneg _) (by norm_num)))

theorem turnWidth_radicand_pos (y : ℝ) : 0 < turnAbscissa y ^ 2 + bend ((8 * y) ^ 2) / 16 := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [turnAbscissa_of_le (by norm_num)]
    exact sq_add_bend_div_pos 0
  · exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero fun e => hy (turnAbscissa_eq_zero_iff.1 e))
      (div_nonneg (Skein.bend_nonneg _) (by norm_num))

theorem turnWidth_pos (y : ℝ) : 0 < turnWidth y := sqrt_pos.2 (turnWidth_radicand_pos y)

theorem contDiff_turnWidth : ContDiff ℝ ∞ turnWidth :=
  ((contDiff_turnAbscissa.pow 2).add ((Skein.contDiff_bend.comp
    ((contDiff_const.mul contDiff_id).pow 2)).div_const 16)).sqrt
    fun y => (turnWidth_radicand_pos y).ne'

/-- The parameters fill the two turns. -/
theorem turnPair_eq : turnPair = range (fun u => (turnAbscissa u, turnHeight u)) ∪
    range fun u => (turnAbscissa u, -turnHeight u) := by
  refine subset_antisymm ?_ ?_
  · rintro (p : ℝ × ℝ) (hp : 4 * p.1 ^ 2 = saddleProfile p.2)
    have h0 : turnHeight 0 ≤ |p.2| := by
      have e0 : turnHeight 0 = 1 / 2 := by
        have h := smoothTransition_inverseTransition (q := 1 / 2) (by norm_num) (by norm_num)
        have h1 : ¬(1 / 2 : ℝ) < inverseTransition (1 / 2) := fun hlt => by
          have h2 := smoothTransition_lt_half (show 1 - inverseTransition (1 / 2) < 1 / 2 by
            linarith)
          have h3 : smoothTransition (1 - inverseTransition (1 / 2)) =
              1 - smoothTransition (inverseTransition (1 / 2)) := by
            rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
              add_comm (expNegInvGlue (1 - _)), ← add_div,
              add_comm (expNegInvGlue (1 - _)), div_self (smoothTransition.pos_denom _).ne']
          rw [h3, h.2] at h2
          norm_num at h2
        rw [turnHeight_of_le (by norm_num), turnCore, clampSq,
          sideStep_eq_zero (by norm_num) (by norm_num)]
        norm_num
        rw [le_antisymm (not_lt.1 h1) (half_le_inverseTransition le_rfl (by norm_num))]
        rw [← sqrt_div (by norm_num : (0 : ℝ) ≤ 1 / 2),
          show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
      rw [e0]
      by_contra hlt
      have := smoothTransition_lt_half (x := 2 * p.2 ^ 2)
        (by nlinarith [not_le.1 hlt, sq_abs p.2, abs_nonneg p.2])
      rw [saddleProfile] at hp
      nlinarith [sq_nonneg p.1]
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ |p.2| + 1 by positivity) contDiff_turnHeight.continuous.continuousOn
      (show |p.2| ∈ Icc (turnHeight 0) (turnHeight (|p.2| + 1)) from
        ⟨h0, by
          have hpos : 0 ≤ |p.2| + 1 := by positivity
          rw [turnHeight_of_ge (by rw [abs_of_nonneg hpos]; linarith [abs_nonneg p.2]),
            abs_of_nonneg hpos]
          linarith⟩)
    have hx : p.1 ^ 2 = turnAbscissa u ^ 2 := by
      have h := sq_turnAbscissa u
      rw [hue, saddleProfile, sq_abs] at h
      rw [saddleProfile] at hp
      linarith
    obtain ⟨v, hv, hv'⟩ : ∃ v, turnAbscissa v = p.1 ∧ turnHeight v = |p.2| := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with e | e
      · exact ⟨u, e.symm, hue⟩
      · exact ⟨-u, by rw [turnAbscissa_neg, e], by rw [turnHeight_neg, hue]⟩
    rcases abs_choice p.2 with e | e
    · exact .inl ⟨v, Prod.ext hv (hv'.trans e)⟩
    · exact .inr ⟨v, Prod.ext hv (show -turnHeight v = p.2 by rw [hv', e, neg_neg])⟩
  · rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact sq_turnAbscissa u
    · change 4 * turnAbscissa u ^ 2 = saddleProfile (-turnHeight u)
      rw [sq_turnAbscissa, saddleProfile, saddleProfile, neg_sq]

end Canon.Saddle

end
