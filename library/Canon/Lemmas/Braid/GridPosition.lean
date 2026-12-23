import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.BumpSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The rectilinear closed braid of a word: levels, jogs and heights

Every braid is the product of a positive braid and the inverse of a positive braid.  The closed
braid of a word `w` whose first `NP` letters are generators and whose other letters are inverses
of generators can be drawn, seen from above, on horizontal and vertical lines only, with the
vertical parts passing over the horizontal ones, so that it is a grid presentation of its link.
This file sets up the combinatorial data of this picture; the loop of configurations itself is
built in `Canon.Lemmas.Braid.GridPositionLoop`.

In each turn around the axis a strand runs up the right-hand side of the picture while the
generators are performed (first quadrant), around a rectangle that encloses the axis, and up
the right-hand side again while the inverses of generators are performed (fourth quadrant).  The
strands are kept on vertical lines whose abscissas are powers of `2`: the strand in the slot `q`
of the epoch `k` has the inverse abscissa `2 ^ levExp w NP k a`.  In every step each strand jogs
once to the level of its new slot along a nearly horizontal part: inwards in the first `NP`
steps, where the strand that passes below another one is the one that leaves the outer slot,
outwards in the other steps, the last of which performs no crossing and brings the strands back
to their first levels.

## Main definitions

* `Braid.GridPosition.slotAt w k`: the slots of the strands after `k` letters.
* `Braid.GridPosition.invLev w NP k a`: the inverse level of the strand `a` in the epoch `k`.
* `Braid.GridPosition.jlo`, `jhi`: the angles at which the jog of a strand in a step begins and
  ends.
* `Braid.GridPosition.scale w NP a θ`: the inverse scale of the strand `a` at the angle `θ`.
* `Braid.GridPosition.ulo`, `uhi`, `row`, `col`: the horizontal parts of a strand in a turn,
  their ordinates and the abscissas of the vertical parts.
* `Braid.GridPosition.zfun`, `height`: the height of a strand.

## Main results

* `Braid.GridPosition.scale_of_le`, `scale_of_ge`, `scale_mem`: the inverse scale of a strand
  before, after and during its jog.
* `Braid.GridPosition.jhi_lt_jlo_of_slot_P`, `jhi_lt_jlo_of_slot_M`, `jhi_lt_jlo_succ`: the
  order in which the jogs take place.
* `Braid.GridPosition.zfun_lt_of_inward`, `zfun_lt_of_outward`: at a crossing the jogging strand
  is below its partner.
-/

open scoped ContDiff


namespace Braid

namespace GridPosition

variable {n : ℕ}

/-! ### Slots -/

/-- The slots of the strands after the first `k` letters of the word `w`, every strand starting
in the slot of its own number. -/
def slotAt (w : List (Fin (n - 1) × Bool)) (k : ℕ) : Fin n ≃ Fin n :=
  slotsAfter (w.take k) (Equiv.refl (Fin n))

/-- Before any letter every strand is in the slot of its number. -/
theorem slotAt_zero (w : List (Fin (n - 1) × Bool)) : slotAt w 0 = Equiv.refl (Fin n) := rfl

/-- The slots after `k + 1` letters arise from the slots after `k` letters by the transposition of
the letter number `k`. -/
theorem slotAt_succ (w : List (Fin (n - 1) × Bool)) {k : ℕ} (hk : k < w.length) :
    slotAt w (k + 1) = (slotAt w k).trans (slotSwap (w[k]).1) := by
  unfold slotAt
  rw [List.take_succ_eq_append_getElem hk, slotsAfter_append]
  rfl

/-- After the last letter the slots do not change any more. -/
theorem slotAt_of_le (w : List (Fin (n - 1) × Bool)) {k : ℕ} (hk : w.length ≤ k) :
    slotAt w k = slotAt w w.length := by
  unfold slotAt
  rw [List.take_of_length_le hk, List.take_length]

/-- The slots of the last epoch are the slots after the whole word. -/
theorem slotAt_length_add_one (w : List (Fin (n - 1) × Bool)) :
    slotAt w (w.length + 1) = slotAt w w.length :=
  slotAt_of_le w (Nat.le_succ _)

/-! ### Levels -/

/-- The exponent of the scale of the epoch `k`: the strands move inwards by a factor `4 ^ n` in
each of the first `NP` steps, outwards by the same factor in each of the next `Nw - NP` steps
and outwards by the factor `4 ^ n / 2` in the last step. -/
def epochExp (n NP Nw k : ℕ) : ℤ :=
  if k ≤ NP then 2 * ((k : ℤ) * n)
  else 2 * ((2 * (NP : ℤ) - k) * n) + if k ≤ Nw then 0 else 1

/-- An inward step raises the exponent of the epoch by `2 n`. -/
theorem epochExp_succ_of_lt {NP Nw k : ℕ} (hk : k < NP) :
    epochExp n NP Nw (k + 1) = epochExp n NP Nw k + 2 * n := by
  unfold epochExp
  rw [if_pos (by omega), if_pos (by omega)]
  push_cast
  ring

/-- An outward step that performs a letter lowers the exponent of the epoch by `2 n`. -/
theorem epochExp_succ_of_le {NP Nw k : ℕ} (hk : NP ≤ k) (hk' : k < Nw) :
    epochExp n NP Nw (k + 1) = epochExp n NP Nw k - 2 * n := by
  unfold epochExp
  rw [if_neg (by omega), if_pos (by omega)]
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · rw [if_pos le_rfl]
    push_cast
    ring
  · rw [if_neg (by omega), if_pos (by omega)]
    push_cast
    ring

/-- The last step lowers the exponent of the epoch by `2 n - 1`. -/
theorem epochExp_last {NP Nw : ℕ} (h : NP ≤ Nw) :
    epochExp n NP Nw (Nw + 1) = epochExp n NP Nw Nw - 2 * n + 1 := by
  unfold epochExp
  rw [if_neg (by omega), if_neg (by omega)]
  rcases Nat.eq_or_lt_of_le h with rfl | h'
  · rw [if_pos le_rfl]
    push_cast
    ring
  · rw [if_neg (by omega), if_pos le_rfl]
    push_cast
    ring

/-- The exponent of the first epoch is `0`. -/
theorem epochExp_zero (NP Nw : ℕ) : epochExp n NP Nw 0 = 0 := by
  simp [epochExp]

/-- The exponent of the inverse level of the strand `a` in the epoch `k`. -/
def levExp (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℤ :=
  epochExp n NP w.length k + 2 * ((slotAt w k a : ℕ) : ℤ)

/-- The inverse level of the strand `a` in the epoch `k`. -/
noncomputable def invLev (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℝ :=
  (2 : ℝ) ^ levExp w NP k a

/-- Inverse levels are positive. -/
theorem invLev_pos (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) :
    0 < invLev w NP k a := by
  unfold invLev
  positivity

/-- Powers of `2` with integer exponents increase strictly with the exponent. -/
theorem two_zpow_lt {e e' : ℤ} (h : e < e') : (2 : ℝ) ^ e < (2 : ℝ) ^ e' :=
  zpow_lt_zpow_right₀ (by norm_num) h

/-- Powers of `2` with integer exponents increase with the exponent. -/
theorem two_zpow_le {e e' : ℤ} (h : e ≤ e') : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ e' :=
  zpow_le_zpow_right₀ (by norm_num) h

/-- The exponent of an inverse level is at least the exponent of its epoch. -/
theorem levExp_lower (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) :
    epochExp n NP w.length k ≤ levExp w NP k a := by
  unfold levExp
  omega

/-- The exponent of an inverse level exceeds the exponent of its epoch by at most `2 n - 2`. -/
theorem levExp_upper (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) :
    levExp w NP k a ≤ epochExp n NP w.length k + 2 * n - 2 := by
  unfold levExp
  have := (slotAt w k a).isLt
  omega

/-- In an epoch the inner strands have the larger inverse levels. -/
theorem invLev_lt_of_slot_lt (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) {a b : Fin n}
    (h : slotAt w k a < slotAt w k b) : invLev w NP k a < invLev w NP k b := by
  apply two_zpow_lt
  unfold levExp
  have := Fin.lt_def.1 h
  omega

/-- In an inward step all new inverse levels are above all old ones. -/
theorem invLev_lt_succ (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hk : k < NP) (a b : Fin n) :
    invLev w NP k a < invLev w NP (k + 1) b := by
  apply two_zpow_lt
  have h1 := levExp_upper w NP k a
  have h2 := levExp_lower w NP (k + 1) b
  rw [epochExp_succ_of_lt hk] at h2
  omega

/-- In an outward step all new inverse levels are below all old ones. -/
theorem invLev_succ_lt (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hNP : NP ≤ w.length)
    (hk : NP ≤ k) (hk' : k ≤ w.length) (a b : Fin n) :
    invLev w NP (k + 1) a < invLev w NP k b := by
  apply two_zpow_lt
  have h1 := levExp_upper w NP (k + 1) a
  have h2 := levExp_lower w NP k b
  rcases Nat.eq_or_lt_of_le hk' with rfl | h
  · rw [epochExp_last hNP] at h1
    omega
  · rw [epochExp_succ_of_le hk h] at h1
    omega

/-- In an outward step all new level exponents are below all old ones. -/
theorem levExp_succ_lt (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hNP : NP ≤ w.length)
    (hk : NP ≤ k) (hk' : k ≤ w.length) (a b : Fin n) :
    levExp w NP (k + 1) a < levExp w NP k b := by
  have h1 := levExp_upper w NP (k + 1) a
  have h2 := levExp_lower w NP k b
  rcases Nat.eq_or_lt_of_le hk' with rfl | h
  · rw [epochExp_last hNP] at h1
    omega
  · rw [epochExp_succ_of_le hk h] at h1
    omega

/-- An outward step lowers the exponent of the epoch by at most `2 n`. -/
theorem epochExp_succ_ge {NP Nw k : ℕ} (hNP : NP ≤ Nw) (hk : NP ≤ k) (hk' : k ≤ Nw) :
    epochExp n NP Nw k - 2 * n ≤ epochExp n NP Nw (k + 1) := by
  rcases Nat.eq_or_lt_of_le hk' with rfl | h
  · rw [epochExp_last hNP]
    omega
  · rw [epochExp_succ_of_le hk h]

/-- From the epoch `NP` on, the exponent of the epoch is at most that of the epoch `NP`. -/
theorem epochExp_le {NP Nw k : ℕ} (hk : NP ≤ k) (hk' : k ≤ Nw) :
    epochExp n NP Nw k ≤ 2 * ((NP : ℤ) * n) := by
  unfold epochExp
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · rw [if_pos le_rfl]
  · rw [if_neg (by omega), if_pos hk']
    have h1 : (NP : ℤ) + 1 ≤ k := by exact_mod_cast h
    have h2 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    nlinarith

/-- The exponent of an epoch `k ≤ NP` is `2 k n`. -/
theorem epochExp_eq_of_le {NP Nw k : ℕ} (hk : k ≤ NP) :
    epochExp n NP Nw k = 2 * ((k : ℤ) * n) := by
  unfold epochExp
  rw [if_pos hk]

/-! ### The windows of the jogs -/

/-- The number of the jog of the strand `a` among the jogs of its block, in the order in which
they take place: in an inward step the strands jog in the order of decreasing new slots, in an
outward step in the order of increasing new slots. -/
def jogIdx (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℕ :=
  if k < NP then k * n + (n - 1 - (slotAt w (k + 1) a : ℕ))
  else (k - NP) * n + (slotAt w (k + 1) a : ℕ)

/-- The jogs of the inward step `k` have numbers at least `k n`. -/
theorem jogIdx_lower_P (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hk : k < NP) (a : Fin n) :
    ((k : ℤ) * n) ≤ jogIdx w NP k a := by
  unfold jogIdx
  rw [if_pos hk]
  push_cast
  omega

/-- The jogs of the inward step `k` have numbers at most `k n + n - 1`. -/
theorem jogIdx_upper_P (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hk : k < NP) (a : Fin n) :
    (jogIdx w NP k a : ℤ) ≤ (k : ℤ) * n + n - 1 := by
  unfold jogIdx
  rw [if_pos hk]
  have := (slotAt w (k + 1) a).isLt
  push_cast
  omega

/-- The jogs of the outward step `k` have numbers at least `(k - NP) n`. -/
theorem jogIdx_lower_M (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hk : NP ≤ k) (a : Fin n) :
    (((k : ℤ) - NP) * n) ≤ jogIdx w NP k a := by
  unfold jogIdx
  rw [if_neg (by omega)]
  push_cast [Nat.cast_sub hk]
  omega

/-- The jogs of the outward step `k` have numbers at most `(k - NP) n + n - 1`. -/
theorem jogIdx_upper_M (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hk : NP ≤ k) (a : Fin n) :
    (jogIdx w NP k a : ℤ) ≤ ((k : ℤ) - NP) * n + n - 1 := by
  unfold jogIdx
  rw [if_neg (by omega)]
  have := (slotAt w (k + 1) a).isLt
  push_cast [Nat.cast_sub hk]
  omega

/-- In an inward step a strand with a smaller new slot jogs later. -/
theorem jogIdx_lt_P (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hk : k < NP) {a b : Fin n}
    (h : slotAt w (k + 1) a < slotAt w (k + 1) b) :
    (jogIdx w NP k b : ℤ) + 1 ≤ jogIdx w NP k a := by
  unfold jogIdx
  rw [if_pos hk, if_pos hk]
  have h1 := Fin.lt_def.1 h
  have h2 := (slotAt w (k + 1) b).isLt
  push_cast
  omega

/-- In an outward step a strand with a smaller new slot jogs earlier. -/
theorem jogIdx_lt_M (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hk : NP ≤ k) {a b : Fin n}
    (h : slotAt w (k + 1) a < slotAt w (k + 1) b) :
    (jogIdx w NP k a : ℤ) + 1 ≤ jogIdx w NP k b := by
  unfold jogIdx
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 := Fin.lt_def.1 h
  push_cast
  omega

/-- The exponent of the row of the jog of the strand `a` in the step `k`, measured in the unit
of its block. -/
def rowExp (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℤ :=
  if k < NP then
    8 * (n : ℤ) * (jogIdx w NP k a : ℤ) -
      (8 * (n : ℤ) * ((NP : ℤ) * n) + 2 * ((NP : ℤ) * n) + 8 * n)
  else -(2 * ((NP : ℤ) * n) + 8 * n) - 8 * (n : ℤ) * (jogIdx w NP k a : ℤ)

/-- The exponent of the slope at which the jog of the strand `a` in the step `k` begins. -/
def loExp (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℤ :=
  levExp w NP k a + rowExp w NP k a

/-- The exponent of the slope at which the jog of the strand `a` in the step `k` ends. -/
def hiExp (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℤ :=
  levExp w NP (k + 1) a + rowExp w NP k a

section Exponents

variable (w : List (Fin (n - 1) × Bool)) {NP k : ℕ}

/-- In an inward step the exponent of the slope grows along a jog. -/
theorem loExp_lt_hiExp_P (hk : k < NP) (a : Fin n) : loExp w NP k a < hiExp w NP k a := by
  unfold loExp hiExp
  have h1 := levExp_upper w NP k a
  have h2 := levExp_lower w NP (k + 1) a
  rw [epochExp_succ_of_lt hk] at h2
  omega

/-- In an outward step the exponent of the slope decreases along a jog. -/
theorem hiExp_lt_loExp_M (hNP : NP ≤ w.length) (hk : NP ≤ k) (hk' : k ≤ w.length)
    (a : Fin n) : hiExp w NP k a < loExp w NP k a := by
  unfold loExp hiExp
  have := levExp_succ_lt w hNP hk hk' a a
  omega

/-- In an inward step the jog of a strand with a larger new slot ends at a smaller slope than the
slope at which the jog of a strand with a smaller new slot begins. -/
theorem hiExp_lt_loExp_of_slot_P (hk : k < NP) {a b : Fin n}
    (h : slotAt w (k + 1) a < slotAt w (k + 1) b) : hiExp w NP k b < loExp w NP k a := by
  unfold loExp hiExp rowExp
  rw [if_pos hk, if_pos hk]
  have h1 := levExp_upper w NP (k + 1) b
  have h2 := levExp_lower w NP k a
  rw [epochExp_succ_of_lt hk] at h1
  have h3 := jogIdx_lt_P w hk h
  have h4 : 8 * (n : ℤ) * (jogIdx w NP k b : ℤ) + 8 * n ≤
      8 * (n : ℤ) * (jogIdx w NP k a : ℤ) := by
    have h0 : (0 : ℤ) ≤ 8 * (n : ℤ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h0]
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  omega

/-- In an outward step the jog of a strand with a larger new slot begins at a smaller slope than the
slope at which the jog of a strand with a smaller new slot ends. -/
theorem loExp_lt_hiExp_of_slot_M (hNP : NP ≤ w.length) (hk : NP ≤ k) (hk' : k ≤ w.length)
    {a b : Fin n} (h : slotAt w (k + 1) a < slotAt w (k + 1) b) :
    loExp w NP k b < hiExp w NP k a := by
  unfold loExp hiExp rowExp
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 := levExp_upper w NP k b
  have h2 := levExp_lower w NP (k + 1) a
  have h5 := epochExp_succ_ge (n := n) hNP hk hk'
  have h3 := jogIdx_lt_M w hk h
  have h4 : 8 * (n : ℤ) * (jogIdx w NP k a : ℤ) + 8 * n ≤
      8 * (n : ℤ) * (jogIdx w NP k b : ℤ) := by
    have h0 : (0 : ℤ) ≤ 8 * (n : ℤ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h0]
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  omega

/-- The jogs of an inward step end at smaller slopes than those at which the jogs of the next inward
step begin. -/
theorem hiExp_lt_loExp_succ_P (hk : k + 1 < NP) (a b : Fin n) :
    hiExp w NP k a < loExp w NP (k + 1) b := by
  unfold loExp hiExp rowExp
  rw [if_pos (by omega), if_pos hk]
  have h1 := levExp_upper w NP (k + 1) a
  have h2 := levExp_lower w NP (k + 1) b
  have h3 := jogIdx_upper_P w (show k < NP by omega) a
  have h4 := jogIdx_lower_P w hk b
  have h0 : (0 : ℤ) ≤ 8 * (n : ℤ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h0
  have h6 := mul_le_mul_of_nonneg_left h4 h0
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  push_cast at h4 h6
  nlinarith

/-- The jogs of an outward step end at larger slopes than those at which the jogs of the next step
begin. -/
theorem loExp_succ_lt_hiExp_M (hk : NP ≤ k) (a b : Fin n) :
    loExp w NP (k + 1) b < hiExp w NP k a := by
  unfold loExp hiExp rowExp
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 := levExp_upper w NP (k + 1) b
  have h2 := levExp_lower w NP (k + 1) a
  have h3 := jogIdx_upper_M w hk a
  have h4 := jogIdx_lower_M w (show NP ≤ k + 1 by omega) b
  have h0 : (0 : ℤ) ≤ 8 * (n : ℤ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h0
  have h6 := mul_le_mul_of_nonneg_left h4 h0
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  push_cast at h4 h6
  nlinarith

/-- The jogs of the inward steps end at slopes at most `1 / 2`. -/
theorem hiExp_le_P (hk : k < NP) (a : Fin n) : hiExp w NP k a ≤ -1 := by
  unfold hiExp rowExp
  rw [if_pos hk]
  have h1 := levExp_upper w NP (k + 1) a
  rw [epochExp_eq_of_le (show k + 1 ≤ NP by omega)] at h1
  have h3 := jogIdx_upper_P w hk a
  have h0 : (0 : ℤ) ≤ 8 * (n : ℤ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h0
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  have hk1 : (k : ℤ) + 1 ≤ NP := by exact_mod_cast hk
  have hkn : ((k : ℤ) + 1) * n ≤ (NP : ℤ) * n :=
    mul_le_mul_of_nonneg_right hk1 (by positivity)
  push_cast at h1
  nlinarith

/-- The jogs of the outward steps begin at slopes at most `1 / 2`. -/
theorem loExp_le_M (hk : NP ≤ k) (hk' : k ≤ w.length) (a : Fin n) : loExp w NP k a ≤ -1 := by
  unfold loExp rowExp
  rw [if_neg (by omega)]
  have h1 := levExp_upper w NP k a
  have h2 := epochExp_le (n := n) hk hk'
  have h0 : (0 : ℤ) ≤ 8 * (n : ℤ) * (jogIdx w NP k a : ℤ) := by positivity
  have hn : (1 : ℤ) ≤ n := by
    have := a.isLt
    omega
  omega

end Exponents

/-- The angle at which the jog of the strand `a` in the step `k` begins. -/
noncomputable def jlo (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℝ :=
  if k < NP then Real.arctan ((2 : ℝ) ^ loExp w NP k a)
  else 2 * Real.pi - Real.arctan ((2 : ℝ) ^ loExp w NP k a)

/-- The angle at which the jog of the strand `a` in the step `k` ends. -/
noncomputable def jhi (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℝ :=
  if k < NP then Real.arctan ((2 : ℝ) ^ hiExp w NP k a)
  else 2 * Real.pi - Real.arctan ((2 : ℝ) ^ hiExp w NP k a)

/-- The angle of a slope that is a power of `2` is positive. -/
theorem arctan_two_zpow_pos (e : ℤ) : 0 < Real.arctan ((2 : ℝ) ^ e) :=
  Real.arctan_pos.2 (by positivity)

/-- The angle of a slope `2 ^ e` with `e ≤ -1` is at most the angle of the slope `1 / 2`. -/
theorem arctan_two_zpow_le {e : ℤ} (h : e ≤ -1) :
    Real.arctan ((2 : ℝ) ^ e) ≤ Real.arctan (1 / 2) := by
  apply Real.arctan_strictMono.monotone
  have := two_zpow_le h
  simpa using this

/-- The angle of the slope `1 / 2` is less than `π / 4`. -/
theorem arctan_half_lt : Real.arctan (1 / 2) < Real.pi / 4 := by
  rw [← Real.arctan_one]
  exact Real.arctan_strictMono (by norm_num)

/-- The angle of the slope `1 / 2` is positive. -/
theorem arctan_half_pos : 0 < Real.arctan (1 / 2) := Real.arctan_pos.2 (by norm_num)

section Windows

variable (w : List (Fin (n - 1) × Bool)) {NP k : ℕ}

/-- The angle at which a jog of an inward step begins. -/
theorem jlo_of_lt (hk : k < NP) (a : Fin n) :
    jlo w NP k a = Real.arctan ((2 : ℝ) ^ loExp w NP k a) := if_pos hk

/-- The angle at which a jog of an inward step ends. -/
theorem jhi_of_lt (hk : k < NP) (a : Fin n) :
    jhi w NP k a = Real.arctan ((2 : ℝ) ^ hiExp w NP k a) := if_pos hk

/-- The angle at which a jog of an outward step begins. -/
theorem jlo_of_le (hk : NP ≤ k) (a : Fin n) :
    jlo w NP k a = 2 * Real.pi - Real.arctan ((2 : ℝ) ^ loExp w NP k a) :=
  if_neg (by omega)

/-- The angle at which a jog of an outward step ends. -/
theorem jhi_of_le (hk : NP ≤ k) (a : Fin n) :
    jhi w NP k a = 2 * Real.pi - Real.arctan ((2 : ℝ) ^ hiExp w NP k a) :=
  if_neg (by omega)

/-- Every jog takes a positive angle. -/
theorem jlo_lt_jhi (hNP : NP ≤ w.length) (hk : k ≤ w.length) (a : Fin n) :
    jlo w NP k a < jhi w NP k a := by
  rcases lt_or_ge k NP with h | h
  · rw [jlo_of_lt w h, jhi_of_lt w h]
    exact Real.arctan_strictMono (two_zpow_lt (loExp_lt_hiExp_P w h a))
  · rw [jlo_of_le w h, jhi_of_le w h]
    have := Real.arctan_strictMono (two_zpow_lt (hiExp_lt_loExp_M w hNP h hk a))
    linarith

/-- The jogs of the inward steps take place in the first quadrant, at slopes at most `1 / 2`. -/
theorem jhi_le_of_lt (hk : k < NP) (a : Fin n) : jhi w NP k a ≤ Real.arctan (1 / 2) := by
  rw [jhi_of_lt w hk]
  exact arctan_two_zpow_le (hiExp_le_P w hk a)

/-- The jogs of the outward steps take place in the fourth quadrant, at slopes at most
`1 / 2`. -/
theorem le_jlo_of_le (hk : NP ≤ k) (hk' : k ≤ w.length) (a : Fin n) :
    2 * Real.pi - Real.arctan (1 / 2) ≤ jlo w NP k a := by
  rw [jlo_of_le w hk]
  have := arctan_two_zpow_le (loExp_le_M w hk hk' a)
  linarith

/-- Jogs begin after the beginning of the turn. -/
theorem jlo_pos (hk : k ≤ w.length) (a : Fin n) : 0 < jlo w NP k a := by
  rcases lt_or_ge k NP with h | h
  · rw [jlo_of_lt w h]
    exact arctan_two_zpow_pos _
  · have h1 := le_jlo_of_le w h hk a
    have h2 := arctan_half_lt
    have := Real.pi_pos
    linarith

/-- Jogs end before the end of the turn. -/
theorem jhi_lt_two_pi (a : Fin n) : jhi w NP k a < 2 * Real.pi := by
  rcases lt_or_ge k NP with h | h
  · have h1 := jhi_le_of_lt w h a
    have h2 := arctan_half_lt
    have := Real.pi_pos
    linarith
  · rw [jhi_of_le w h]
    have := arctan_two_zpow_pos (hiExp w NP k a)
    linarith

/-- In an inward step the strand with the larger new slot jogs first. -/
theorem jhi_lt_jlo_of_slot_P (hk : k < NP) {a b : Fin n}
    (h : slotAt w (k + 1) a < slotAt w (k + 1) b) : jhi w NP k b < jlo w NP k a := by
  rw [jlo_of_lt w hk, jhi_of_lt w hk]
  exact Real.arctan_strictMono (two_zpow_lt (hiExp_lt_loExp_of_slot_P w hk h))

/-- In an outward step the strand with the smaller new slot jogs first. -/
theorem jhi_lt_jlo_of_slot_M (hNP : NP ≤ w.length) (hk : NP ≤ k) (hk' : k ≤ w.length)
    {a b : Fin n} (h : slotAt w (k + 1) a < slotAt w (k + 1) b) :
    jhi w NP k a < jlo w NP k b := by
  rw [jlo_of_le w hk, jhi_of_le w hk]
  have := Real.arctan_strictMono (two_zpow_lt (loExp_lt_hiExp_of_slot_M w hNP hk hk' h))
  linarith

/-- All jogs of a step end before the jogs of the next step begin. -/
theorem jhi_lt_jlo_succ (hk : k + 1 ≤ w.length) (a b : Fin n) :
    jhi w NP k a < jlo w NP (k + 1) b := by
  rcases lt_or_ge (k + 1) NP with h | h
  · rw [jlo_of_lt w h, jhi_of_lt w (show k < NP by omega)]
    exact Real.arctan_strictMono (two_zpow_lt (hiExp_lt_loExp_succ_P w h a b))
  · rcases lt_or_ge k NP with h' | h'
    · have h1 := jhi_le_of_lt w h' a
      have h2 := le_jlo_of_le w h hk b
      have h3 := arctan_half_lt
      have := Real.pi_pos
      linarith
    · rw [jlo_of_le w h, jhi_of_le w h']
      have := Real.arctan_strictMono (two_zpow_lt (loExp_succ_lt_hiExp_M w h' a b))
      linarith

/-- All jogs of a step end before the jogs of every later step begin. -/
theorem jhi_lt_jlo_of_lt (hNP : NP ≤ w.length) {k' : ℕ} (hkk' : k < k') (hk' : k' ≤ w.length)
    (a b : Fin n) : jhi w NP k a < jlo w NP k' b := by
  induction k' with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hkk') with rfl | h
    · exact jhi_lt_jlo_succ w hk' a b
    · have h1 := ih h (by omega)
      have h2 := jlo_lt_jhi w hNP (show m ≤ w.length by omega) b
      have h3 := jhi_lt_jlo_succ (NP := NP) w hk' b b
      linarith

end Windows

/-- The angle at which the last jog of the step `k` ends. -/
noncomputable def tEnd (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) : ℝ :=
  ⨆ a : Fin n, jhi w NP k a

/-- Every jog of a step ends by the end of the step. -/
theorem jhi_le_tEnd (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) :
    jhi w NP k a ≤ tEnd w NP k :=
  le_ciSup (Finite.bddAbove_range _) a

/-- A step ends when the last of its jogs ends. -/
theorem exists_jhi_eq_tEnd (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) :
    ∃ b : Fin n, jhi w NP k b = tEnd w NP k :=
  haveI : Nonempty (Fin n) := ⟨a⟩
  exists_eq_ciSup_of_finite

/-- The angle at which the step `k` begins: the beginning of the turn for the first step, the end
of the previous step for the others. -/
noncomputable def tStart (w : List (Fin (n - 1) × Bool)) (NP : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => tEnd w NP k

section Steps

variable (w : List (Fin (n - 1) × Bool)) {NP k : ℕ}

/-- Every jog of a step begins after the beginning of the step. -/
theorem tStart_lt_jlo (hk : k ≤ w.length) (a : Fin n) :
    tStart w NP k < jlo w NP k a := by
  cases k with
  | zero => exact jlo_pos w hk a
  | succ m =>
    obtain ⟨b, hb⟩ := exists_jhi_eq_tEnd w NP m a
    show tEnd w NP m < _
    rw [← hb]
    exact jhi_lt_jlo_succ w hk b a

/-- Steps begin within the turn. -/
theorem tStart_nonneg (hNP : NP ≤ w.length) (hk : k ≤ w.length) (a : Fin n) :
    0 ≤ tStart w NP k := by
  cases k with
  | zero => exact le_rfl
  | succ m =>
    have h1 := jhi_le_tEnd w NP m a
    have h2 := jlo_lt_jhi w hNP (show m ≤ w.length by omega) a
    have h3 := jlo_pos (NP := NP) w (show m ≤ w.length by omega) a
    show 0 ≤ tEnd w NP m
    linarith

/-- Steps end before the end of the turn. -/
theorem tEnd_lt_two_pi (a : Fin n) : tEnd w NP k < 2 * Real.pi := by
  obtain ⟨b, hb⟩ := exists_jhi_eq_tEnd w NP k a
  rw [← hb]
  exact jhi_lt_two_pi w b

/-- From the beginning of a step on, the jogs of the earlier steps are over. -/
theorem jhi_le_of_tStart_le (hNP : NP ≤ w.length) (hk : k ≤ w.length) {θ : ℝ}
    (hθ : tStart w NP k ≤ θ) {k' : ℕ} (hk' : k' < k) (a : Fin n) : jhi w NP k' a ≤ θ := by
  cases k with
  | zero => omega
  | succ m =>
    have h0 : tEnd w NP m ≤ θ := hθ
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hk') with rfl | h
    · exact (jhi_le_tEnd w NP _ a).trans h0
    · have h1 := jhi_lt_jlo_of_lt w hNP h (show m ≤ w.length by omega) a a
      have h2 := jlo_lt_jhi w hNP (show m ≤ w.length by omega) a
      have h3 := jhi_le_tEnd w NP m a
      linarith

/-- Up to the end of a step, the jogs of the later steps have not begun. -/
theorem le_jlo_of_le_tEnd (hNP : NP ≤ w.length) {θ : ℝ} (hθ : θ ≤ tEnd w NP k) {k' : ℕ}
    (hkk' : k < k') (hk' : k' ≤ w.length) (a : Fin n) : θ ≤ jlo w NP k' a := by
  obtain ⟨b, hb⟩ := exists_jhi_eq_tEnd w NP k a
  have := jhi_lt_jlo_of_lt w hNP hkk' hk' b a
  linarith

end Steps

/-! ### The scales of the strands -/

/-- The angle inside the jog of the strand `a` in the step `k` at which the slope is `3 / 4` of
the larger of the slopes at its two ends. -/
noncomputable def jmid (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℝ :=
  if k < NP then Real.arctan (3 / 4 * (2 : ℝ) ^ hiExp w NP k a)
  else 2 * Real.pi - Real.arctan (3 / 4 * (2 : ℝ) ^ loExp w NP k a)

/-- A power of `2` with integer exponent is at most half of any larger one. -/
theorem two_zpow_le_half {e e' : ℤ} (h : e < e') : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ e' / 2 := by
  have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (e' - 1) := two_zpow_le (by omega)
  rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at h1
  simpa [div_eq_mul_inv] using h1

/-- The intermediate angle of a jog lies after its beginning. -/
theorem jlo_lt_jmid (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) :
    jlo w NP k a < jmid w NP k a := by
  unfold jmid
  rcases lt_or_ge k NP with h | h
  · rw [jlo_of_lt w h, if_pos h]
    apply Real.arctan_strictMono
    have h1 := two_zpow_le_half (loExp_lt_hiExp_P w h a)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ hiExp w NP k a := by positivity
    linarith
  · rw [jlo_of_le w h, if_neg (by omega)]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ loExp w NP k a := by positivity
    have := Real.arctan_strictMono (show 3 / 4 * (2 : ℝ) ^ loExp w NP k a <
      (2 : ℝ) ^ loExp w NP k a by linarith)
    linarith

/-- The intermediate angle of a jog lies before its end. -/
theorem jmid_lt_jhi (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hNP : NP ≤ w.length)
    (hk : k ≤ w.length) (a : Fin n) : jmid w NP k a < jhi w NP k a := by
  unfold jmid
  rcases lt_or_ge k NP with h | h
  · rw [jhi_of_lt w h, if_pos h]
    apply Real.arctan_strictMono
    have h2 : (0 : ℝ) < (2 : ℝ) ^ hiExp w NP k a := by positivity
    linarith
  · rw [jhi_of_le w h, if_neg (by omega)]
    have h1 := two_zpow_le_half (hiExp_lt_loExp_M w hNP h hk a)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ loExp w NP k a := by positivity
    have := Real.arctan_strictMono (show (2 : ℝ) ^ hiExp w NP k a <
      3 / 4 * (2 : ℝ) ^ loExp w NP k a by linarith)
    linarith

/-- The intermediate inverse level of the jog of the strand `a` in the step `k`: `4 / 3` of the
smaller of the old and the new inverse levels. -/
noncomputable def midLev (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) : ℝ :=
  4 / 3 * if k < NP then invLev w NP k a else invLev w NP (k + 1) a

/-- The first of the two smooth steps of the jog of the strand `a` in the step `k`. In an inward
step it takes the whole jog, in an outward step its beginning. -/
noncomputable def stepA (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) (θ : ℝ) :
    ℝ :=
  step (jlo w NP k a) (if k < NP then jhi w NP k a else jmid w NP k a) θ

/-- The second of the two smooth steps of the jog of the strand `a` in the step `k`. In an inward
step it takes the end of the jog, in an outward step the whole jog. -/
noncomputable def stepB (w : List (Fin (n - 1) × Bool)) (NP k : ℕ) (a : Fin n) (θ : ℝ) :
    ℝ :=
  step (if k < NP then jmid w NP k a else jlo w NP k a) (jhi w NP k a) θ

section TwoSteps

variable (w : List (Fin (n - 1) × Bool)) {NP k : ℕ}

/-- The first smooth step of a jog is nonnegative. -/
theorem stepA_nonneg (a : Fin n) (θ : ℝ) : 0 ≤ stepA w NP k a θ := step_nonneg _ _ _

/-- The first smooth step of a jog is at most `1`. -/
theorem stepA_le_one (a : Fin n) (θ : ℝ) : stepA w NP k a θ ≤ 1 := step_le_one _ _ _

/-- The second smooth step of a jog is nonnegative. -/
theorem stepB_nonneg (a : Fin n) (θ : ℝ) : 0 ≤ stepB w NP k a θ := step_nonneg _ _ _

/-- The second smooth step of a jog is at most `1`. -/
theorem stepB_le_one (a : Fin n) (θ : ℝ) : stepB w NP k a θ ≤ 1 := step_le_one _ _ _

/-- The first smooth step of a jog takes an interval of angles of positive length. -/
theorem stepA_lt (hNP : NP ≤ w.length) (hk : k ≤ w.length) (a : Fin n) :
    jlo w NP k a < if k < NP then jhi w NP k a else jmid w NP k a := by
  split_ifs
  · exact jlo_lt_jhi w hNP hk a
  · exact jlo_lt_jmid w NP k a

/-- The second smooth step of a jog takes an interval of angles of positive length. -/
theorem stepB_lt (hNP : NP ≤ w.length) (hk : k ≤ w.length) (a : Fin n) :
    (if k < NP then jmid w NP k a else jlo w NP k a) < jhi w NP k a := by
  split_ifs
  · exact jmid_lt_jhi w hNP hk a
  · exact jlo_lt_jhi w hNP hk a

/-- Before the jog its first smooth step vanishes. -/
theorem stepA_of_le (hNP : NP ≤ w.length) (hk : k ≤ w.length) (a : Fin n) {θ : ℝ}
    (h : θ ≤ jlo w NP k a) : stepA w NP k a θ = 0 :=
  step_of_le (stepA_lt w hNP hk a) h

/-- Before the jog its second smooth step vanishes. -/
theorem stepB_of_le (hNP : NP ≤ w.length) (hk : k ≤ w.length) (a : Fin n) {θ : ℝ}
    (h : θ ≤ jlo w NP k a) : stepB w NP k a θ = 0 := by
  refine step_of_le (stepB_lt w hNP hk a) ?_
  split_ifs
  · exact h.trans (jlo_lt_jmid w NP k a).le
  · exact h

/-- After the jog its first smooth step is `1`. -/
theorem stepA_of_ge (hNP : NP ≤ w.length) (hk : k ≤ w.length) (a : Fin n) {θ : ℝ}
    (h : jhi w NP k a ≤ θ) : stepA w NP k a θ = 1 := by
  refine step_of_ge (stepA_lt w hNP hk a) ?_
  split_ifs
  · exact h
  · exact (jmid_lt_jhi w hNP hk a).le.trans h

/-- After the jog its second smooth step is `1`. -/
theorem stepB_of_ge (hNP : NP ≤ w.length) (hk : k ≤ w.length) (a : Fin n) {θ : ℝ}
    (h : jhi w NP k a ≤ θ) : stepB w NP k a θ = 1 :=
  step_of_ge (stepB_lt w hNP hk a) h

/-- In an inward step the intermediate inverse level lies between the old and the new one. -/
theorem midLev_mem_P (hk : k < NP) (a : Fin n) :
    invLev w NP k a < midLev w NP k a ∧ midLev w NP k a < invLev w NP (k + 1) a := by
  unfold midLev
  rw [if_pos hk]
  have h1 := invLev_pos w NP k a
  have h2 : invLev w NP k a ≤ invLev w NP (k + 1) a / 2 := by
    apply two_zpow_le_half
    have h3 := levExp_upper w NP k a
    have h4 := levExp_lower w NP (k + 1) a
    rw [epochExp_succ_of_lt hk] at h4
    omega
  constructor <;> linarith

/-- In an outward step the intermediate inverse level lies between the new and the old one. -/
theorem midLev_mem_M (hNP : NP ≤ w.length) (hk : NP ≤ k) (hk' : k ≤ w.length) (a : Fin n) :
    invLev w NP (k + 1) a < midLev w NP k a ∧ midLev w NP k a < invLev w NP k a := by
  unfold midLev
  rw [if_neg (by omega)]
  have h1 := invLev_pos w NP (k + 1) a
  have h2 : invLev w NP (k + 1) a ≤ invLev w NP k a / 2 :=
    two_zpow_le_half (levExp_succ_lt w hNP hk hk' a a)
  constructor <;> linarith

end TwoSteps

/-- The inverse scale of the strand `a` at the angle `θ` of the first turn: the inverse level of
its epoch between two jogs, and a monotone interpolation between the old and the new inverse
levels during a jog, in two overlapping smooth steps through an intermediate level. -/
noncomputable def scale (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (θ : ℝ) : ℝ :=
  invLev w NP 0 a + ∑ k ∈ Finset.range (w.length + 1),
    ((midLev w NP k a - invLev w NP k a) * stepA w NP k a θ +
      (invLev w NP (k + 1) a - midLev w NP k a) * stepB w NP k a θ)

/-- The inverse scale of a strand is a smooth function of the angle. -/
theorem contDiff_scale (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) :
    ContDiff ℝ ∞ (scale w NP a) := by
  unfold scale stepA stepB
  exact contDiff_const.add (ContDiff.sum fun k _ =>
    (contDiff_const.mul (contDiff_step _ _)).add (contDiff_const.mul (contDiff_step _ _)))

/-- The inverse scale of a strand during the step `k`. -/
theorem scale_eq (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hNP : NP ≤ w.length)
    (hk : k ≤ w.length) (a : Fin n) {θ : ℝ} (h1 : ∀ k' < k, jhi w NP k' a ≤ θ)
    (h2 : ∀ k', k < k' → k' ≤ w.length → θ ≤ jlo w NP k' a) :
    scale w NP a θ = invLev w NP k a + (midLev w NP k a - invLev w NP k a) * stepA w NP k a θ +
      (invLev w NP (k + 1) a - midLev w NP k a) * stepB w NP k a θ := by
  unfold scale
  rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ w.length + 1 by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show k < w.length + 1 by omega)]
  have hA : ∑ k' ∈ Finset.range k, ((midLev w NP k' a - invLev w NP k' a) * stepA w NP k' a θ +
      (invLev w NP (k' + 1) a - midLev w NP k' a) * stepB w NP k' a θ) =
      invLev w NP k a - invLev w NP 0 a := by
    rw [← Finset.sum_range_sub (fun j => invLev w NP j a) k]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hk'' := Finset.mem_range.1 hk'
    rw [stepA_of_ge w hNP (by omega) a (h1 k' hk''), stepB_of_ge w hNP (by omega) a (h1 k' hk'')]
    ring
  have hB : ∑ k' ∈ Finset.Ico (k + 1) (w.length + 1),
      ((midLev w NP k' a - invLev w NP k' a) * stepA w NP k' a θ +
        (invLev w NP (k' + 1) a - midLev w NP k' a) * stepB w NP k' a θ) = 0 := by
    refine Finset.sum_eq_zero fun k' hk' => ?_
    have hk'' := Finset.mem_Ico.1 hk'
    rw [stepA_of_le w hNP (by omega) a (h2 k' (by omega) (by omega)),
      stepB_of_le w hNP (by omega) a (h2 k' (by omega) (by omega))]
    ring
  rw [hA, hB]
  ring

/-- The inverse scale of a strand during the step `k`, for the angles of the step. -/
theorem scale_eq_of_mem (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hNP : NP ≤ w.length)
    (hk : k ≤ w.length) (a : Fin n) {θ : ℝ} (h1 : tStart w NP k ≤ θ)
    (h2 : θ ≤ tEnd w NP k) :
    scale w NP a θ = invLev w NP k a + (midLev w NP k a - invLev w NP k a) * stepA w NP k a θ +
      (invLev w NP (k + 1) a - midLev w NP k a) * stepB w NP k a θ :=
  scale_eq w hNP hk a (fun _ hk' => jhi_le_of_tStart_le w hNP hk h1 hk' a)
    (fun _ hkk' hk' => le_jlo_of_le_tEnd w hNP h2 hkk' hk' a)

/-- Before its jog of the step `k` a strand is at the inverse level of the epoch `k`. -/
theorem scale_of_le (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hNP : NP ≤ w.length)
    (hk : k ≤ w.length) (a : Fin n) {θ : ℝ} (h1 : tStart w NP k ≤ θ)
    (h2 : θ ≤ jlo w NP k a) : scale w NP a θ = invLev w NP k a := by
  rw [scale_eq w hNP hk a (fun _ hk' => jhi_le_of_tStart_le w hNP hk h1 hk' a),
    stepA_of_le w hNP hk a h2, stepB_of_le w hNP hk a h2]
  · ring
  · intro k' hkk' hk'
    have h3 := jhi_lt_jlo_of_lt w hNP hkk' hk' a a
    have h4 := jlo_lt_jhi w hNP hk a
    linarith

/-- After its jog of the step `k` a strand is at the inverse level of the epoch `k + 1`. -/
theorem scale_of_ge (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hNP : NP ≤ w.length)
    (hk : k ≤ w.length) (a : Fin n) {θ : ℝ} (h1 : jhi w NP k a ≤ θ)
    (h2 : θ ≤ tEnd w NP k) : scale w NP a θ = invLev w NP (k + 1) a := by
  rw [scale_eq w hNP hk a _ (fun _ hkk' hk' => le_jlo_of_le_tEnd w hNP h2 hkk' hk' a),
    stepA_of_ge w hNP hk a h1, stepB_of_ge w hNP hk a h1]
  · ring
  · intro k' hkk'
    have h3 := jhi_lt_jlo_of_lt w hNP hkk' hk a a
    have h4 := jlo_lt_jhi w hNP hk a
    linarith

/-- During the step `k` the inverse scale of a strand lies between its inverse levels of the
epochs `k` and `k + 1`. -/
theorem scale_mem (w : List (Fin (n - 1) × Bool)) {NP k : ℕ} (hNP : NP ≤ w.length)
    (hk : k ≤ w.length) (a : Fin n) {θ : ℝ} (h1 : tStart w NP k ≤ θ)
    (h2 : θ ≤ tEnd w NP k) :
    min (invLev w NP k a) (invLev w NP (k + 1) a) ≤ scale w NP a θ ∧
      scale w NP a θ ≤ max (invLev w NP k a) (invLev w NP (k + 1) a) := by
  rw [scale_eq_of_mem w hNP hk a h1 h2]
  have hA0 := stepA_nonneg (NP := NP) (k := k) w a θ
  have hA1 := stepA_le_one (NP := NP) (k := k) w a θ
  have hB0 := stepB_nonneg (NP := NP) (k := k) w a θ
  have hB1 := stepB_le_one (NP := NP) (k := k) w a θ
  rcases lt_or_ge k NP with h | h
  · obtain ⟨m1, m2⟩ := midLev_mem_P w h a
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> nlinarith
  · obtain ⟨m1, m2⟩ := midLev_mem_M w hNP h hk a
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> nlinarith

/-! ### The horizontal parts of a strand -/

/-- The factor by which the abscissas of the outward steps are scaled. -/
noncomputable def kappa (n NP Nw : ℕ) : ℝ := (2 : ℝ) ^ epochExp n NP Nw (Nw + 1)

/-- The factor `kappa` is positive. -/
theorem kappa_pos (n NP Nw : ℕ) : 0 < kappa n NP Nw := by
  unfold kappa
  positivity

/-- The angle at which the horizontal part number `u` of the strand `a` begins: the jogs of the
inward steps, the top side and the bottom side of the closing rectangle, the jogs of the outward
steps. -/
noncomputable def ulo (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (u : ℕ) : ℝ :=
  if u < NP then jlo w NP u a
  else if u = NP then Real.pi / 4
  else if u = NP + 1 then Real.pi + Real.arctan (kappa n NP w.length)
  else jlo w NP (u - 2) a

/-- The angle at which the horizontal part number `u` of the strand `a` ends. -/
noncomputable def uhi (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (u : ℕ) : ℝ :=
  if u < NP then jhi w NP u a
  else if u = NP then 3 * Real.pi / 4
  else if u = NP + 1 then 7 * Real.pi / 4
  else jhi w NP (u - 2) a

section Parts

variable (w : List (Fin (n - 1) × Bool)) {NP : ℕ}

/-- The first `NP` horizontal parts are the jogs of the inward steps: their beginnings. -/
theorem ulo_of_lt {u : ℕ} (hu : u < NP) (a : Fin n) : ulo w NP a u = jlo w NP u a := if_pos hu

/-- The first `NP` horizontal parts are the jogs of the inward steps: their ends. -/
theorem uhi_of_lt {u : ℕ} (hu : u < NP) (a : Fin n) : uhi w NP a u = jhi w NP u a := if_pos hu

/-- The top side of the closing rectangle begins at the angle `π / 4`. -/
theorem ulo_top (a : Fin n) : ulo w NP a NP = Real.pi / 4 := by
  unfold ulo
  rw [if_neg (lt_irrefl _), if_pos rfl]

/-- The top side of the closing rectangle ends at the angle `3 π / 4`. -/
theorem uhi_top (a : Fin n) : uhi w NP a NP = 3 * Real.pi / 4 := by
  unfold uhi
  rw [if_neg (lt_irrefl _), if_pos rfl]

/-- The bottom side of the closing rectangle begins at the angle `π + arctan kappa`. -/
theorem ulo_bottom (a : Fin n) :
    ulo w NP a (NP + 1) = Real.pi + Real.arctan (kappa n NP w.length) := by
  unfold ulo
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- The bottom side of the closing rectangle ends at the angle `7 π / 4`. -/
theorem uhi_bottom (a : Fin n) : uhi w NP a (NP + 1) = 7 * Real.pi / 4 := by
  unfold uhi
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- The horizontal parts after the bottom side are the jogs of the outward steps: their beginnings.
-/
theorem ulo_of_ge {k : ℕ} (hk : NP ≤ k) (a : Fin n) : ulo w NP a (k + 2) = jlo w NP k a := by
  unfold ulo
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rfl

/-- The horizontal parts after the bottom side are the jogs of the outward steps: their ends. -/
theorem uhi_of_ge {k : ℕ} (hk : NP ≤ k) (a : Fin n) : uhi w NP a (k + 2) = jhi w NP k a := by
  unfold uhi
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rfl

/-- The angle of the slope `kappa` is positive. -/
theorem arctan_kappa_pos (n NP Nw : ℕ) : 0 < Real.arctan (kappa n NP Nw) :=
  Real.arctan_pos.2 (kappa_pos n NP Nw)

/-- Every horizontal part takes an interval of angles of positive length. -/
theorem ulo_lt_uhi (hNP : NP ≤ w.length) (a : Fin n) {u : ℕ} (hu : u < w.length + 3) :
    ulo w NP a u < uhi w NP a u := by
  have hpi := Real.pi_pos
  rcases lt_trichotomy u NP with h | rfl | h
  · rw [ulo_of_lt w h, uhi_of_lt w h]
    exact jlo_lt_jhi w hNP (by omega) a
  · rw [ulo_top, uhi_top]
    linarith
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · rw [ulo_bottom, uhi_bottom]
      have := Real.arctan_lt_pi_div_two (kappa n NP w.length)
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
      rw [ulo_of_ge w (by omega), uhi_of_ge w (by omega)]
      exact jlo_lt_jhi w hNP (by omega) a

/-- Every horizontal part ends before the next one begins. -/
theorem uhi_lt_ulo_succ (hNP : NP ≤ w.length) (a : Fin n) {u : ℕ} (hu : u + 1 < w.length + 3) :
    uhi w NP a u < ulo w NP a (u + 1) := by
  have hpi := Real.pi_pos
  have hhalf := arctan_half_lt
  rcases lt_trichotomy (u + 1) NP with h | h | h
  · rw [uhi_of_lt w (by omega), ulo_of_lt w h]
    exact jhi_lt_jlo_succ w (by omega) a a
  · subst h
    rw [uhi_of_lt w (by omega), ulo_top]
    have := jhi_le_of_lt w (show u < u + 1 by omega) a
    linarith
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · have hu' : u = NP := by omega
      subst hu'
      rw [uhi_top, ulo_bottom]
      have := arctan_kappa_pos n u w.length
      linarith
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h') with h'' | h''
      · have hu' : u = NP + 1 := by omega
        subst hu'
        rw [uhi_bottom, ulo_of_ge w le_rfl]
        have := le_jlo_of_le w (le_refl NP) hNP a
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
        rw [uhi_of_ge w (by omega), show k + 2 + 1 = (k + 1) + 2 by ring,
          ulo_of_ge w (by omega)]
        exact jhi_lt_jlo_succ w (by omega) a a

/-- The first horizontal part begins after the beginning of the turn. -/
theorem ulo_zero_pos (hNP : NP ≤ w.length) (a : Fin n) : 0 < ulo w NP a 0 := by
  rcases Nat.eq_zero_or_pos NP with rfl | h
  · rw [ulo_top]
    have := Real.pi_pos
    linarith
  · rw [ulo_of_lt w h]
    exact jlo_pos w (by omega) a

/-- The last horizontal part ends before the end of the turn. -/
theorem uhi_last_lt (a : Fin n) : uhi w NP a (w.length + 2) < 2 * Real.pi := by
  rcases le_or_gt NP w.length with h | h
  · rw [uhi_of_ge w h]
    exact jhi_lt_two_pi w a
  · unfold uhi
    have hpi := Real.pi_pos
    split_ifs
    · exact jhi_lt_two_pi w a
    · linarith
    · linarith
    · exact jhi_lt_two_pi w a

/-- There is a margin `δ` such that any two consecutive corners of a strand, the beginning and
the end of the turn included, are at least `2 * δ` apart. -/
theorem exists_margin (hNP : NP ≤ w.length) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin n, δ ≤ ulo w NP a 0 ∧
      (∀ u < w.length + 3, ulo w NP a u + 2 * δ ≤ uhi w NP a u) ∧
      (∀ u, u + 1 < w.length + 3 → uhi w NP a u + 2 * δ ≤ ulo w NP a (u + 1)) ∧
      uhi w NP a (w.length + 2) + δ ≤ 2 * Real.pi := by
  let m : Fin n × Fin (w.length + 3) → ℝ := fun p =>
    min (min (uhi w NP p.1 p.2 - ulo w NP p.1 p.2)
      (if (p.2 : ℕ) + 1 < w.length + 3 then ulo w NP p.1 (p.2 + 1) - uhi w NP p.1 p.2 else 1))
      (min (ulo w NP p.1 0) (2 * Real.pi - uhi w NP p.1 (w.length + 2)))
  have hm : ∀ p, 0 < m p := by
    intro p
    refine lt_min (lt_min (sub_pos.2 (ulo_lt_uhi w hNP p.1 p.2.isLt)) ?_)
      (lt_min (ulo_zero_pos w hNP p.1) (sub_pos.2 (uhi_last_lt w p.1)))
    split_ifs with h
    · exact sub_pos.2 (uhi_lt_ulo_succ w hNP p.1 h)
    · exact one_pos
  obtain ⟨ε, hε, hle⟩ := exists_pos_le_of_finite m hm
  refine ⟨ε / 2, by positivity, fun a => ⟨?_, fun u hu => ?_, fun u hu => ?_, ?_⟩⟩
  · have h := (hle (a, ⟨0, by omega⟩)).trans (min_le_right _ _) |>.trans (min_le_left _ _)
    linarith
  · have h := (hle (a, ⟨u, hu⟩)).trans (min_le_left _ _) |>.trans (min_le_left _ _)
    simp only at h
    linarith
  · have h := (hle (a, ⟨u, by omega⟩)).trans (min_le_left _ _) |>.trans (min_le_right _ _)
    simp only [if_pos hu] at h
    linarith
  · have h := (hle (a, ⟨0, by omega⟩)).trans (min_le_right _ _) |>.trans (min_le_right _ _)
    linarith

end Parts

/-! ### Positivity of the scales -/

/-- Every angle `θ` has a step `k` of the word such that the jogs of the strand `a` in the
earlier steps end at or before `θ` and the jogs of the later steps begin at or after `θ`. -/
theorem exists_step_index (w : List (Fin (n - 1) × Bool)) {NP : ℕ} (hNP : NP ≤ w.length)
    (a : Fin n) (θ : ℝ) :
    ∃ k ≤ w.length, (∀ k' < k, jhi w NP k' a ≤ θ) ∧
      ∀ k', k < k' → k' ≤ w.length → θ ≤ jlo w NP k' a := by
  classical
  have hex : ∃ k, θ < jhi w NP k a ∨ k = w.length := ⟨w.length, Or.inr rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inr rfl), fun k' hk' => ?_, fun k' hkk' hk' => ?_⟩
  · have := Nat.find_min hex hk'
    rw [not_or, not_lt] at this
    exact this.1
  · rcases Nat.find_spec hex with h | h
    · exact (h.trans (jhi_lt_jlo_of_lt w hNP hkk' hk' a a)).le
    · omega

/-- The inverse scale of a strand is positive at every angle. -/
theorem scale_pos (w : List (Fin (n - 1) × Bool)) {NP : ℕ} (hNP : NP ≤ w.length) (a : Fin n)
    (θ : ℝ) : 0 < scale w NP a θ := by
  obtain ⟨k, hk, h1, h2⟩ := exists_step_index w hNP a θ
  rw [scale_eq w hNP hk a h1 h2]
  have hA0 := stepA_nonneg (NP := NP) (k := k) w a θ
  have hA1 := stepA_le_one (NP := NP) (k := k) w a θ
  have hB0 := stepB_nonneg (NP := NP) (k := k) w a θ
  have hB1 := stepB_le_one (NP := NP) (k := k) w a θ
  have p0 := invLev_pos w NP k a
  have p1 := invLev_pos w NP (k + 1) a
  rcases lt_or_ge k NP with h | h
  · obtain ⟨m1, m2⟩ := midLev_mem_P w h a
    nlinarith
  · obtain ⟨m1, m2⟩ := midLev_mem_M w hNP h hk a
    nlinarith

/-- Before its first jog a strand is at its first inverse level. -/
theorem scale_of_le_first (w : List (Fin (n - 1) × Bool)) {NP : ℕ} (hNP : NP ≤ w.length)
    (a : Fin n) {θ : ℝ} (h : θ ≤ jlo w NP 0 a) : scale w NP a θ = invLev w NP 0 a := by
  rw [scale_eq w hNP (Nat.zero_le _) a (fun _ hk' => absurd hk' (Nat.not_lt_zero _)),
    stepA_of_le w hNP (Nat.zero_le _) a h, stepB_of_le w hNP (Nat.zero_le _) a h]
  · ring
  · intro k' hkk' hk'
    have h3 := jhi_lt_jlo_of_lt w hNP hkk' hk' a a
    have h4 := jlo_lt_jhi w hNP (Nat.zero_le _) a
    linarith

/-- After its last jog a strand is at its last inverse level. -/
theorem scale_of_ge_last (w : List (Fin (n - 1) × Bool)) {NP : ℕ} (hNP : NP ≤ w.length)
    (a : Fin n) {θ : ℝ} (h : jhi w NP w.length a ≤ θ) :
    scale w NP a θ = invLev w NP (w.length + 1) a := by
  rw [scale_eq w hNP le_rfl a _ (fun k' hkk' hk' => absurd hk' (by omega)),
    stepA_of_ge w hNP le_rfl a h, stepB_of_ge w hNP le_rfl a h]
  · ring
  · intro k' hkk'
    have h3 := jhi_lt_jlo_of_lt w hNP hkk' le_rfl a a
    have h4 := jlo_lt_jhi w hNP le_rfl a
    linarith

/-! ### The monodromy -/

/-- The slots of the strands after the crossings of the word `w` are the slots before them
followed by the permutation of the word. -/
theorem slotsAfter_eq_trans_strandPerm (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n) :
    slotsAfter w e = e.trans (strandPerm w) := by
  induction w generalizing e with
  | nil =>
    ext a
    simp [slotsAfter]
  | cons l w ih =>
    show slotsAfter w (e.trans (slotSwap l.1)) = _
    rw [ih]
    ext a
    simp [strandPerm, slotSwap_eq_adjSwap, Equiv.Perm.mul_apply]

/-- The strand that starts in the slot `a` ends the turn in the slot `strandPerm w a`. -/
theorem slotAt_length (w : List (Fin (n - 1) × Bool)) (a : Fin n) :
    slotAt w w.length a = strandPerm w a := by
  unfold slotAt
  rw [List.take_length, slotsAfter_eq_trans_strandPerm]
  rfl

/-- In the first epoch the strand `a` has the inverse level `4 ^ a`. -/
theorem invLev_zero (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) :
    invLev w NP 0 a = (2 : ℝ) ^ (2 * ((a : ℕ) : ℤ)) := by
  unfold invLev levExp
  rw [epochExp_zero, slotAt_zero]
  simp

/-- The last inverse level of a strand, in the unit of the outward steps, is the first inverse
level of the strand that continues it. -/
theorem invLev_last (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) :
    invLev w NP (w.length + 1) a / kappa n NP w.length = invLev w NP 0 (strandPerm w a) := by
  rw [invLev_zero]
  unfold invLev levExp kappa
  rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), slotAt_length_add_one, slotAt_length]
  congr 1
  ring

/-! ### Heights -/

/-- A margin for the corners of the strands: any two consecutive corners of a strand, the
beginning and the end of the turn included, are at least `2 * δ` apart. -/
def IsMargin (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ a : Fin n, δ ≤ ulo w NP a 0 ∧
    (∀ u < w.length + 3, ulo w NP a u + 2 * δ ≤ uhi w NP a u) ∧
    (∀ u, u + 1 < w.length + 3 → uhi w NP a u + 2 * δ ≤ ulo w NP a (u + 1)) ∧
    uhi w NP a (w.length + 2) + δ ≤ 2 * Real.pi

/-- There is a margin for the corners of the strands. -/
theorem exists_isMargin (w : List (Fin (n - 1) × Bool)) {NP : ℕ} (hNP : NP ≤ w.length) :
    ∃ δ : ℝ, IsMargin w NP δ :=
  let ⟨δ, h1, h2⟩ := exists_margin w hNP
  ⟨δ, h1, h2⟩

/-- The height of the strand `a` on the first turn: positive on its vertical parts, negative on
its horizontal parts, zero at the corners. -/
noncomputable def zfun (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (δ : ℝ) (a : Fin n)
    (θ : ℝ) : ℝ :=
  1 - 2 * bumpSum δ (ulo w NP a) (uhi w NP a) (w.length + 3) θ

section Heights

variable {w : List (Fin (n - 1) × Bool)} {NP : ℕ} {δ : ℝ}

/-- Before the turn the height function of the first turn is `1`. -/
theorem zfun_of_nonpos (hδ : IsMargin w NP δ) (a : Fin n) {θ : ℝ} (h : θ ≤ 0) :
    zfun w NP δ a θ = 1 := by
  unfold zfun
  rw [bumpSum_of_le hδ.1 (hδ.2 a).2.1 (hδ.2 a).2.2.1 (by linarith [(hδ.2 a).1])]
  ring

/-- After the turn the height function of the first turn is `1`. -/
theorem zfun_of_ge (hδ : IsMargin w NP δ) (a : Fin n) {θ : ℝ} (h : 2 * Real.pi ≤ θ) :
    zfun w NP δ a θ = 1 := by
  unfold zfun
  rw [bumpSum_of_ge hδ.1 (hδ.2 a).2.1 (hδ.2 a).2.2.1 (by
    have h1 : w.length + 3 - 1 = w.length + 2 := by omega
    rw [h1]
    linarith [(hδ.2 a).2.2.2])]
  ring

/-- The height vanishes at the beginning of every horizontal part. -/
theorem zfun_ulo (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ} (hu : u < w.length + 3) :
    zfun w NP δ a (ulo w NP a u) = 0 := by
  unfold zfun
  rw [bumpSum_lo hδ.1 (hδ.2 a).2.1 (hδ.2 a).2.2.1 hu]
  ring

/-- The height vanishes at the end of every horizontal part. -/
theorem zfun_uhi (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ} (hu : u < w.length + 3) :
    zfun w NP δ a (uhi w NP a u) = 0 := by
  unfold zfun
  rw [bumpSum_hi hδ.1 (hδ.2 a).2.1 (hδ.2 a).2.2.1 hu]
  ring

/-- The height is negative inside every horizontal part. -/
theorem zfun_neg (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ} (hu : u < w.length + 3) {θ : ℝ}
    (h1 : ulo w NP a u < θ) (h2 : θ < uhi w NP a u) : zfun w NP δ a θ < 0 := by
  unfold zfun
  have := half_lt_bumpSum hδ.1 (hδ.2 a).2.1 (hδ.2 a).2.2.1 hu h1 h2
  linarith

/-- The height is nonpositive on every horizontal part, ends included. -/
theorem zfun_nonpos (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ} (hu : u < w.length + 3)
    {θ : ℝ} (h1 : ulo w NP a u ≤ θ) (h2 : θ ≤ uhi w NP a u) : zfun w NP δ a θ ≤ 0 := by
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · exact (zfun_ulo hδ a hu).le
  · rcases eq_or_lt_of_le h2 with rfl | h2'
    · exact (zfun_uhi hδ a hu).le
    · exact (zfun_neg hδ a hu h1' h2').le

/-- The height is positive before the first horizontal part. -/
theorem zfun_pos_first (hδ : IsMargin w NP δ) (a : Fin n) {θ : ℝ} (h : θ < ulo w NP a 0) :
    0 < zfun w NP δ a θ := by
  unfold zfun
  have := bumpSum_lt_half_of_lt hδ.1 (hδ.2 a).2.1 (hδ.2 a).2.2.1 h
  linarith

/-- The height is positive between two consecutive horizontal parts. -/
theorem zfun_pos_between (hδ : IsMargin w NP δ) (a : Fin n) {u : ℕ} (hu : u + 1 < w.length + 3)
    {θ : ℝ} (h1 : uhi w NP a u < θ) (h2 : θ < ulo w NP a (u + 1)) : 0 < zfun w NP δ a θ := by
  unfold zfun
  have := bumpSum_lt_half_of_between hδ.1 (hδ.2 a).2.1 (hδ.2 a).2.2.1 hu h1 h2
  linarith

/-- The height is positive after the last horizontal part. -/
theorem zfun_pos_last (hδ : IsMargin w NP δ) (a : Fin n) {θ : ℝ}
    (h : uhi w NP a (w.length + 2) < θ) : 0 < zfun w NP δ a θ := by
  unfold zfun
  have := bumpSum_lt_half_of_gt hδ.1 (hδ.2 a).2.1 (hδ.2 a).2.2.1 (θ := θ) (by
    have h1 : w.length + 3 - 1 = w.length + 2 := by omega
    rw [h1]
    exact h)
  linarith

/-- The height of a strand on the first turn is a smooth function of the angle. -/
theorem contDiff_zfun (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (δ : ℝ) (a : Fin n) :
    ContDiff ℝ ∞ (zfun w NP δ a) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_bumpSum _ _ _ _))

end Heights

/-- The height of the strand `a` of the rectilinear closed braid of the word `w` at the angle
`θ`. -/
noncomputable def height (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (δ : ℝ) (a : Fin n)
    (θ : ℝ) : ℝ :=
  monodromyExtend (strandPerm w) (zfun w NP δ) a θ

section Height

variable {w : List (Fin (n - 1) × Bool)} {NP : ℕ} {δ : ℝ}

/-- The height of a strand is a smooth function of the angle. -/
theorem contDiff_height (hδ : IsMargin w NP δ) (a : Fin n) :
    ContDiff ℝ ∞ (height w NP δ a) :=
  contDiff_monodromyExtend (contDiff_zfun w NP δ) (fun _ => 1)
    (fun b _ hθ => zfun_of_nonpos hδ b hθ) (fun b _ hθ => zfun_of_ge hδ b hθ) a

/-- After a full turn the height of a strand is the height of the strand that continues it. -/
theorem height_add_two_pi (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (δ : ℝ) (a : Fin n)
    (θ : ℝ) :
    height w NP δ a (θ + 2 * Real.pi) = height w NP δ (strandPerm w a) θ :=
  monodromyExtend_add_two_pi _ _ _ _

/-- On the first turn the height of a strand is given by `zfun`. -/
theorem height_eq (hδ : IsMargin w NP δ) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) : height w NP δ a θ = zfun w NP δ a θ :=
  monodromyExtend_of_mem_Icc (fun b => by
    rw [zfun_of_ge hδ b le_rfl, zfun_of_nonpos hδ _ le_rfl]) a hθ

end Height

/-! ### The heights at the crossings -/

section Crossings

variable {w : List (Fin (n - 1) × Bool)} {NP : ℕ} {δ : ℝ}

/-- At a letter, the strand in the slot of the letter moves to the next slot. -/
theorem slotAt_succ_of_eq {k : ℕ} (hk : k < w.length) {x : Fin n}
    (hx : (slotAt w k x : ℕ) = (w[k]).1) : (slotAt w (k + 1) x : ℕ) = (w[k]).1 + 1 := by
  rw [slotAt_succ w hk, slotSwap_trans_val, if_pos hx]

/-- At a letter, the strand in the slot next to that of the letter moves to the slot of the letter.
-/
theorem slotAt_succ_of_eq_succ {k : ℕ} (hk : k < w.length) {y : Fin n}
    (hy : (slotAt w k y : ℕ) = (w[k]).1 + 1) : (slotAt w (k + 1) y : ℕ) = (w[k]).1 := by
  rw [slotAt_succ w hk, slotSwap_trans_val, if_neg (by omega), if_pos hy]

/-- In an inward step the strand that leaves the outer slot jogs below its partner. -/
theorem zfun_lt_of_inward (hδ : IsMargin w NP δ) {k : ℕ}
    (hk : k < w.length) (hkP : k < NP) {x y : Fin n} (hx : (slotAt w k x : ℕ) = (w[k]).1)
    (hy : (slotAt w k y : ℕ) = (w[k]).1 + 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (jlo w NP k x) (jhi w NP k x)) :
    zfun w NP δ x θ < zfun w NP δ y θ := by
  have hx' := slotAt_succ_of_eq hk hx
  have hy' := slotAt_succ_of_eq_succ hk hy
  have hlt : jhi w NP k x < jlo w NP k y :=
    jhi_lt_jlo_of_slot_P w hkP (Fin.lt_def.2 (by omega))
  have h1 : zfun w NP δ x θ ≤ 0 := by
    refine zfun_nonpos hδ x (u := k) (by omega) ?_ ?_
    · rw [ulo_of_lt w hkP]
      exact hθ.1
    · rw [uhi_of_lt w hkP]
      exact hθ.2
  have h2 : 0 < zfun w NP δ y θ := by
    cases k with
    | zero =>
      refine zfun_pos_first hδ y ?_
      rw [ulo_of_lt w hkP]
      exact hθ.2.trans_lt hlt
    | succ m =>
      refine zfun_pos_between hδ y (u := m) (by omega) ?_ ?_
      · rw [uhi_of_lt w (by omega)]
        exact (jhi_lt_jlo_succ w (by omega) y x).trans_le hθ.1
      · rw [ulo_of_lt w hkP]
        exact hθ.2.trans_lt hlt
  linarith

/-- In an outward step the strand that leaves the inner slot jogs below its partner. -/
theorem zfun_lt_of_outward (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) {k : ℕ}
    (hk : k < w.length) (hkM : NP ≤ k) {x y : Fin n} (hx : (slotAt w k x : ℕ) = (w[k]).1)
    (hy : (slotAt w k y : ℕ) = (w[k]).1 + 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (jlo w NP k y) (jhi w NP k y)) :
    zfun w NP δ y θ < zfun w NP δ x θ := by
  have hx' := slotAt_succ_of_eq hk hx
  have hy' := slotAt_succ_of_eq_succ hk hy
  have hlt : jhi w NP k y < jlo w NP k x :=
    jhi_lt_jlo_of_slot_M w hNP hkM hk.le (Fin.lt_def.2 (by omega))
  have h1 : zfun w NP δ y θ ≤ 0 := by
    refine zfun_nonpos hδ y (u := k + 2) (by omega) ?_ ?_
    · rw [ulo_of_ge w hkM]
      exact hθ.1
    · rw [uhi_of_ge w hkM]
      exact hθ.2
  have h2 : 0 < zfun w NP δ x θ := by
    refine zfun_pos_between hδ x (u := k + 1) (by omega) ?_ ?_
    · rcases Nat.eq_or_lt_of_le hkM with rfl | h
      · rw [uhi_bottom]
        have h3 := le_jlo_of_le w (le_refl NP) hNP y
        have h4 := arctan_half_lt
        have := Real.pi_pos
        linarith [hθ.1]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [uhi_of_ge w (by omega)]
        exact (jhi_lt_jlo_succ w (by omega) x y).trans_le hθ.1
    · rw [ulo_of_ge w hkM]
      exact hθ.2.trans_lt hlt
  linarith

end Crossings

/-! ### Rows and columns -/

/-- The exponent of the abscissa of the vertical part that precedes the horizontal part number
`u` of the strand `a`. -/
def colExp (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (u : ℕ) : ℤ :=
  if u ≤ NP then -levExp w NP u a
  else if u = NP + 1 then -levExp w NP NP a
  else epochExp n NP w.length (w.length + 1) - levExp w NP (u - 2) a

/-- The abscissa of the vertical part that precedes the horizontal part number `u` of the strand
`a`: a power of `2`, negative on the left side of the closing rectangle. -/
noncomputable def col (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (u : ℕ) : ℝ :=
  (if u = NP + 1 then -1 else 1) * (2 : ℝ) ^ colExp w NP a u

/-- The exponent of the ordinate of the horizontal part number `u` of the strand `a`. -/
def rowExpOf (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (u : ℕ) : ℤ :=
  if u < NP then rowExp w NP u a
  else if u = NP then -levExp w NP NP a
  else if u = NP + 1 then epochExp n NP w.length (w.length + 1) - levExp w NP NP a
  else epochExp n NP w.length (w.length + 1) + rowExp w NP (u - 2) a

/-- The ordinate of the horizontal part number `u` of the strand `a`: a power of `2`, positive
for the jogs of the inward steps and the top side of the closing rectangle, negative for its
bottom side and the jogs of the outward steps. -/
noncomputable def row (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (u : ℕ) : ℝ :=
  (if u ≤ NP then 1 else -1) * (2 : ℝ) ^ rowExpOf w NP a u

end GridPosition

end Braid
