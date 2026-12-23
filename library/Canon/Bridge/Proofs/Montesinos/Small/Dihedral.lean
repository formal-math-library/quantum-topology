/-
The shadow cochain of the reflections of a regular polygon with an odd number of sides.
-/
import Canon.Bridge.Proofs.Montesinos.Colouring
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The dihedral shadow cochain

For odd `n` the dihedral group acts on `ℤ/n` and each reflection fixes one point.  With `s` the
centred lift to `ℤ` the carry `(s(b - a) + s(c - b) - s(c - a))/n` is an alternating 2-cocycle
equivariant for the action, and `∑ ± carry(three points) · (fourth point)` is a closed alternating
invariant 3-cochain with values in `ℤ/n`.

## Main definitions

* `Montesinos.Dihedral.carry`, `Montesinos.Dihedral.mulAction`, `Montesinos.Dihedral.reflections`, `Montesinos.Dihedral.shadow`
-/

namespace Montesinos.Dihedral

open DihedralGroup (r sr)

variable {n : ℕ}

/-- The carry of the centred lifts of three points. -/
def carry (a b c : ZMod n) : ℤ :=
  ((b - a).valMinAbs + (c - b).valMinAbs - (c - a).valMinAbs) / n

/-- The carry times `n` is the defect of the centred lift. -/
theorem mul_carry (a b c : ZMod n) :
    (n : ℤ) * carry a b c = (b - a).valMinAbs + (c - b).valMinAbs - (c - a).valMinAbs := by
  refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 ?_)
  push_cast [ZMod.coe_valMinAbs]
  ring

/-- The centred lift is odd for odd `n`. -/
theorem valMinAbs_neg (hn : Odd n) (x : ZMod n) : (-x).valMinAbs = -x.valMinAbs :=
  ZMod.valMinAbs_neg_of_ne_half fun h => Nat.not_even_iff_odd.2 hn ⟨x.val, by omega⟩

/-- The centred lift of a difference changes sign with the order. -/
theorem valMinAbs_sub (hn : Odd n) (a b : ZMod n) : (a - b).valMinAbs = -(b - a).valMinAbs := by
  rw [← neg_sub b a, valMinAbs_neg hn]

/-- The carry is a cocycle. -/
theorem carry_cocycle [NeZero n] (a b c d : ZMod n) :
    carry b c d - carry a c d + carry a b d - carry a b c = 0 := by
  refine (mul_eq_zero.1 (show (n : ℤ) *
    (carry b c d - carry a c d + carry a b d - carry a b c) = 0 from ?_)).resolve_left
      (Int.natCast_ne_zero.2 (NeZero.ne n))
  linear_combination mul_carry b c d - mul_carry a c d + mul_carry a b d - mul_carry a b c

/-- The carry changes sign with the first two points. -/
theorem carry_swap_first [NeZero n] (hn : Odd n) (a b c : ZMod n) :
    carry b a c = -carry a b c := by
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne n)) ?_
  rw [mul_neg, mul_carry, mul_carry, valMinAbs_sub hn a b]
  ring

/-- The carry changes sign with the last two points. -/
theorem carry_swap_last [NeZero n] (hn : Odd n) (a b c : ZMod n) :
    carry a c b = -carry a b c := by
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne n)) ?_
  rw [mul_neg, mul_carry, mul_carry, valMinAbs_sub hn b c]
  ring

/-- The action of the dihedral group: rotations translate and reflections negate first. -/
def act : DihedralGroup n → ZMod n → ZMod n
  | r i, x => x + i
  | sr i, x => -x - i

/-- The dihedral group acts on the integers modulo `n`. -/
@[reducible] def mulAction (n : ℕ) : MulAction (DihedralGroup n) (ZMod n) where
  smul := act
  one_smul x := add_zero x
  mul_smul g h x := by
    cases g <;> cases h <;> (show act _ x = act _ (act _ x)) <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, act] <;> ring

attribute [local instance] mulAction

/-- A rotation translates. -/
theorem r_smul (i x : ZMod n) : r i • x = x + i :=
  rfl

/-- A reflection negates and translates. -/
theorem sr_smul (i x : ZMod n) : sr i • x = -x - i :=
  rfl

/-- The carry changes by the sign of an element. -/
theorem exists_sign_carry_smul [NeZero n] (hn : Odd n) (g : DihedralGroup n) :
    ∃ ε : ℤ, ε * ε = 1 ∧ ∃ t : ZMod n, (∀ x : ZMod n, g • x = (ε : ZMod n) * x + t) ∧
      ∀ a b c : ZMod n, carry (g • a) (g • b) (g • c) = ε * carry a b c := by
  cases g with
  | r i =>
    refine ⟨1, one_mul 1, i, fun x => by rw [r_smul]; push_cast; ring, fun a b c => ?_⟩
    simp only [r_smul, carry, add_sub_add_right_eq_sub, one_mul]
  | sr i =>
    refine ⟨-1, by norm_num, -i, fun x => by rw [sr_smul]; push_cast; ring, fun a b c => ?_⟩
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne n)) ?_
    rw [mul_carry, mul_left_comm, mul_carry, sr_smul, sr_smul, sr_smul]
    simp only [sub_sub_sub_cancel_right, neg_sub_neg]
    rw [valMinAbs_sub hn a b, valMinAbs_sub hn b c, valMinAbs_sub hn a c]
    ring

/-- The class of the reflections. -/
def reflections (n : ℕ) : Canon.InvolutionClass (DihedralGroup n) where
  carrier := Set.range sr
  mul_self := by rintro _ ⟨i, rfl⟩; exact DihedralGroup.sr_mul_self i
  ne_one := by
    rintro _ ⟨i, rfl⟩ h
    rw [DihedralGroup.one_def] at h
    cases h
  conj_mem := by
    rintro _ ⟨i, rfl⟩ (j | j)
    · exact ⟨i - j - j, by simp [sub_eq_add_neg, add_assoc]⟩
    · exact ⟨j + j - i, by simp [sub_eq_add_neg, add_assoc]⟩

/-- The fixed point of a reflection. -/
def fixedPoint : DihedralGroup n → ZMod n
  | r _ => 0
  | sr i => -i * (((n + 1) / 2 : ℕ) : ZMod n)

/-- Twice half is one. -/
theorem two_mul_half (hn : Odd n) : (2 : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have h := ZMod.natCast_self (2 * k + 1)
  push_cast at h ⊢
  linear_combination h

/-- A reflection fixes its point and no other. -/
theorem sr_smul_eq_iff (hn : Odd n) (i x : ZMod n) :
    sr i • x = x ↔ x = fixedPoint (sr i) := by
  have h2 := two_mul_half hn
  rw [sr_smul, fixedPoint]
  constructor <;> intro h
  · linear_combination (-x) * h2 - (((n + 1) / 2 : ℕ) : ZMod n) * h
  · rw [h]
    linear_combination i * h2

/-- The cochain: the alternating sum of the carries of three points times the fourth. -/
def cochain (a b c d : ZMod n) : ZMod n :=
  carry b c d * a - carry a c d * b + carry a b d * c - carry a b c * d

variable [NeZero n]

/-- The cochain changes sign with the first two points. -/
theorem cochain_swap_first (hn : Odd n) (a b c d : ZMod n) :
    cochain b a c d = -cochain a b c d := by
  rw [cochain, cochain, carry_swap_first hn a b d, carry_swap_first hn a b c]
  push_cast
  ring

/-- The cochain changes sign with the middle points. -/
theorem cochain_swap_middle (hn : Odd n) (a b c d : ZMod n) :
    cochain a c b d = -cochain a b c d := by
  rw [cochain, cochain, carry_swap_first hn b c d, carry_swap_last hn a b c]
  push_cast
  ring

/-- The cochain changes sign with the last two points. -/
theorem cochain_swap_last (hn : Odd n) (a b c d : ZMod n) :
    cochain a b d c = -cochain a b c d := by
  rw [cochain, cochain, carry_swap_last hn b c d, carry_swap_last hn a c d]
  push_cast
  ring

/-- A cochain with a repeated first point vanishes. -/
theorem cochain_self_first (hn : Odd n) (a c d : ZMod n) : cochain a a c d = 0 := by
  have h := cochain_swap_first hn a a c d
  linear_combination (((n + 1) / 2 : ℕ) : ZMod n) * h -
    cochain a a c d * two_mul_half hn

/-- A cochain with a repeated last point vanishes. -/
theorem cochain_self_last (hn : Odd n) (a b c : ZMod n) : cochain a b c c = 0 := by
  have h := cochain_swap_last hn a b c c
  linear_combination (((n + 1) / 2 : ℕ) : ZMod n) * h - cochain a b c c * two_mul_half hn

/-- **The shadow cochain** of the reflections of the `n`-gon, `n` odd. -/
def shadow (hn : Odd n) : Canon.ShadowCocycle (reflections n) (ZMod n) (ZMod n) where
  cochain := cochain
  closed a b c d e := by
    have k : ∀ u v w x : ZMod n, ((carry v w x : ℤ) : ZMod n) - carry u w x + carry u v x -
        carry u v w = 0 := fun u v w x => by
      have := congrArg (fun z : ℤ => (z : ZMod n)) (carry_cocycle u v w x)
      simpa using this
    simp only [cochain]
    linear_combination (-a) * k b c d e + b * k a c d e - c * k a b d e + d * k a b c e -
      e * k a b c d
  invariant g a b c d := by
    obtain ⟨ε, hε, t, hg, hc⟩ := exists_sign_carry_smul hn g
    have hε' : ((ε : ℤ) : ZMod n) * ε = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod n)) hε
      simpa using this
    have k := congrArg (fun z : ℤ => (z : ZMod n)) (carry_cocycle a b c d)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_zero] at k
    simp only [cochain, hc, Int.cast_mul]
    simp only [hg]
    linear_combination (carry b c d * a - carry a c d * b + carry a b d * c -
      carry a b c * d) * hε' + (ε : ZMod n) * t * k
  degenerate a b u := cochain_self_last hn a b u
  degenerate_first a c d := cochain_self_first hn a c d
  swap_first a b c d := by rw [cochain_swap_first hn a b c d]; ring
  swap_middle a b c d := by rw [cochain_swap_middle hn a b c d]; ring
  swap_last a b c d := by rw [cochain_swap_last hn a b c d]; ring
  base := 0
  axisPoint := fixedPoint
  axisPoint_conj := by
    rintro _ ⟨i, rfl⟩ g
    obtain ⟨j, hj⟩ := (reflections n).conj_mem _ ⟨i, rfl⟩ g
    rw [← hj]
    refine ((sr_smul_eq_iff hn j _).1 ?_).symm
    rw [hj, mul_smul, mul_smul, inv_smul_smul, (sr_smul_eq_iff hn i _).2 rfl]

end Montesinos.Dihedral
