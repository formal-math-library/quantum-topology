/-
The ball gadget of the characters which are units on the fibre.
-/
import Canon.Lemmas.CassonGordon.Gadget.BallCentre.Coords
import Canon.Lemmas.CassonGordon.Gadget.End.BallAngle
import Canon.Lemmas.CassonGordon.Gadget.End.BallGadget
import Canon.Lemmas.CassonGordon.Gadget.Gluing

/-!
# The ball gadget from three powers

For integers `p i` and `k i` with `p i * k i` congruent to one modulo `n`, not one, and with
`k 0 + k 1 + k 2 = 0`, the legs have order `|p i * k i - 1|`, weight `± p i` and the character
which sends one to `ζ = exp (2 π i / n)`.  Their ball centre carries the maps of an end over the
pretzel cover whose monodromy is `ζ` along the fibre and `ζ ^ (-k i)` round the centres.

## Main definitions and results

* `CassonGordon.BallPowers`, its `leg`, `centre`, `angle` and `endData`.
* `CassonGordon.BallPowers.exists_isCompact_cover`, `CassonGordon.BallPowers.char_intCast`.
-/

open Set Function Topology Manifold
open Knot.PretzelCover
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- Three powers for the character with value one on the fibre. -/
structure BallPowers (n : ℕ) (p : Fin 3 → ℤ) where
  /-- The powers. -/
  power : Fin 3 → ℤ
  /-- They invert the slopes modulo `n`. -/
  dvd_sub_one : ∀ i, (n : ℤ) ∣ p i * power i - 1
  /-- The orders are not zero. -/
  ne_one : ∀ i, p i * power i ≠ 1
  /-- Their sum is zero. -/
  sum_eq : power 0 + power 1 + power 2 = 0

namespace BallPowers

variable {n : ℕ} {p : Fin 3 → ℤ} (P : BallPowers n p)

/-- The order of a leg. -/
def order (i : Fin 3) : ℕ := (p i * P.power i - 1).natAbs

instance (i : Fin 3) : NeZero (P.order i) :=
  ⟨Int.natAbs_ne_zero.2 (sub_ne_zero.2 (P.ne_one i))⟩

/-- The sign of a leg. -/
def sign (i : Fin 3) : ℤˣ := if 0 ≤ p i * P.power i - 1 then 1 else -1

/-- The exponent of the angle. -/
def exponent (i : Fin 3) : ℕ := P.order i / n

/-- The order is the signed difference. -/
theorem order_eq (i : Fin 3) : (P.order i : ℤ) = (P.sign i : ℤ) * (p i * P.power i - 1) := by
  rw [order, sign]
  split_ifs with h
  · rw [Units.val_one, one_mul, Int.natAbs_of_nonneg h]
  · rw [Units.val_neg, Units.val_one, neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]

/-- The exponent times the order of the group is the order. -/
theorem exponent_mul (i : Fin 3) : P.exponent i * n = P.order i :=
  Nat.div_mul_cancel (Int.natCast_dvd.1 (P.dvd_sub_one i))

/-- A weight prime to the order. -/
theorem isUnit_weight (i : Fin 3) :
    IsUnit (((P.sign i : ℤ) * p i : ℤ) : ZMod (P.order i)) := by
  refine IsUnit.of_mul_eq_one (((P.sign i : ℤ) * P.power i : ℤ) : ZMod (P.order i)) ?_
  rw [← Int.cast_mul]
  have h : ((P.sign i : ℤ) * p i) * ((P.sign i : ℤ) * P.power i) =
      1 + (P.sign i : ℤ) * (P.order i : ℤ) := by
    rw [P.order_eq]
    rcases Int.units_eq_one_or (P.sign i) with e | e <;> rw [e] <;> push_cast <;> ring
  rw [h]
  push_cast
  rw [ZMod.natCast_self, mul_zero, add_zero]

/-- The character of a leg. -/
def char (i : Fin 3) : Multiplicative (ZMod (P.order i)) →* rootsOfUnity n ℂ :=
  MonoidHom.mk' (fun h => ⟨Circle.toUnits (ZMod.toCircle h.toAdd) ^ P.exponent i, by
      rw [_root_.mem_rootsOfUnity, ← pow_mul, P.exponent_mul, ← map_pow,
        ← AddChar.map_nsmul_eq_pow]
      simp⟩)
    fun h h' => Subtype.ext (by
      show Circle.toUnits (ZMod.toCircle (h.toAdd + h'.toAdd)) ^ P.exponent i = _
      rw [AddChar.map_add_eq_mul, map_mul, mul_pow]; rfl)

/-- The legs. -/
def leg (i : Fin 3) : Leg (rootsOfUnity n ℂ) where
  order := P.order i
  weight := (P.sign i : ℤ) * p i
  isUnit_weight := P.isUnit_weight i
  char := P.char i

/-- The value of the character. -/
theorem coe_char (i : Fin 3) (h : Multiplicative (ZMod (P.leg i).order)) :
    (((P.leg i).char h : ℂˣ) : ℂ) = (ZMod.toCircle h.toAdd : ℂ) ^ P.exponent i :=
  Units.val_pow_eq_pow_val _ (P.exponent i)

variable [NeZero n]

/-- **The value of a character** at an integer is that power of the primitive root. -/
theorem char_intCast {ζ : rootsOfUnity n ℂ}
    (hζ : BallCentre.twist ζ = Circle.exp (2 * Real.pi / n)) (i : Fin 3) (j : ℤ) :
    (P.leg i).char (Multiplicative.ofAdd ((j : ℤ) : ZMod (P.leg i).order)) = ζ ^ j := by
  refine Subtype.ext (Units.ext ?_)
  rw [P.coe_char, toAdd_ofAdd, ZMod.toCircle_intCast, Subgroup.coe_zpow,
    Units.val_zpow_eq_zpow_val, show ((ζ : ℂˣ) : ℂ) = (BallCentre.twist ζ : ℂ) from rfl, hζ,
    Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  congr 1
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have ho : ((P.leg i).order : ℂ) = (P.exponent i : ℂ) * n := by
    rw [← Nat.cast_mul, P.exponent_mul]
    rfl
  have hm : (P.exponent i : ℂ) ≠ 0 := by
    have := P.exponent_mul i
    have := NeZero.ne (P.order i)
    exact Nat.cast_ne_zero.2 fun e => by simp_all
  rw [ho]
  push_cast
  field_simp

/-- The characters are onto. -/
theorem surjective_char (i : Fin 3) : Surjective (P.leg i).char := fun g => by
  obtain ⟨ζ, hζ⟩ := BallEndData.exists_twist_eq n
  have hprim : IsPrimitiveRoot ((ζ : ℂˣ) : ℂ) n := by
    rw [show ((ζ : ℂˣ) : ℂ) = (BallCentre.twist ζ : ℂ) from rfl, hζ, Circle.coe_exp]
    convert Complex.isPrimitiveRoot_exp n (NeZero.ne n) using 2
    push_cast
    ring
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one (ξ := ((g : ℂˣ) : ℂ)) (by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n _).1 g.2, Units.val_one])
  refine ⟨Multiplicative.ofAdd (((j : ℤ)) : ZMod (P.leg i).order), ?_⟩
  rw [P.char_intCast hζ i, zpow_natCast]
  exact Subtype.ext (Units.ext (by rw [← hj]; push_cast; rfl))

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)

/-- The centre. -/
def centre : Centre P.leg BallCentre :=
  BallCentre.centre hσ hσ1 P.leg P.exponent (fun i => P.exponent_mul i) P.coe_char

/-- A ball of the centre is compact up to the bounded parts of the arms. -/
theorem exists_isCompact_cover (R : ℝ) : ∃ Kc : Set BallCentre, IsCompact Kc ∧
    {x : BallCentre | ballRadius (ballPos (x : EuclideanSpace ℝ (Fin 4))) ≤ R} ⊆
      Kc ∪ ⋃ i, (P.centre hσ hσ1).arm i '' (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ 2}) :=
  BallCentre.exists_isCompact_cover hσ hσ1 P.leg P.exponent (fun i => P.exponent_mul i) R

omit [NeZero n] in
include hσ hσ1 in
/-- The function on the sphere. -/
theorem exists_angle : ∃ f : ℂ × ℝ → Circle,
    ContinuousOn f {q | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0} ∧
      ∀ i (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 → (f (disc σ i w) : ℂ) = (w / ‖w‖) ^ P.power i :=
  exists_ballAngle hσ hσ1 P.power P.sum_eq

/-- The data of the end. -/
def endData : BallEndData σ p (P.centre hσ hσ1) where
  power := P.power
  sign := P.sign
  exponent := P.exponent
  weight_eq _ := rfl
  order_eq := P.order_eq
  exponent_mul i := P.exponent_mul i
  arm_eq _ _ _ := rfl
  angleMap := (P.exists_angle hσ hσ1).choose
  continuousOn_angleMap := (P.exists_angle hσ hσ1).choose_spec.1
  angleMap_disc := (P.exists_angle hσ hσ1).choose_spec.2

end BallPowers

end CassonGordon

end
