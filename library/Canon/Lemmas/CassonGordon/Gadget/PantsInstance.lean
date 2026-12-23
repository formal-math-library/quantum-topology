/-
The arms of a pants gadget from orders, signs and colours.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsArmChart
import Canon.Lemmas.CassonGordon.Gadget.PantsPeriods

/-!
# Arms from orders, signs and colours

If the colour of an end times an order is divisible by `n`, the leg of that order with the weight
`±1` has an arm at the end, and its character sends one to the colour in
`ℤ/n ≅ rootsOfUnity n ℂ`.

## Main definitions and results

* `CassonGordon.rootsHom`, `CassonGordon.bijective_rootsHom`.
* `CassonGordon.PantsArm.ofOrder`, `CassonGordon.PantsArm.char_ofOrder_one`.
-/

open Function

noncomputable section

namespace CassonGordon

variable (n : ℕ) [NeZero n]

/-- The roots of unity as the values of the standard character. -/
def rootsHom : Multiplicative (ZMod n) →* rootsOfUnity n ℂ :=
  MonoidHom.mk' (fun k => ⟨Circle.toUnits (ZMod.toCircle k.toAdd), by
      rw [_root_.mem_rootsOfUnity, ← map_pow, ← AddChar.map_nsmul_eq_pow]
      simp⟩)
    fun k k' => Subtype.ext (by
      show Circle.toUnits (ZMod.toCircle (k.toAdd + k'.toAdd)) = _
      rw [AddChar.map_add_eq_mul, map_mul]; rfl)

/-- Every root of unity is one value. -/
theorem bijective_rootsHom : Bijective (rootsHom n) := by
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun k k' h => ?_, ?_⟩
  · exact Multiplicative.toAdd.injective (ZMod.injective_toCircle
      (Subtype.ext (congrArg (fun u : rootsOfUnity n ℂ => ((u : ℂˣ) : ℂ)) h)))
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Complex.card_rootsOfUnity]

namespace PantsArm

variable {n} {a b : ℤ} {e : PantsEnd}

/-- **The arm of an order and a sign**, if the colour times the order is divisible by `n`. -/
def ofOrder (N : ℕ) [NeZero N] (t : ℤˣ) (h : (n : ℤ) ∣ N * e.order a b) : PantsArm n a b e where
  order := N
  weight := t
  isUnit_weight := (Units.map (Int.castRingHom (ZMod N)).toMonoidHom t).isUnit
  exponent := N * e.order a b / n
  exponent_mul := Int.ediv_mul_cancel h

/-- Its character sends one to the colour. -/
theorem char_ofOrder_one (N : ℕ) [NeZero N] (t : ℤˣ) (h : (n : ℤ) ∣ N * e.order a b) :
    (ofOrder N t h).leg.char (Multiplicative.ofAdd 1) =
      rootsHom n (Multiplicative.ofAdd (e.order a b : ZMod n)) := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_char, toAdd_ofAdd]
  show (ZMod.toCircle (1 : ZMod (ofOrder N t h).order) : ℂ) ^ (ofOrder N t h).exponent =
    (ZMod.toCircle ((e.order a b : ℤ) : ZMod n) : ℂ)
  rw [← Int.cast_one, ZMod.toCircle_intCast, ZMod.toCircle_intCast, ← Complex.exp_int_mul]
  congr 1
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hex : (((ofOrder N t h).exponent : ℤ) : ℂ) * n = (N : ℂ) * (e.order a b : ℂ) := by
    exact_mod_cast (ofOrder N t h).exponent_mul
  have hord : (ofOrder N t h).order = N := rfl
  rw [hord]
  field_simp
  push_cast
  linear_combination hex

end PantsArm

end CassonGordon

end
