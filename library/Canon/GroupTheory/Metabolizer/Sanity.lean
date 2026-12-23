/-
Tests for metabolizers of pairings.
-/
import Canon.GroupTheory.Metabolizer
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Tests for `AddMonoidHom.IsMetabolizer`

* The form `x y / 4` of a lens space with first homology `ℤ/4` has the metabolizer `{0, 2}`, and
  neither the zero subgroup nor the whole group is one.
* An axis of a hyperbolic plane is a metabolizer, and singular pairings have metabolizers too.
* The same form with values in `ℚ/ℤ` is symmetric and nonsingular with the same metabolizer, and
  the two arguments play the same role.
* A group of prime order has none, infinite groups have none, and a subgroup of the right order
  on which only the squares vanish is none.
-/

namespace AddMonoidHom

/-- **The pairing `x y` of `ℤ/4`**, the linking form `x y / 4`: the subgroup `{0, 2}` is a
metabolizer. -/
theorem isMetabolizer_zmod_four :
    IsMetabolizer (AddMonoidHom.mul : ZMod 4 →+ ZMod 4 →+ ZMod 4)
      (AddSubgroup.zmultiples 2) := by
  have h2 : addOrderOf (2 : ZMod 4) = 2 := addOrderOf_eq_prime (by decide) (by decide)
  refine ⟨inferInstance, fun x hx y hy => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    simp only [AddMonoidHom.mul_apply, zsmul_eq_mul]
    rw [show (k : ZMod 4) * 2 * ((l : ZMod 4) * 2) = (k : ZMod 4) * l * 4 by ring,
      show (4 : ZMod 4) = 0 from rfl, mul_zero]
  · rw [Nat.card_zmultiples, h2, Nat.card_zmod]
    rfl

/-- The zero subgroup of `ℤ/4` is too small to be a metabolizer. -/
theorem not_isMetabolizer_bot :
    ¬ IsMetabolizer (AddMonoidHom.mul : ZMod 4 →+ ZMod 4 →+ ZMod 4) ⊥ := by
  rintro ⟨-, -, h⟩
  simp at h

/-- The whole group `ℤ/4` is not a metabolizer of the pairing. -/
theorem not_isMetabolizer_top :
    ¬ IsMetabolizer (AddMonoidHom.mul : ZMod 4 →+ ZMod 4 →+ ZMod 4) ⊤ := by
  rintro ⟨-, -, h⟩
  simp at h

/-- **A group of prime order has no metabolizer**, whatever the pairing. -/
theorem not_isMetabolizer_zmod_prime {p : ℕ} [Fact p.Prime] (l : ZMod p →+ ZMod p →+ ZMod p)
    (L : AddSubgroup (ZMod p)) : ¬ IsMetabolizer l L := by
  rintro ⟨-, -, h⟩
  rw [Nat.card_zmod] at h
  have hp : p.Prime := Fact.out
  rcases hp.eq_one_or_self_of_dvd (Nat.card L) ⟨Nat.card L, h.symm.trans (sq _)⟩ with h1 | h1
  · rw [h1, one_pow] at h
    exact hp.ne_one h.symm
  · rw [h1] at h
    nlinarith [hp.two_le]

/-- **An axis of a hyperbolic plane** is a metabolizer. -/
theorem exists_isMetabolizer_hyperbolicPlane (n : ℕ) [NeZero n] :
    ∃ l : ZMod n × ZMod n →+ ZMod n × ZMod n →+ ZMod n,
      (∀ x y, l x y = x.1 * y.2 + x.2 * y.1) ∧ IsMetabolizer l (AddSubgroup.prod ⊤ ⊥) := by
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 + x.2 * y.1)
    fun y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add]
      ring,
    fun x y => rfl, inferInstance, ?_, ?_⟩
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩
    change x.1 * y.2 + x.2 * y.1 = 0
    rw [show x.2 = 0 from hx, show y.2 = 0 from hy]
    ring
  · rw [Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_prod]
    simp [sq]

/-- **Vanishing of squares is not enough.**  On the sum of two hyperbolic planes over `ℤ/2` every
element pairs to zero with itself; the first plane has order `4 = √16`, and is not a metabolizer,
as its two axes pair to one. -/
theorem exists_alternating_not_isMetabolizer :
    ∃ l : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) →+
        (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) →+ ZMod 2,
      (∀ x, l x x = 0) ∧ ¬ IsMetabolizer l (AddSubgroup.prod ⊤ ⊥) := by
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => x.1.1 * y.1.2 + x.1.2 * y.1.1 + (x.2.1 * y.2.2 + x.2.2 * y.2.1))
    fun y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add]
      ring,
    fun x => ?_, ?_⟩
  · simp only [AddMonoidHom.mk'_apply]
    revert x
    decide
  · rintro ⟨-, h, -⟩
    have h1 := h ((1, 0), (0, 0)) ⟨trivial, rfl⟩ ((0, 1), (0, 0)) ⟨trivial, rfl⟩
    simp at h1

/-- **A singular pairing has metabolizers too**: the subgroup `{0, 2}` of `ℤ/4` is one of the zero
pairing, although its annihilator is the whole group. -/
theorem isMetabolizer_zero :
    IsMetabolizer (0 : ZMod 4 →+ ZMod 4 →+ ZMod 4) (AddSubgroup.zmultiples 2) :=
  ⟨inferInstance, fun _ _ _ _ => rfl, isMetabolizer_zmod_four.2.2⟩

/-- An infinite group has no metabolizer. -/
theorem not_isMetabolizer_int (L : AddSubgroup ℤ) :
    ¬ IsMetabolizer (0 : ℤ →+ ℤ →+ ℤ) L := fun h =>
  not_finite_iff_infinite.2 inferInstance h.1

end AddMonoidHom

namespace MetabolizerSanity

open AddMonoidHom

/-- The elements killed by two in `ZMod 4`: the subgroup of order two. -/
abbrev halves : AddSubgroup (ZMod 4) := (AddMonoidHom.mulLeft (2 : ZMod 4)).ker

theorem card_halves : Nat.card halves = 2 := by
  change Nat.card {x : ZMod 4 // 2 * x = 0} = 2
  rw [Nat.card_eq_fintype_card]
  decide

/-- The copy of `ℤ/4` in `ℚ/ℤ`: `1` goes to `1/4`. -/
def toCircle : ZMod 4 →+ AddCircle (1 : ℚ) :=
  ZMod.lift 4 ⟨zmultiplesHom _ ((1 / 4 : ℚ) : AddCircle (1 : ℚ)), by
    rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩⟩

/-- The linking form `(x, y) ↦ x y / 4` on the group of order four. -/
def quarterForm : ZMod 4 →+ ZMod 4 →+ AddCircle (1 : ℚ) :=
  (AddMonoidHom.compHom toCircle).comp (AddMonoidHom.mul : ZMod 4 →+ ZMod 4 →+ ZMod 4)

theorem quarterForm_apply (x y : ZMod 4) : quarterForm x y = toCircle (x * y) := rfl

theorem toCircle_injective : Function.Injective toCircle := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [toCircle, ZMod.lift_coe] at hx
  simp only [zmultiplesHom_apply, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := hx
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hm
  have h4 : k = 4 * m := by
    have : (k : ℚ) = 4 * (m : ℚ) := by linarith
    exact_mod_cast this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 4).mpr ⟨m, h4⟩

/-- The form `x y / 4` is symmetric and nonsingular, and the subgroup of order two is a
metabolizer of it. -/
theorem isMetabolizer_quarterForm :
    (∀ x y, quarterForm x y = quarterForm y x) ∧ Function.Injective quarterForm ∧
      IsMetabolizer quarterForm halves := by
  refine ⟨fun x y => by rw [quarterForm_apply, quarterForm_apply, mul_comm], fun a b h => ?_,
    inferInstance, fun x hx y hy => ?_, ?_⟩
  · have := DFunLike.congr_fun h 1
    rw [quarterForm_apply, quarterForm_apply, mul_one, mul_one] at this
    exact toCircle_injective this
  · have key : ∀ a b : ZMod 4, 2 * a = 0 → 2 * b = 0 → a * b = 0 := by decide
    rw [quarterForm_apply, key x y hx hy, map_zero]
  · rw [card_halves, Nat.card_eq_fintype_card, ZMod.card]
    decide

/-- Eight is not a square: the subgroup of order two of the cyclic group of order eight is no
metabolizer, even of the zero pairing. -/
theorem not_isMetabolizer_eight :
    ¬ IsMetabolizer (0 : ZMod 8 →+ ZMod 8 →+ AddCircle (1 : ℚ))
      (AddMonoidHom.mulLeft (2 : ZMod 8)).ker := by
  rintro ⟨-, -, h⟩
  change Nat.card {x : ZMod 8 // 2 * x = 0} ^ 2 = Nat.card (ZMod 8) at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  revert h
  decide

/-- The notion does not depend on the order of the two arguments. -/
theorem isMetabolizer_flip {H A : Type*} [AddCommGroup H] [AddCommGroup A] (l : H →+ H →+ A)
    (L : AddSubgroup H) : IsMetabolizer l.flip L ↔ IsMetabolizer l L :=
  ⟨fun ⟨hf, h, hc⟩ => ⟨hf, fun x hx y hy => h y hy x hx, hc⟩,
    fun ⟨hf, h, hc⟩ => ⟨hf, fun x hx y hy => h y hy x hx, hc⟩⟩

end MetabolizerSanity
