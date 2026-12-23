import Canon.Skein.Quandle.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Isomorphisms of dihedral quandles

The dihedral quandle `R_n` consists of the integers modulo `n` with `i ∗ j = 2 j - i`. Its
automorphisms in the sense of `ShelfEquiv` are the affine maps, and the even and the odd elements
of `R_{2n}` form two subquandles, each isomorphic to `R_n`, as Carter, Jelsovsky, Kamada, Langford
and Saito use them for colourings of knots.

## Main results

* `Checks.DihedralQuandle.exists_shelfEquiv_iff`: the automorphisms of `R_n`.
* `Checks.DihedralQuandle.exists_shelfEquiv_half`: `R_n` and the even or odd elements of `R_{2n}`.
-/

open Quandles

namespace Checks.DihedralQuandle

variable (n : ℕ)

/-- A map from `R_n` to itself is an automorphism exactly when it is affine, with an invertible
slope. -/
theorem exists_shelfEquiv_iff (f : ZMod n → ZMod n) :
    (∃ e : Quandle.Dihedral n ≃◃ Quandle.Dihedral n, ∀ x : ZMod n, e.toEquiv x = f x) ↔
      ∃ (a : (ZMod n)ˣ) (b : ZMod n), ∀ x, f x = a * x + b := by
  constructor
  · rintro ⟨e, he⟩
    have hf : ∀ i j : ZMod n, f (2 * j - i) = 2 * f j - f i := fun i j => by
      rw [← he, ← he, ← he]
      exact e.map_act'
    have key : ∀ k : ℤ, f k = k * (f 1 - f 0) + f 0 ∧ f (k + 1) = (k + 1) * (f 1 - f 0) + f 0 := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ i h =>
        have h₁ := hf i (i + 1)
        rw [show (2 * (i + 1) - i : ZMod n) = i + 1 + 1 by ring] at h₁
        push_cast at h ⊢
        refine ⟨h.2, ?_⟩
        rw [h₁, h.1, h.2]
        ring
      | pred i h =>
        have h₁ := hf (-i + 1) (-i)
        rw [show (2 * -i - (-i + 1) : ZMod n) = -i - 1 by ring] at h₁
        push_cast at h ⊢
        rw [sub_add_cancel]
        refine ⟨?_, h.1.trans (by ring)⟩
        rw [h₁, h.1, h.2]
        ring
    have hx : ∀ x, f x = (f 1 - f 0) * x + f 0 := fun x => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      rw [(key k).1, mul_comm]
    obtain ⟨y, hy⟩ : ∃ y : ZMod n, f y = f 0 + 1 := by
      obtain ⟨y, hy⟩ := e.toEquiv.surjective (show ZMod n from f 0 + 1)
      exact ⟨y, (he y).symm.trans hy⟩
    have hy' : (f 1 - f 0) * y = 1 := by
      rw [hx] at hy
      linear_combination hy
    exact ⟨Units.mkOfMulEqOne _ _ hy', f 0, hx⟩
  · rintro ⟨a, b, h⟩
    let e : ZMod n ≃ ZMod n :=
      { toFun := f
        invFun x := (a⁻¹ : (ZMod n)ˣ) * (x - b)
        left_inv x := by simp [h]
        right_inv x := by simp [h] }
    refine ⟨⟨e, fun {x y : ZMod n} => ?_⟩, fun _ => rfl⟩
    show f (2 * x - y) = 2 * f x - f y
    rw [h, h, h]
    ring

/-- The even elements of the dihedral quandle `R_{2n}`. -/
def evens : Subquandle (Quandle.Dihedral (2 * n)) where
  carrier := {x : ZMod (2 * n) | Even x}
  act_mem' {x _} _ hy := (even_two_mul (show ZMod (2 * n) from x)).sub hy
  invAct_mem' {x _} _ hy := (even_two_mul (show ZMod (2 * n) from x)).sub hy

/-- The odd elements of the dihedral quandle `R_{2n}`. -/
def odds : Subquandle (Quandle.Dihedral (2 * n)) where
  carrier := {x : ZMod (2 * n) | Odd x}
  act_mem' {x _} _ hy := (even_two_mul (show ZMod (2 * n) from x)).sub_odd hy
  invAct_mem' {x _} _ hy := (even_two_mul (show ZMod (2 * n) from x)).sub_odd hy

/-- Doubling, from the integers modulo `n` to those modulo `2 n`. -/
def double : ZMod n →+ ZMod (2 * n) :=
  ZMod.lift n ⟨(Int.castAddHom (ZMod (2 * n))).comp (AddMonoidHom.mulLeft 2), by
    have := ZMod.natCast_self (2 * n)
    show ((2 * (n : ℤ) : ℤ) : ZMod (2 * n)) = 0
    exact_mod_cast this⟩

/-- Doubling sends the class of an integer `k` to that of `2 k`. -/
theorem double_intCast (k : ℤ) : double n k = 2 * k := by
  refine (ZMod.lift_coe n _ k).trans ?_
  show ((2 * k : ℤ) : ZMod (2 * n)) = _
  push_cast
  rfl

/-- Doubling is injective. -/
theorem double_injective : Function.Injective (double n) :=
  (ZMod.lift_injective n).2 fun m hm => (ZMod.intCast_zmod_eq_zero_iff_dvd m n).2 <| by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * m) (2 * n)).1 hm
    push_cast at h
    exact (mul_dvd_mul_iff_left two_ne_zero).1 h

/-- The values of doubling are the even classes. -/
theorem mem_range_double_iff (x : ZMod (2 * n)) : (∃ y, double n y = x) ↔ Even x := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
    rw [double_intCast]
    exact even_two_mul _
  · rintro ⟨r, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
    exact ⟨k, (double_intCast n k).trans (two_mul _)⟩

/-- The even and the odd elements of `R_{2n}` are copies of `R_n`: the maps `x ↦ 2 x` and
`x ↦ 2 x + 1` are isomorphisms onto them. -/
theorem exists_shelfEquiv_half :
    (∃ e : Quandle.Dihedral n ≃◃ (evens n).carrier,
        ∀ k : ℤ, (e.toEquiv (k : ZMod n)).1 = (2 * k : ZMod (2 * n))) ∧
      ∃ e : Quandle.Dihedral n ≃◃ (odds n).carrier,
        ∀ k : ℤ, (e.toEquiv (k : ZMod n)).1 = (2 * k + 1 : ZMod (2 * n)) := by
  have h : ∀ x y : ZMod n, double n (2 * x - y) = 2 * double n x - double n y := fun x y => by
    rw [map_sub, two_mul x, map_add, two_mul (double n x)]
  constructor
  · let e : ZMod n ≃ (evens n).carrier := Equiv.ofBijective
      (fun x => ⟨double n x, (mem_range_double_iff n _).1 ⟨x, rfl⟩⟩)
      ⟨fun x y h => double_injective n (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        obtain ⟨y, rfl⟩ := (mem_range_double_iff n x).2 hx
        exact ⟨y, rfl⟩⟩
    exact ⟨⟨e, fun {x y} => Subtype.ext (h x y)⟩, double_intCast n⟩
  · let e : ZMod n ≃ (odds n).carrier := Equiv.ofBijective
      (fun x => ⟨double n x + 1, ((mem_range_double_iff n _).1 ⟨x, rfl⟩).add_one⟩)
      ⟨fun x y h => double_injective n (add_right_cancel (congrArg Subtype.val h)), fun x => by
        obtain ⟨x, r, rfl⟩ := x
        obtain ⟨y, hy⟩ := (mem_range_double_iff n (2 * r)).2 (even_two_mul r)
        exact ⟨y, Subtype.ext (congrArg (· + 1) hy)⟩⟩
    refine ⟨⟨e, fun {x y} => Subtype.ext ?_⟩, fun k => congrArg (· + 1) (double_intCast n k)⟩
    refine (congrArg (· + 1) (h x y)).trans ?_
    show 2 * double n x - double n y + 1 = 2 * (double n x + 1) - (double n y + 1)
    ring

end Checks.DihedralQuandle
