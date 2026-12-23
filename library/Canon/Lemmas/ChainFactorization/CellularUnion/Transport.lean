import Canon.ChainFactorization.SurfaceCells
import Mathlib.Logic.Equiv.Basic

/-!
# Transporting permutations of slots along an injection

The permutations that a list of items defines on slots, the next slot and the other end, commute
with an injective renaming of slots and split over concatenation of lists with separate slots.

## Main statements

* `ChainFactorization.PermIntertwines.prod`: intertwining passes to products of lists.
* `ChainFactorization.PermIntertwines.sameCycle_iff`: intertwined permutations have the same cycles.
-/

universe u

namespace ChainFactorization

open Equiv

/-- `f` carries the permutation `P` to the permutation `P'`. -/
def PermIntertwines (f : ℕ → ℕ) (P P' : Perm ℕ) : Prop := ∀ a, P' (f a) = f (P a)

namespace PermIntertwines

variable {f : ℕ → ℕ} {P P' Q Q' : Perm ℕ}

theorem one : PermIntertwines f 1 1 := fun _ => rfl

theorem mul (hP : PermIntertwines f P P') (hQ : PermIntertwines f Q Q') :
    PermIntertwines f (P * Q) (P' * Q') := fun a => by
  rw [Perm.mul_apply, Perm.mul_apply, hQ a, hP]

theorem swap (hf : Function.Injective f) (x y : ℕ) :
    PermIntertwines f (Equiv.swap x y) (Equiv.swap (f x) (f y)) := fun a => by
  rcases eq_or_ne a x with rfl | hx
  · simp
  rcases eq_or_ne a y with rfl | hy
  · simp
  rw [swap_apply_of_ne_of_ne hx hy, swap_apply_of_ne_of_ne (hf.ne hx) (hf.ne hy)]

theorem inv (h : PermIntertwines f P P') : PermIntertwines f P⁻¹ P'⁻¹ := fun a => by
  rw [Perm.inv_eq_iff_eq, h]
  exact congrArg f (P.apply_symm_apply a).symm

theorem pow (h : PermIntertwines f P P') : ∀ n : ℕ, PermIntertwines f (P ^ n) (P' ^ n)
  | 0 => fun _ => rfl
  | n + 1 => by rw [pow_succ, pow_succ]; exact (h.pow n).mul h

theorem zpow (h : PermIntertwines f P P') : ∀ n : ℤ, PermIntertwines f (P ^ n) (P' ^ n)
  | (n : ℕ) => by rw [zpow_natCast, zpow_natCast]; exact h.pow n
  | .negSucc n => by rw [zpow_negSucc, zpow_negSucc]; exact (h.pow _).inv

/-- Intertwined permutations have the same cycles. -/
theorem sameCycle_iff (h : PermIntertwines f P P') (hf : Function.Injective f) {a b : ℕ} :
    P'.SameCycle (f a) (f b) ↔ P.SameCycle a b :=
  exists_congr fun n => by rw [h.zpow n a]; exact hf.eq_iff

/-- A cycle through a transported slot stays among them. -/
theorem exists_eq_of_sameCycle (h : PermIntertwines f P P') {a : ℕ} {x : ℕ}
    (hx : P'.SameCycle (f a) x) : ∃ b, f b = x := by
  obtain ⟨n, rfl⟩ := hx
  exact ⟨_, (h.zpow n a).symm⟩

/-- Intertwining passes to products of lists. -/
theorem prod {ι : Type*} {g g' : ι → Perm ℕ} :
    ∀ {l : List ι}, (∀ i ∈ l, PermIntertwines f (g i) (g' i)) →
      PermIntertwines f (l.map g).prod (l.map g').prod
  | [], _ => one
  | i :: l, h => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (h i (List.mem_cons_self ..)).mul (prod fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem formPerm (hf : Function.Injective f) :
    ∀ l : List ℕ, PermIntertwines f l.formPerm (l.map f).formPerm
  | [] => one
  | [_] => one
  | x :: y :: l => by
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons]
    exact (swap hf x y).mul (formPerm hf (y :: l))

end PermIntertwines

namespace CellItem

variable {L : Type u} {W CI OI OO W' CI' OI' OO' : Type}

/-- An item with slots renamed by `f` and boundaries by the four maps. -/
def transport (f : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO')
    (x : CellItem L W CI OI OO) : CellItem L W' CI' OI' OO' :=
  match x with
  | freeDisc l => freeDisc l
  | disc w => disc (w.map (Prod.map f id))
  | annulus c w => annulus (fW c) (w.map (Prod.map f id))
  | edge a b => edge (f a) (f b)
  | closedIn c a => closedIn (fCI c) (f a)
  | openIn o a => openIn (fOI o) (f a)
  | openOut o a => openOut (fOO o) (f a)

variable (f : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO')
  (x : CellItem L W CI OI OO)

theorem degree_transport (d : ℤ) :
    (x.transport f fW fCI fOI fOO).degree d = x.degree d := by
  cases x <;> simp [transport, degree, cellDim, detCount]

theorem word_transport : (x.transport f fW fCI fOI fOO).word = x.word.map (Prod.map f id) := by
  cases x <;> simp [transport, word]

theorem ends_transport : (x.transport f fW fCI fOI fOO).ends = x.ends.map f := by
  cases x <;> simp [transport, ends]

theorem annulusIndex_transport :
    (x.transport f fW fCI fOI fOO).annulusIndex = x.annulusIndex.map fW := by
  cases x <;> simp [transport, annulusIndex]

theorem closedInIndex_transport :
    (x.transport f fW fCI fOI fOO).closedInIndex = x.closedInIndex.map (Prod.map fCI f) := by
  cases x <;> simp [transport, closedInIndex]

theorem openInIndex_transport :
    (x.transport f fW fCI fOI fOO).openInIndex = x.openInIndex.map (Prod.map fOI f) := by
  cases x <;> simp [transport, openInIndex]

theorem openOutIndex_transport :
    (x.transport f fW fCI fOI fOO).openOutIndex = x.openOutIndex.map (Prod.map fOO f) := by
  cases x <;> simp [transport, openOutIndex]

theorem intertwines_formPerm (hf : Function.Injective f) :
    PermIntertwines f (x.word.map Prod.fst).formPerm
      ((x.transport f fW fCI fOI fOO).word.map Prod.fst).formPerm := by
  rw [word_transport, List.map_map,
    show (Prod.fst ∘ Prod.map f id : ℕ × Option L → ℕ) = f ∘ Prod.fst from rfl, ← List.map_map]
  exact PermIntertwines.formPerm hf _

theorem intertwines_flip (hf : Function.Injective f) :
    PermIntertwines f x.flip (x.transport f fW fCI fOI fOO).flip := by
  cases x <;> first | exact PermIntertwines.one | exact PermIntertwines.swap hf _ _

end CellItem

end ChainFactorization
