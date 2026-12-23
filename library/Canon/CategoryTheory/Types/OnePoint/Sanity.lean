import Canon.CategoryTheory.Types.OnePoint
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Tests for the one-point set `pt`
-/

namespace CategoryTheory.Types.Sanity

universe u

open CategoryTheory Limits

/-- `pt` has an element: the empty function. -/
theorem nonempty_pt : Nonempty pt.{u} :=
  ⟨fun i => i.elim⟩

/-- Any two elements of `pt` are equal. -/
theorem pt_eq (x y : pt.{u}) : x = y :=
  funext fun i => i.elim

/-- `pt` is a set with exactly one element. -/
theorem nonempty_unique_pt : Nonempty (Unique pt.{u}) :=
  ⟨⟨⟨fun i => i.elim⟩, fun x => pt_eq x _⟩⟩

/-- Every set has exactly one function to `pt`. -/
theorem existsUnique_fun_pt (X : Type u) : ∃! _f : X → pt.{u}, True :=
  ⟨fun _ i => i.elim, trivial, fun _ _ => funext fun _ => pt_eq _ _⟩

/-- `pt` is a terminal object of the category of sets. -/
theorem nonempty_isTerminal_pt : Nonempty (IsTerminal pt.{u}) :=
  nonempty_unique_pt.elim fun h => ⟨(Types.isTerminalEquivUnique _).symm h⟩

/-- `pt` is the categorical product of the empty family of sets. -/
theorem nonempty_piObj_iso_pt :
    Nonempty ((∏ᶜ fun i : PEmpty.{1} => (PEmpty.elim i : Type u)) ≅ pt.{u}) :=
  ⟨Types.productIso fun i : PEmpty.{1} => (PEmpty.elim i : Type u)⟩

/-- A set is a terminal object of the category of sets exactly when it is in bijection with
`pt`. -/
theorem nonempty_isTerminal_iff (X : Type u) : Nonempty (IsTerminal X) ↔ Nonempty (X ≃ pt.{u}) := by
  obtain ⟨_⟩ := nonempty_unique_pt.{u}
  constructor
  · rintro ⟨h⟩
    have := Types.isTerminalEquivUnique X h
    exact ⟨Equiv.ofUnique X pt⟩
  · rintro ⟨e⟩
    have := e.unique
    exact ⟨(Types.isTerminalEquivUnique X).symm this⟩

/-- A set with exactly one element has exactly one bijection to `pt`. -/
theorem existsUnique_equiv_pt (X : Type u) [Unique X] : ∃! _e : X ≃ pt.{u}, True := by
  obtain ⟨_⟩ := nonempty_unique_pt.{u}
  exact ⟨Equiv.ofUnique X pt, trivial, fun e _ => Equiv.ext fun x => pt_eq _ _⟩

/-- Mathlib's one-element type is in bijection with `pt`. -/
theorem nonempty_punit_equiv_pt : Nonempty (PUnit.{u + 1} ≃ pt.{u}) :=
  (existsUnique_equiv_pt PUnit).exists.elim fun e _ => ⟨e⟩

/-- The two-element set is not in bijection with `pt`. -/
theorem not_nonempty_bool_equiv_pt : ¬ Nonempty (Bool ≃ pt.{0}) := by
  rintro ⟨e⟩
  exact Bool.false_ne_true (e.injective (pt_eq _ _))

/-- The empty set is not in bijection with `pt`. -/
theorem not_nonempty_pempty_equiv_pt : ¬ Nonempty (PEmpty.{u + 1} ≃ pt.{u}) := by
  rintro ⟨e⟩
  exact (e.symm fun i => i.elim).elim

/-- The elements of a set correspond to the functions from `pt` to it. -/
theorem nonempty_fun_pt_equiv (X : Type u) : Nonempty ((pt.{u} → X) ≃ X) := by
  obtain ⟨_⟩ := nonempty_unique_pt.{u}
  exact ⟨Equiv.funUnique pt X⟩

/-- `pt` is a unit for the product of sets. -/
theorem nonempty_prod_pt_equiv (X : Type u) : Nonempty (X × pt.{u} ≃ X) := by
  obtain ⟨_⟩ := nonempty_unique_pt.{u}
  exact ⟨Equiv.prodUnique X pt⟩

end CategoryTheory.Types.Sanity
