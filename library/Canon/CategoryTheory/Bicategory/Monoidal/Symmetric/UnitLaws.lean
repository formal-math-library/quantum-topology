import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

/-!
# The unit laws of a monoidal bicategory, by instance search

A braiding lives on a monoidal bicategory. It is written over the parts of one, among them the
pentagonator `π` and the 2-unitors `ν`, so the laws that tie the 2-unitors to `π` have to be
supplied. Instance search finds them

* if `π` and `ν` are the parts of a given monoidal bicategory;
* if parallel 2-cells are equal;
* if both sides of each law compute to the same 2-cell.
-/

universe w v u

open CategoryTheory Bicategory

namespace Supplements

/-- The proposition `p`, which is about `x`, holds. This is Mathlib's `Fact`, except that instance
search looks for `x` and compares `p` afterwards.

See more: Mathlib, `Fact` -/
class FactAbout {α : Sort*} (x : α) (p : outParam Prop) : Prop where
  /-- The proposition holds. -/
  out : p

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- The 2-unitors `ν'` have the middle part of `ν` and satisfy the unit laws (SM2.i) and (SM2.ii) of
a monoidal bicategory with the pentagonator `π`. -/
abbrev MonoidalUnitLaws (ν ν' : TwoUnitors U) (π : Pentagonator S) : Prop :=
  FactAbout (ν, π) (ν'.middleApp = ν.middleApp ∧ ν'.UnitPrism₂ π ∧ ν'.UnitPrism₃ π)

/-- The 2-unitors and the pentagonator of a monoidal bicategory satisfy the unit laws. -/
instance (N : MonoidalBicategory M) : MonoidalUnitLaws N.twoUnitors N.twoUnitors N.pentagonator :=
  ⟨rfl, N.unitPrism₂, N.unitPrism₃⟩

/-- The unit laws hold where parallel 2-cells are equal. -/
instance (priority := 900) [∀ (a b : M) (f g : a ⟶ b), Subsingleton (f ⟶ g)] (ν : TwoUnitors U)
    (π : Pentagonator S) : MonoidalUnitLaws ν ν π :=
  ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The left-hand side of an equation between families with three indices. -/
def leftSide {ι₁ ι₂ ι₃ : Sort*} {T : ι₁ → ι₂ → ι₃ → Sort*} {F G : ∀ i j k, T i j k} {p : Prop}
    (_ : p = ∀ i j k, F i j k = G i j k) : ∀ i j k, T i j k := F

/-- The unit laws hold where both sides of each are the same 2-cell by computation. -/
instance (priority := 800) (ν : TwoUnitors U) (π : Pentagonator S) : FactAbout (ν, π)
    (ν.middleApp = ν.middleApp ∧
      (∀ A C D, leftSide (p := ν.UnitPrism₂ π) rfl A C D =
        leftSide (p := ν.UnitPrism₂ π) rfl A C D) ∧
      ∀ A B D, leftSide (p := ν.UnitPrism₃ π) rfl A B D =
        leftSide (p := ν.UnitPrism₃ π) rfl A B D) :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Supplements
