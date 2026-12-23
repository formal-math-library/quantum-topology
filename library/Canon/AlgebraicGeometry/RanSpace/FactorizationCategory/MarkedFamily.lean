import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.PointFamily
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Families of finite sets with a marked member

A morphism from a finite set `z` to a finite family of finite sets marks a member that contains `z`, or
none.  So the objects under `z` are the families with at most one marked member, which contains `z`, and
a morphism of them sends the marked member to the marked one or forgets it.  They index the modules at
`z` over a factorization structure, with the module at the marked member and the algebra at the others.

## Main definitions

* `ComplementaryLemmas.MarkedFamily z`: the category of families with at most one marked member.
* `ComplementaryLemmas.MarkedFamily.toFamilies` and `ComplementaryLemmas.MarkedFamily.ofFamilies`: the map of nerves
  that forgets the mark, and the one that takes a family without a mark.
-/

universe u

open CategoryTheory Simplicial

namespace ComplementaryLemmas

variable {P : Type u}

/-- The finite families of finite sets with at most one marked member, which contains `z`. -/
abbrev MarkedFamily (z : Finset P) : Type u :=
  Under (PointFamily.single z)

namespace MarkedFamily

/-- A family, with no member marked. -/
def unmarked (z : Finset P) : PointFamily P ⥤ MarkedFamily z where
  obj S := Under.mk (Y := S) ⟨fun _ => none, nofun, nofun⟩
  map f := Under.homMk f (PointFamily.Hom.ext rfl)

/-- A set that contains `z`, marked. -/
def single {z T : Finset P} (h : z ⊆ T) : MarkedFamily z :=
  Under.mk (PointFamily.inclusion h)

/-- A set that contains `z`, marked, as a vertex of the nerve. -/
def pt {z T : Finset P} (h : z ⊆ T) : (nerve (MarkedFamily z)) _⦋0⦌ :=
  nerveEquiv.symm (single h)

/-- The map of nerves that forgets the mark. -/
def toFamilies (z : Finset P) : nerve (MarkedFamily z) ⟶ nerve (PointFamily P) :=
  nerveMap (Under.forget _)

/-- The map of nerves that takes a family with no member marked. -/
def ofFamilies (z : Finset P) : nerve (PointFamily P) ⟶ nerve (MarkedFamily z) :=
  nerveMap (unmarked z)

theorem ofFamilies_toFamilies (z : Finset P) : ofFamilies z ≫ toFamilies z = 𝟙 _ :=
  rfl

end MarkedFamily

end ComplementaryLemmas
