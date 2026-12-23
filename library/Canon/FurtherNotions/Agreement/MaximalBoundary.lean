/-
Maximal categories of boundary conditions of open-closed theories.
-/
import Canon.Frobenius.OpenClosed.BoundaryTheory

/-!
# Maximal categories of boundary conditions

New objects can often be added to the category of boundary conditions of an open-closed theory, such
as direct sums and images of idempotents. The category is maximal if this gives nothing new: every
object of an enlargement is isomorphic to an object that was there before (Moore–Segal, §2.5).

## Main definitions

* `FurtherNotions.IsMaximalBoundary T`: the category of boundary conditions of `T` is maximal.
-/

open CategoryTheory OpenClosed

universe u v u₁ w

namespace FurtherNotions

variable {k : Type u₁} [Field k] {C : CommFrobeniusAlgebra.{u₁, w} k} {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B]

/-- The category `B` of boundary conditions of `T` is maximal: if `B'` is an enlargement of it, then
every object of `B'` is isomorphic to an object of `B`. Here `B'` is the category of boundary
conditions of a theory with the same closed algebra, `B` is a full subcategory of `B'`, and the
larger theory restricts to `T`.

See more: moore-segal-dbranes-ktheory-2d-tft p.14
Convention: enlargements are taken in the same universes, and a full subcategory is a fully faithful linear functor. -/
def IsMaximalBoundary (T : BoundaryTheory C B) : Prop :=
  ∀ (B' : Type u) [Category.{v} B'] [Preadditive B'] [Linear k B'] (T' : BoundaryTheory C B')
    (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful], T.IsRestriction T' F →
      ∀ b' : B', ∃ b : B, Nonempty (F.obj b ≅ b')

end FurtherNotions
