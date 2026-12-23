/-
Isomorphisms of oriented world sheets and their lifts to the doubles.
-/
import Canon.DefectTQFT.FRS.Double

/-!
# Isomorphisms of world sheets

An isomorphism of world sheets is an orientation-preserving diffeomorphism that carries all the
decoration of the one to the decoration of the other.  It lifts to the doubles.

## Main definitions

* `DefectTQFT.FRS.WorldSheet.Iso X Y`: isomorphisms of oriented world sheets.
* `DefectTQFT.FRS.Double.IsLift`: a diffeomorphism of the doubles lifts an isomorphism.
-/

open CategoryTheory MonoidalCategory MonObj
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- An isomorphism of oriented world sheets, a representative of an orientation preserving class
in `Map(X, Y)`: an orientation-preserving diffeomorphism that maps insertions to insertions with
the same objects, modules, fields and arc germs, and segments to segments with the same module.

See more: ffrs-tft-construction-rcft p.11
See more: ffrs-tft-construction-rcft p.10
See more: ffrs-tft-construction-rcft p.52
Convention: the oriented case of `Map(X, Y)`, as in the covariance theorem for oriented sheets: representatives `f`, not classes `[f]`; they preserve the markings of p.10 and the orientation, which unoriented sheets lack; smooth; germs are compared as directions, up to positive multiples. -/
structure WorldSheet.Iso (X Y : WorldSheet k A) where
  /-- The map of the surfaces. -/
  toDiffeomorph : X.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier
  /-- It preserves the orientation. -/
  preserves : X.orientation.Preserves Y.orientation toDiffeomorph
  /-- The map of the bulk insertions. -/
  bulkEquiv : X.Bulk ≃ Y.Bulk
  /-- Bulk points go to bulk points. -/
  map_bulkPt : ∀ b, toDiffeomorph (X.bulkPt b) = Y.bulkPt (bulkEquiv b)
  /-- Germs go to germs. -/
  map_bulkVec : ∀ b, ∃ c > (0 : ℝ),
    tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) toDiffeomorph (X.bulkPt b) (X.bulkVec b)) =
      c • tangentCoord (Y.bulkVec (bulkEquiv b))
  /-- The left objects agree. -/
  bulkLeft_eq : ∀ b, Y.bulkLeft (bulkEquiv b) = X.bulkLeft b
  /-- The right objects agree. -/
  bulkRight_eq : ∀ b, Y.bulkRight (bulkEquiv b) = X.bulkRight b
  /-- The bulk fields agree. -/
  bulkField_eq : ∀ b,
    Arrow.mk (Y.bulkField (bulkEquiv b)) = Arrow.mk (X.bulkField b)
  /-- The map of the boundary insertions. -/
  bdryEquiv : X.Bdry ≃ Y.Bdry
  /-- Boundary insertion points go to such points. -/
  map_bdryPt : ∀ b, toDiffeomorph (X.bdryPt b) = Y.bdryPt (bdryEquiv b)
  /-- Germs go to germs. -/
  map_bdryVec : ∀ b, ∃ c > (0 : ℝ),
    tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) toDiffeomorph (X.bdryPt b) (X.bdryVec b)) =
      c • tangentCoord (Y.bdryVec (bdryEquiv b))
  /-- The objects agree. -/
  bdryColour_eq : ∀ b, Y.bdryColour (bdryEquiv b) = X.bdryColour b
  /-- The modules `M` agree. -/
  bdrySource_eq : ∀ b, Y.bdrySource (bdryEquiv b) = X.bdrySource b
  /-- The modules `N` agree. -/
  bdryTarget_eq : ∀ b, Y.bdryTarget (bdryEquiv b) = X.bdryTarget b
  /-- The boundary fields agree. -/
  bdryField_eq : ∀ b,
    Arrow.mk (Y.bdryField (bdryEquiv b)) = Arrow.mk (X.bdryField b)
  /-- Segments go to segments with the same module. -/
  segmentLabel_eq : ∀ x y, toDiffeomorph x.1 = y.1 → Y.segmentLabel y = X.segmentLabel x

namespace Double

variable {X Y : WorldSheet k A}

/-- The diffeomorphism `g` of the doubles is a lift of the isomorphism `f` of world sheets: it
preserves orientation and commutes with the projections to the world sheets.

See more: ffrs-tft-construction-rcft p.10 -/
def IsLift (D : Double X) (D' : Double Y) (f : WorldSheet.Iso X Y)
    (g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier) : Prop :=
  D.surface.surface.orientation.Preserves D'.surface.surface.orientation g ∧
    ∀ s, (D'.incl (g s)).1 = f.toDiffeomorph (D.incl s).1

end Double

end DefectTQFT.FRS

end
