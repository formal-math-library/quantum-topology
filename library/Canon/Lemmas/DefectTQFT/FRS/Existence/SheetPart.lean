/-
Open parts of world sheets identified with open parts of others.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.DefectTQFT.FRS.Net.Transport

/-!
# Parts of world sheets

An open part of a world sheet may be identified with an open part of another, with the
orientations, the boundary in it with its modules and insertions, and the bulk insertions, all of
which lie in it.  Doubles of the two sheets correspond over the part when the heights agree and
the vectors of the marks over the bulk insertions go to positive multiples of each other.

## Main definitions

* `DefectTQFT.FRS.SheetPatch X Y`: identifications of open parts.
* `DefectTQFT.FRS.SheetPart X Y`: those whose two parts hold the boundaries.
* `DefectTQFT.FRS.SheetPatch.Matches`: corresponding doubles.
-/

open CategoryTheory MonoidalCategory MonObj Set
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- An identification of an open part of `X`, which holds the bulk insertions, with one of `Y`,
which carries them and the boundary insertions in it with their data. -/
structure SheetPatch (X Y : WorldSheet k A) where
  /-- The map of the part. -/
  toPart : OpenPartialHomeomorph X.carrier Y.carrier
  isSmoothPart : Net.IsSmoothPart toPart
  preserves : ∀ x ∈ toPart.source, X.orientation.PreservesAt Y.orientation toPart x
  boundary_iff : ∀ x ∈ toPart.source,
    toPart x ∈ (𝓡∂ 2).boundary Y.carrier ↔ x ∈ (𝓡∂ 2).boundary X.carrier
  /-- The bulk insertions carried. -/
  bulk : X.Bulk → Y.Bulk
  bulk_injective : Function.Injective bulk
  bulk_source : ∀ b, X.bulkPt b ∈ toPart.source
  bulk_pt : ∀ b, Y.bulkPt (bulk b) = toPart (X.bulkPt b)
  bulk_vec : ∀ b, ∃ c > (0 : ℝ), (Y.bulkVec (bulk b) : EuclideanSpace ℝ (Fin 2)) =
    c • (mfderiv (𝓡∂ 2) (𝓡∂ 2) toPart (X.bulkPt b) (X.bulkVec b) : EuclideanSpace ℝ (Fin 2))
  bulk_left : ∀ b, Y.bulkLeft (bulk b) = X.bulkLeft b
  bulk_right : ∀ b, Y.bulkRight (bulk b) = X.bulkRight b
  bulk_field : ∀ b, Arrow.mk (Y.bulkField (bulk b)) = Arrow.mk (X.bulkField b)
  /-- The boundary insertions. -/
  bdry : {b // X.bdryPt b ∈ toPart.source} ≃ {b // Y.bdryPt b ∈ toPart.target}
  bdry_pt : ∀ b, Y.bdryPt (bdry b).1 = toPart (X.bdryPt b.1)
  bdry_vec : ∀ b, ∃ c > (0 : ℝ), (Y.bdryVec (bdry b).1 : EuclideanSpace ℝ (Fin 2)) =
    c • (mfderiv (𝓡∂ 2) (𝓡∂ 2) toPart (X.bdryPt b.1) (X.bdryVec b.1) : EuclideanSpace ℝ (Fin 2))
  bdry_colour : ∀ b, Y.bdryColour (bdry b).1 = X.bdryColour b.1
  bdry_source : ∀ b, Y.bdrySource (bdry b).1 = X.bdrySource b.1
  bdry_target : ∀ b, Y.bdryTarget (bdry b).1 = X.bdryTarget b.1
  bdry_field : ∀ b, Arrow.mk (Y.bdryField (bdry b).1) = Arrow.mk (X.bdryField b.1)
  segment : ∀ x y, x.1 ∈ toPart.source → toPart x.1 = y.1 →
    Y.segmentLabel y = X.segmentLabel x

/-- A patch whose two parts hold the boundaries. -/
structure SheetPart (X Y : WorldSheet k A) extends SheetPatch X Y where
  boundary_source : (𝓡∂ 2).boundary X.carrier ⊆ toPart.source
  boundary_target : (𝓡∂ 2).boundary Y.carrier ⊆ toPart.target

/-- The doubles correspond over the part. -/
structure SheetPatch.Matches [RightRigidCategory C] {X Y : WorldSheet k A} (P : SheetPatch X Y)
    (D : Double X) (D' : Double Y) : Prop where
  height : ∀ x ∈ P.toPart.source, D'.height (P.toPart x) = D.height x
  marks : ∀ b, ∀ m' ∈ D'.surface.marks, (D'.incl m'.pt).1 = Y.bulkPt (P.bulk b) →
    ∃ m ∈ D.surface.marks, D.incl m.pt = (X.bulkPt b, (D'.incl m'.pt).2) ∧ ∃ c > (0 : ℝ),
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D'.incl z).1) m'.pt m'.vec :
        EuclideanSpace ℝ (Fin 2)) =
      c • (mfderiv (𝓡∂ 2) (𝓡∂ 2) P.toPart (X.bulkPt b)
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec) : EuclideanSpace ℝ (Fin 2))

end DefectTQFT.FRS

end
