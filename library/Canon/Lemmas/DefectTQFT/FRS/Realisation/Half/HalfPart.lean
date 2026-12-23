/-
Networks that are planar in a half disc at the boundary and in the collar below it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region

/-!
# Half disc parts

In a model a network is nice over a half disc centred on the boundary: over the pushed half disc
and the collar below it the network is planar, its coupons are apart from the circle, no ribbon
ends, every point is linked to the circle, the line of the module ribbons is covered and run with
the boundary on the right, and the ribbons of boundary fields go up the lines of the collar.

## Main definitions

* `DefectTQFT.FRS.IsHalfDiscPart P N W`: the condition.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- The network is nice in the half disc and the collar below it. -/
structure IsHalfDiscPart (P : Model D) (N : Network X) (W : Net.Disc X.carrier) : Prop where
  /-- Near the half disc the network is planar and covers the line. -/
  planar : ∃ U, IsOpen U ∧ W.carrier ⊆ U ∧ N.IsPlanarNearBoundary P U ∧
    ∀ x, P.depth x = 1 → P.proj x ∈ U → x ∈ N.trace
  ends : ∀ b, (N.strand b.1 (RibbonGraphB.level b.2)).1 ∈ P.reach W.carrier →
    ∃ c top, b ∈ N.graph.legs c top
  coupon : ∀ c, N.plaque c '' RibbonGraphB.unitSquare ⊆ P.reach W.openPart ∨
    Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (P.reach W.carrier)
  cuts : Net.CutsCleanly (markSet X) (P.push ⁻¹' N.trace) W
  linked : ∀ x ∈ P.push ⁻¹' N.trace ∩ W.carrier,
    ∃ p ∈ P.push ⁻¹' N.trace ∩ W.rim, Net.Linked (P.push ⁻¹' N.trace) W x p
  /-- Module ribbons are at depth `1` and run with the boundary on their right: a vector towards the
  boundary, followed by the velocity, is a positive pair.  This is against the direction of
  `IsBoundaryPositive`, in which a vector away from the boundary comes first. -/
  module_line : ∀ r, N.EndsAsModule r → ∀ s ∈ Icc (0 : ℝ) 1,
    P.depth (N.strand r s).1 = 1 ∧ ∀ n : TangentSpace (𝓡∂ 2) (N.strand r s).1,
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (N.strand r s).1 n) < 0 →
        IsPositivePair X.orientation (N.strand r s).1 n (curveVelocity (N.strand r) s).1
  /-- The ribbons of boundary fields go up the lines of the collar over their insertions, from
  below the band. -/
  leg_line : ∀ b r, N.IsBoundaryLeg b r → P.depth (N.strand r 0).1 < 1 / 2 ∧
    StrictMonoOn (fun s => P.depth (N.strand r s).1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, P.depth (N.strand r s).1 < 1 ∧ P.proj (N.strand r s).1 = X.bdryPt b
  /-- The field of an insertion in the half disc covers the pushed insertion. -/
  field : ∀ b, X.bdryPt b ∈ W.carrier → ∃ c, N.kind c = .boundaryField b ∧
    P.push (X.bdryPt b) ∈ N.plaque c '' RibbonGraphB.unitSquare
  /-- A coupon over the half disc of the kind of a boundary field covers the pushed insertion. -/
  field_push : ∀ c b, N.kind c = .boundaryField b →
    N.plaque c '' RibbonGraphB.unitSquare ⊆ P.reach W.openPart →
    P.push (X.bdryPt b) ∈ N.plaque c '' RibbonGraphB.unitSquare

end DefectTQFT.FRS

end
