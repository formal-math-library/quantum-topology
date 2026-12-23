import Canon.Bridge.Proofs.CharacterVariety.Curve
import Canon.Bridge.Proofs.CharacterVariety.Tree
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.OfIdealPoint

/-!
# Essential systems of lifts of ideal points

A lift of an ideal point of an irreducible affine curve of characters has an essential system
associated to its action on the tree, which can be chosen off a labelled boundary.

## Main results

* `CharacterVariety.functionFieldEquiv`: the two function fields of a curve of representations.
* `CharacterVariety.hasFixedVerticesAndEdges_iff_liftPlace`: the two notions of an
  associated surface.
* `CharacterVariety.IsLift.exists_essentialSystem`: the essential system of a lift.
-/

open Set
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace CharacterVariety

open AlgebraicSet

variable {G : Type*} [Group G]

/-- The two function fields of a curve of representations are isomorphic. -/
def functionFieldEquiv (D : Curve (coordinateRing G)) :
    (liftIdeal D).ResidueField ≃+* D.functionField :=
  RingEquiv.ofBijective (toFunctionField D)
    ⟨(toFunctionField D).injective, toFunctionField_surjective D⟩

/-- The isomorphism of function fields carries the valuation subring of a point to its valuation
ring. -/
theorem mem_liftPlace_iff {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField}
    (z : (liftIdeal D).ResidueField) :
    z ∈ liftPlace D y ↔ functionFieldEquiv D z ∈ y.ring :=
  Iff.rfl

/-- The isomorphism of function fields carries one tautological representation to the other. -/
theorem map_functionFieldEquiv (D : Curve (coordinateRing G)) (γ : G) :
    Matrix.SpecialLinearGroup.map (functionFieldEquiv D).toRingHom
        (Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D) γ) =
      curveTautologicalRep D γ :=
  map_tautologicalRepresentation D γ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}
  {D : Curve (coordinateRing (FundamentalGroup M x₀))} {y : Place ℂ D.functionField}
  {C : Curve (characterCoordinateRing (FundamentalGroup M x₀))} {x : Place ℂ C.functionField}

/-- A properly embedded surface has fixed vertices and edges for a lift exactly when its pieces
fix vertices and edges in the sense of the other part of the library. -/
theorem hasFixedVerticesAndEdges_iff_liftPlace [T2Space M] [SecondCountableTopology M]
    {S : Set M} (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) x₀
        (curveTautologicalRep D) S ↔
      Canon.CharacterVariety.PiecesFixVerticesAndEdges (liftPlace D y)
        (Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D)) S :=
  Manifold3.hasFixedVerticesAndEdges_iff_piecesFixVerticesAndEdges mem_liftPlace_iff
    (map_functionFieldEquiv D)
    (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace) hS

/-- A lift of an ideal point of an orientable irreducible manifold has an essential system
associated to its action, π₁-injective and missing a labelled boundary. -/
theorem IsLift.exists_essentialSystem [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] (h : IsLift D y C x) (hM : Canon.IsIrreducible M)
    (hor : Canon.IsOrientableManifold 3 M) {W₀ : Set M}
    (L₀ : Canon.Labelling (fun g (v : Canon.BassSerreTree.Vertex (liftPlace D y)) =>
      Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D) g • v) W₀)
    (hW₀ : W₀ = ∅ ∨ W₀ = Canon.manifoldBoundary 3 M) :
    ∃ S : Set M, Manifold3.IsEssentialSystem S ∧
      Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) x₀
        (curveTautologicalRep D) S ∧ S ∩ W₀ = ∅ ∧ Manifold3.IsPi1Injective S := by
  have hl := h.isLift_liftPlace
  have := hl.isIdealPoint_lift.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨S, hfix, hS, hne, hd, hc, hinj, hred⟩ := Canon.BassSerreTree.exists_reduced_surface
    (Canon.CharacterVariety.tautologicalRepresentation (liftIdeal D)) hl.isNontrivialAction L₀ hW₀
  have hess := hS.isEssentialSystem hne hc hinj
    (fun z hz => ⟨fun e => (hred z hz).1 ⟨e⟩ (hM.2 _ ⟨e⟩ (hS.component z).isTwoSided)⟩)
    (fun z hz => (hred z hz).2) hM hor
  exact ⟨S, hess, (hasFixedVerticesAndEdges_iff_liftPlace hess.1).2 hfix, hd, hinj⟩

end CharacterVariety
