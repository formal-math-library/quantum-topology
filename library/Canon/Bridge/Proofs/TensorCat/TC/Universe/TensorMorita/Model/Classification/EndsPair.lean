import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.RelativeVertices

/-!
# The pair of ends of edges in the second direction

In an injectively fibrant diagram the two restrictions from the edges of the first direction to
its vertices are, along the second direction, jointly an injective fibration onto the product. So
on vertices they are an inner fibration lifting horns with invertible first edge.
-/

universe w

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon.GammaSpace

open MultiSimplicialSpace SimplicialSpace

variable {n : ℕ} (A : GammaSpace.{w} (n + 2)) (γ : SegalGamma) (k : (MultiSimplex (n + 1))ᵒᵖ)

/-- The indices with a given value in the first direction. -/
abbrev frontSlot (a : SimplexCategory) : SegalGamma × (MultiSimplex (n + 2))ᵒᵖ :=
  (γ, op ((MultiSimplex.cons (n + 1)).obj (a, k.unop)))

/-- The vertices of edges in the first direction, along the second. -/
abbrev frontVertices : SimplicialSpace.{w} := (A.directionFamily 1).obj (frontSlot γ k ⦋0⦌)

/-- Pairs of vertices in the first direction, along the second. -/
noncomputable abbrev vertexPairs : SimplicialSpace.{w} :=
  endsBase 0 k.unop (A.levels.obj γ)

/-- The pair of ends of an edge in the first direction, along the second. -/
noncomputable abbrev endsPair :
    (A.directionFamily 1).obj (frontSlot γ k ⦋1⦌) ⟶ vertexPairs A γ k :=
  endsMap 0 k.unop (A.levels.obj γ)

variable {A} (hA : IsInjectivelyFibrant A)

include hA

/-- The pair of ends is an injective fibration. -/
theorem isInjectiveFibration_endsPair : IsInjectiveFibration (endsPair A γ k) :=
  isInjectiveFibration_endsMap 0 k.unop (hA.gammaLevel γ)

/-- The vertices in the first direction are injectively fibrant along the second. -/
theorem isInjectivelyFibrant_frontVertices (a : SimplexCategory) :
    IsInjectivelyFibrant ((A.directionFamily 1).obj (frontSlot γ k a)) :=
  isInjectivelyFibrant_direction (hA.gammaLevel γ) 1 _

/-- Pairs of vertices are discretely fibrant. -/
theorem isDiscretelyFibrant_vertexPairs : (vertexPairs A γ k).IsDiscretelyFibrant :=
  isDiscretelyFibrant_endsBase (hA.gammaLevel γ)

/-- Pairs of vertices form a Segal space when the vertices do. -/
theorem isSegalSpace_vertexPairs (h : (frontVertices A γ k).IsSegalSpace) :
    (vertexPairs A γ k).IsSegalSpace :=
  isSegalSpace_endsBase (hA.gammaLevel γ) h

end Canon.GammaSpace
