import Canon.Bridge.Proofs.IntegralTransform.Surface.ChainDiagrams

/-!
# Correspondences of the chains of simplices of the diagonal bordisms

If for a functor `F` on tuples of perfect stacks over `S` the diagrams of mapping stacks of all chains of
simplices of the diagonal bordisms are admissible, they form a map from the nerve of the category
of these simplices to the correspondences of tuples, strictly over pointed finite sets along the
first vertices.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `DerivedGeometry.SurfaceTFT.chainCorrespondences`

## Main results

* `DerivedGeometry.SurfaceTFT.chainCorrespondences_proj`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bundle HigherBord IntegralTransform.Surface
open CobordismGeneral.FirstVertex DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.SurfaceTFT

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)
  (hX : IsPerfectQC X) (hS : IsPerfectQC S)
  {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (F : PointedTuple (PerfectOver S) ⥤ SSet.{u + 1})
  (hadm : ∀ (n : SimplexCategoryᵒᵖ) (c : (nerve (diagonalBordisms.{u} E).Elements).obj n),
    SpanShape.IsAdmissible F (elementsDiagram f hX hS E c))

/-- A map of simplicial sets commutes with the simplicial operators, on simplices. -/
theorem app_map_apply {P Q : SSet.{u + 2}} (φ : P ⟶ Q) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (x : P.obj n) : φ.app m (P.map θ x) = Q.map θ (φ.app n x) :=
  NatTrans.naturality_apply φ θ x

/-- The chain of pointed sets at the first vertices of a chain, as a map of simplicial sets. -/
def firstVertexPositions : nerve (diagonalBordisms.{u} E).Elements ⟶ NFin.{u + 2} :=
  firstVertex _ ≫ diagonalBordisms.base.{u} E

/-- The diagrams lie over the first vertices. -/
theorem elementsDiagram_firstVertexPositions {n : SimplexCategoryᵒᵖ}
    (c : (nerve (diagonalBordisms.{u} E).Elements).obj n) :
    elementsDiagram f hX hS E c ⋙ PointedTuple.toFinPtd =
      SpanShape.lastFunctor n.unop.len ⋙ (firstVertexPositions E).app n c :=
  elementsDiagram_comp_toFinPtd f hX hS E c

/-- The correspondence of a chain of simplices. -/
def chainCorrespondence (n : SimplexCategoryᵒᵖ)
    (c : (nerve (diagonalBordisms.{u} E).Elements).obj n) :
    (spanDiagramsOver F PointedTuple.toFinPtd).obj n :=
  ⟨(⟨elementsDiagram f hX hS E c, hadm n c⟩, (firstVertexPositions E).app n c),
    elementsDiagram_firstVertexPositions f hX hS E c⟩

/-- **The correspondences of the chains of simplices.** -/
def chainCorrespondences : nerve (diagonalBordisms.{u} E).Elements ⟶
    spanDiagramsOver F PointedTuple.toFinPtd where
  app n := ↾chainCorrespondence f hX hS E F hadm n
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact elementsDiagram_map f hX hS E c θ
    · show (firstVertexPositions E).app m ((nerve (diagonalBordisms.{u} E).Elements).map θ c) =
        NFin.{u + 2}.map θ ((firstVertexPositions E).app n c)
      exact app_map_apply (P := nerve (diagonalBordisms.{u} E).Elements) (Q := NFin.{u + 2})
        (firstVertexPositions E) θ c

/-- **The correspondences lie over the first vertices, strictly.** -/
theorem chainCorrespondences_proj : chainCorrespondences f hX hS E F hadm ≫
      spanDiagramsOver.proj F PointedTuple.toFinPtd = firstVertexPositions E :=
  rfl

end DerivedGeometry.SurfaceTFT
