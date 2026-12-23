import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ForwardAlgebras
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Descent
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.SpanDiagram.DiagonalSections
import Canon.Lemmas.IntegralTransform.Surface.TupleSheavesComparison

/-!
# Values on tuples of one stack

The sheaves on a tuple of one stack are the sheaves on the stack, and a map from correspondences
to presentable infinity-categories restricts to the chains of tuples, along forward
correspondences, with the units at one position as a vertex.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `FieldTheoryResults.SurfaceTFT.evalStack`, `FieldTheoryResults.SurfaceTFT.forwardMap`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The simplicial points of a perfect stack over `S`, over simplicial algebras. -/
abbrev entryBase (Y : PerfectOver S) :
    Over (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) :=
  (simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y)

/-- The sheaves on a tuple of one stack, as sheaves on the stack. -/
abbrev evalStack (Y : PerfectOver S) :
    (sheaves S).obj ((PointedTuple.constant 1).obj (op Y)) ⟶
      (QC ((PerfectOver.forget S).obj Y) : SSet.{u + 1}) :=
  PointedTuple.evalOne (simplicialModuleFamilyProj k) (entryBase Y)

/-- The value at the identity of one position is the evaluation. -/
theorem evalOne_ι {B : SSet.{u}} (P : Over B) {E : SSet.{u}} (q : E ⟶ B ⊗ NFin.{u}) :
    lift (𝟙 _) (SSet.const (PointedTuple.underVertex (𝟙 (FinPtd.of.{u} 1)))) ≫
        PointedTuple.constantSections P q (FinPtd.of 1) =
      PointedTuple.evalOne q P ≫ (MarkedPair.sectionsAt q (P.hom ▷ NFin.{u}) (NFin.pt 1)).ι := by
  refine (PointedTuple.lift_const_spreadFamily q P (𝟙 _)
    (PointedTuple.underVertex (𝟙 (FinPtd.of.{u} 1))) rfl).trans ?_
  refine (PointedTuple.spreadAt_eq q P (𝟙 _) (fun i j h => rfl) ?_).trans ?_
  · refine congrArg Under.mk (funext fun j => ?_)
    fin_cases j
    rfl
  · exact congrArg (· ≫ _) ((congrArg (· ≫ _)
      ((PointedTuple.tupleSections q).map_id _)).trans (Category.id_comp _))

variable (hS : IsPerfectQC S)

variable (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})

/-- The map of correspondences to infinity-categories under `Φ`. -/
abbrev productMap : correspondences S ⟶ CatInfty.{u + 1} :=
  Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The forward correspondences of chains of tuples, in infinity-categories. -/
abbrev forwardMap : nerve (PointedTuple (PerfectOver S)) ⟶ CatInfty.{u + 1} :=
  spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫ productMap Φ

/-- The tuple of the units at one position, as a vertex of the nerve. -/
abbrev unitVertex : (nerve (PointedTuple (PerfectOver S))) _⦋0⦌ :=
  (spanDiagramsOver.chainsMap (PointedTuple.units (isTerminalBasePoint hS))).app _
    (NFin.pt.{u + 2} 1)

end FieldTheoryResults.SurfaceTFT
