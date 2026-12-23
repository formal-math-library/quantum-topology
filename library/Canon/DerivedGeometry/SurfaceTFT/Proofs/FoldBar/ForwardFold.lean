import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Descent
import Canon.DerivedGeometry.SurfaceTFT.Proofs.BarModel
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ForwardCones
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ForwardPushes
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.Tuples

/-!
# The cone of the fold of two stacks in presentable infinity-categories

The module of the forward correspondence of a fold of two stacks gives on the cone of the bar
construction the forward correspondences of the tuples `(A, S, …, S, B)` with apex `(P)`.

## Main results

* `FieldTheoryResults.SurfaceTFT.foldBarCone_toNerve_moduleMap`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SemiInertOver
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))
  {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B)

/-- The module of the forward correspondence of the fold. -/
abbrev foldModule :
    (commutativeModules PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) _⦋1⦌ :=
  ((moduleMap hS Φ hΦ hpure).app _ (spanDiagramsOver.forward isAdmissible_forward (n := ⦋1⦌)
    (ComposableArrows.mk₁ (foldMap φA φB)))).1

/-- The chain of the module of the fold is the fold. -/
theorem chain_foldModule : CommutativeModuleSimplex.chain (foldModule hS Φ hΦ hpure φA φB) =
    SSet.yonedaEquiv.symm foldChain.{u + 2} :=
  chain_toModules_forward (isTerminalBasePoint hS) Φ hΦ (isAdmissible_units hS)
    (isAdmissible_pushDiagram hS) _ _ isAdmissible_forward _ (foldMap_toFinPtd φA φB)

/-- **On the cone of the bar construction the module of the fold is given by the forward
correspondences of the tuples of the bar construction.** -/
theorem foldBarCone_toNerve_moduleMap
    (he : CommutativeModuleSimplex.chain (foldModule hS Φ hΦ hpure φA φB) =
      SSet.yonedaEquiv.symm foldChain.{u + 2}) :
    nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve (foldModule hS Φ hΦ hpure φA φB) he =
      largeTupleChains (coneTuples hS φA φB) ≫
        spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫ Φ := by
  refine (congrArg (nerveMap foldBarCone ≫ ·) (toNerve_toModules_forward
    (isTerminalBasePoint hS) (quasicategory_sheaves (S := S)) Φ hΦ (isAdmissible_units hS)
    (isAdmissible_pushDiagram hS) _ _ isAdmissible_forward _ (foldMap_toFinPtd φA φB) he)).trans ?_
  rfl

/-- The tuples of the cone over the shape of the smaller universe. -/
abbrev smallConeTuples : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple (PerfectOver S) :=
  Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ coneTuples hS φA φB

end FieldTheoryResults.SurfaceTFT

end
