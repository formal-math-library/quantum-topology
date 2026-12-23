import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.BackwardLegs
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.OperadLift
import Canon.Bridge.Proofs.IntegralTransform.Surface.TupleMultilinear
import Canon.Lemmas.IntegralTransform.Surface.TupleSheavesComparison
import Canon.Lemmas.IntegralTransform.Surface.TupleSheaves

/-!
# Correspondences of perfect stacks act on their sheaves

Let `C` be a category of perfect stacks, such as those over a base.  The admissible
correspondences of tuples in `C` map to the operad of presentable infinity-categories
over pointed finite sets: a tuple goes to the sheaves on its entries, a correspondence to pullback
with tensor product followed by pushforward, which preserves colimits as the stacks are perfect.

See more: Ben-Zvi–Francis–Nadler (2010), Proposition 3.10 and Theorem 4.7.

## Main definitions and results

* `DerivedGeometry.SurfaceTFT.sheavesObj`: the presentable infinity-category of a perfect stack.
* `DerivedGeometry.SurfaceTFT.exists_sheafOperadLift`: the map to the operad.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent

noncomputable section

namespace DerivedGeometry.SurfaceTFT

open Prestack

variable {k : Type u} [CommRing k]

/-- The presentable infinity-category of sheaves on a perfect stack. -/
abbrev sheavesObj {Y : Prestack k} (hY : IsPerfectQC Y) : PresentableObj.{u, u + 1} :=
  ⟨(QC Y : SSet.{u + 1}), hY.compact.1.1,
    @IsCompactlyGenerated.isPresentable _ hY.compact.1.1 hY.compact.1⟩

variable {C : Type (u + 2)} [Category.{u + 1} C] (U : C ⥤ Prestack k)

/-- The sheaves on tuples in `C`. -/
abbrev tupleSheavesOf : PointedTuple C ⥤ SSet.{u + 1} :=
  PointedTuple.mapFunctor U ⋙ tupleSheaves k

variable {U}

/-- **The correspondences of perfect stacks map to the operad of presentable infinity-categories.**
A tuple goes to the sheaves on its entries and pure projections to coCartesian edges. -/
theorem exists_sheafOperadLift (hU : ∀ Y, IsPerfectQC (U.obj Y)) :
    ∃ (Φ₀ : spanDiagramsOver (tupleSheavesOf U) PointedTuple.toFinPtd ⟶ CatInfty.{u + 1})
      (Φ : spanDiagramsOver (tupleSheavesOf U) PointedTuple.toFinPtd ⟶
        PrLTensor.{u, u + 1}),
      NatEquiv (firstVertex _ ≫ Φ₀)
        (diagram (spanDiagramsOver.sectionsFunctor (tupleSheavesOf U) PointedTuple.toFinPtd)
          fun _ => spanDiagrams.quasicategory_sectionsFunctor
            (fun X => quasicategory_tupleSheaves (isCoCartesianFamily_simplicialModuleFamilyProj k)
              ((PointedTuple.mapFunctor U).obj X)) _) ∧
      Φ ≫ PrLTensor.proj =
        (spanDiagramsOver.proj (tupleSheavesOf U) PointedTuple.toFinPtd :
          spanDiagramsOver (tupleSheavesOf U) PointedTuple.toFinPtd ⟶ NFin.{u + 2}) ∧
      (∀ x, Φ.app (op ⦋0⦌) x = PrLTensor.object
        (fun i => sheavesObj (hU ((x.1.1.1.obj SpanShape.firstPoint).obj i)))) ∧
      AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀ ∧
      ∀ e : (spanDiagramsOver (tupleSheavesOf U) PointedTuple.toFinPtd) _⦋1⦌,
        NFin.IsInertEdge ((spanDiagramsOver.proj (tupleSheavesOf U) PointedTuple.toFinPtd :
          spanDiagramsOver (tupleSheavesOf U) PointedTuple.toFinPtd ⟶ NFin.{u + 2}).app _ e) →
        (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
          IsIso (e.1.1.1.map (homOfLE h))) →
        (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
          (j : Fin (e.1.1.1.obj y).index.card)
          (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
          IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
        IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e) := by
  let hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨hc⟩ := nonempty_tupleComparison_tupleSheaves hq
  have hF : ∀ X, Quasicategory ((tupleSheavesOf U).obj X) := fun X =>
    quasicategory_tupleSheaves hq ((PointedTuple.mapFunctor U).obj X)
  let V : C → PresentableObj.{u, u + 1} := fun Y => sheavesObj (hU Y)
  let ev : ∀ Y : C, (tupleSheavesOf U).obj ((PointedTuple.constant 1).obj (op Y)) ⟶ (V Y).carrier :=
    fun Y => hc.eval (U.obj Y)
  have hψ := hc.isEquivalence_piSSetLift_mapFunctor U
  refine spanDiagramsOver.exists_operadLift hF V ev (fun Y => hc.eval_isEquivalence _) hψ
    (fun f => hc.exists_isMultilinear U (fun Y => (sheavesObj (hU Y)).2) f) fun {X Y} b hb hex =>
      PointedTuple.exists_multilinear_rightAdjoint V ev hF hψ b hb hex fun i j h => ?_
  obtain ⟨G, ⟨adj⟩⟩ :=
    exists_adjunction_qcPullback hq (U.map (b.map i j h)) (hU (Y.obj j)) (hU (X.obj i))
  have e : (tupleSheavesOf U).map ((PointedTuple.constant 1).map (b.map i j h).op) ≫ ev (Y.obj j) =
      ev (X.obj i) ≫ InfinityCat.underlyingMap (qcPullback (U.map (b.map i j h)))
        (qcPullback_proj _) :=
    hc.eval_natural (U.map (b.map i j h))
  exact ⟨_, G, ⟨adj⟩, preservesSmallColimits_of_qcAdjunction hq _ adj (hU _) (hU _),
    e ▸ areNaturallyEquivalent_refl _⟩

end DerivedGeometry.SurfaceTFT

end
