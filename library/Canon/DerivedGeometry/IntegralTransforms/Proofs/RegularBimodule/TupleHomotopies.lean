import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ForwardAlgebras
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.ProductEdges
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.ClosedValue
import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.FurtherNotions.AssociatedMap.Actions
import Canon.Lemmas.FurtherNotions.BimoduleTuples.Levels

/-!
# Transformations of tuples and the diagrams of their modules

A transformation between two functors to tuples of perfect stacks over `S` gives a homotopy of maps
to the modules over the sheaves on `S`.  Its diagram of infinity-categories is the strict diagram of
the sheaves on the tuples.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions and results

* `FurtherNotions.BimoduleTuples.homotopy`: the homotopy of a transformation of tuples.
* `FurtherNotions.BimoduleTuples.areNaturallyEquivalent_homotopy`: its diagram is the strict one.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.BimoduleTuples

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
  {J : Type (u + 2)} [Category.{0} J]

/-- The chains of tuples of a functor. -/
def chains (G : J ⥤ PointedTuple (PerfectOver S)) :
    nerve J ⟶ nerve (PointedTuple (PerfectOver S)) where
  app n := ↾fun a => (show ComposableArrows J n.unop.len from a) ⋙ G
  naturality _ _ _ := rfl

variable {G₀ G₁ : J ⥤ PointedTuple (PerfectOver S)} (α : G₀ ⟶ G₁)

/-- The homotopy of maps to modules of a transformation of tuples. -/
def homotopy : nerve J ⊗ Δ[1] ⟶
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}) :=
  KanExtension.timesJoin J 1 ≫ chains (levels α) ≫ tupleModules hS Φ hΦ hpure

/-- The homotopy starts at the source. -/
theorem ι₀_homotopy :
    ι₀ ≫ homotopy hS Φ hΦ hpure α = chains G₀ ≫ tupleModules hS Φ hΦ hpure :=
  rfl

/-- The homotopy ends at the target. -/
theorem ι₁_homotopy :
    ι₁ ≫ homotopy hS Φ hΦ hpure α = chains G₁ ≫ tupleModules hS Φ hΦ hpure :=
  rfl

/-- The homotopy lies over the transformation of positions. -/
theorem homotopy_proj : homotopy hS Φ hΦ hpure α ≫ baseProj hS Φ hΦ hpure =
    nerveHomotopy (Functor.whiskerRight α toFinPtd) := by
  have h : tupleModules hS Φ hΦ hpure ≫ baseProj hS Φ hΦ hpure =
      spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫
        correspondencesProj S :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (moduleMap_proj hS Φ hΦ hpure))
  refine (congrArg (fun r => KanExtension.timesJoin J 1 ≫ chains (levels α) ≫ r) h).trans ?_
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg (fun L : J × Fin 2 ⥤ FinPtd.{u + 2} =>
    (show ComposableArrows (J × Fin 2) n.unop.len from (KanExtension.timesJoin J 1).app n x) ⋙ L)
    ((levels_comp α toFinPtd).trans (levels_eq _))

/-- The component of the homotopy at an index is the map of tuples. -/
theorem homotopy_component (j : J) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j : (nerve J) _⦋0⦌)) (𝟙 Δ[1]) ≫
      homotopy hS Φ hΦ hpure α) =
      (tupleModules hS Φ hΦ hpure).app _ (nerve.edgeMk (α.app j)).edge := by
  refine (SSet.yonedaEquiv_comp _ _).trans (congrArg ((tupleModules hS Φ hΦ hpure).app _) ?_)
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine (congrArg (· ≫ α.app j) (G₀.map_id j)).trans ?_
  exact ((Category.id_comp (𝟙 _ ≫ α.app j ≫ 𝟙 _)).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

variable {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

/-- The presentable infinity-categories under modules over the sheaves on `S`. -/
abbrev toPresentable :
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) : SSet.{u + 2}) ⟶
      PrLTensor.{u, u + 1} :=
  Subcomplex.ι _ ≫ commutativeModules.forget PrLTensor.proj.{u, u + 1}

include hΦ₀ hΦF in
/-- The infinity-categories of the modules of tuples are the sheaves on them. -/
theorem areNaturallyEquivalent_tupleModules :
    AreNaturallyEquivalent (tupleModules hS Φ hΦ hpure ≫ toPresentable hS Φ hΦ hpure ≫
        PrLTensor.inclusion ≫ CatInftyTimes.product)
      (spanDiagramsOver.forwardDiagram (quasicategory_sheaves (S := S))) := by
  have : Quasicategory CatInfty.{u + 1} := Straightening.quasicategory_catInfty
  have h := areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_trans
    (areNaturallyEquivalent_iff_natEquiv.1 (hΦF.comp_left
      (spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)))))
    (spanDiagramsOver.natEquiv_forwardCorrespondences quasicategory_sheaves hΦ₀))
  rw [← moduleMap_baseForget hS Φ hΦ hpure] at h
  exact h

include hΦ₀ hΦF in
/-- **The diagram of a transformation of tuples is the strict diagram of the sheaves on them.** -/
theorem areNaturallyEquivalent_homotopy {I : Type (u + 1)} [Category.{0} I] (c : I ⥤ J) :
    AreNaturallyEquivalent
      ((LeftStraighten.Family.uliftTensorIso (nerve I) ⦋1⦌).inv ≫ liftedNerveMap c ▷ Δ[1] ≫
        homotopy hS Φ hΦ hpure α ≫ toPresentable hS Φ hΦ hpure ≫ PrLTensor.inclusion ≫
          CatInftyTimes.product)
      (SSet.uliftFunctor.{u + 2, u + 1}.map (KanExtension.timesJoin I 1) ≫
        strictDiagram (c.prod (𝟭 (Fin 2)) ⋙ levels α ⋙
          catObjFunctor (sheaves S) quasicategory_sheaves)) :=
  (areNaturallyEquivalent_tupleModules hS Φ hΦ hpure hΦ₀ hΦF).comp_left
    ((LeftStraighten.Family.uliftTensorIso (nerve I) ⦋1⦌).inv ≫ liftedNerveMap c ▷ Δ[1] ≫
      KanExtension.timesJoin J 1 ≫ chains (levels α))

end FurtherNotions.BimoduleTuples

end
