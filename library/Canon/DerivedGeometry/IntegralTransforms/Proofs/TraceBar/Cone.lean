import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.TupleHomotopies
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.BaseChange
import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.BarCone

/-!
# Sheaves on products over a stack as colimits of modules over the base

Let `P` be a perfect stack over `S`, and `R` a product of two stacks `A` and `B` over `P`.  The
sheaves on the tuples `(A, P, …, P, B)` and on `R` form a cone of modules over the sheaves on `S`,
and this is a colimit cone.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main definitions and results

* `FurtherNotions.TraceBar.cone`
* `FurtherNotions.TraceBar.isColimitOver_cone`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SemiInertOver
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open FurtherNotions.BimoduleTuples
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.TraceBar

variable {k : Type u} [CommRing k] {S : Prestack k}

section Tuples

variable {P : PerfectOver S} (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left}
  (φA : R ⟶ A) (φB : R ⟶ B)

/-- The tuples `(A, P, …, P, B)` with their apex `R`, as tuples over `S`. -/
abbrev coneOverBase : Join (DeltaN.{u + 2} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple (PerfectOver S) :=
  coneTuples hP φA φB ⋙ PointedTuple.mapFunctor (overBase P)

/-- The positions of the cone of the bar construction below the fold. -/
abbrev conePositions : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{u} :=
  foldBarCone ⋙ ObjectProperty.ι _ ⋙ Comma.snd foldChain (𝟭 FinPtd.{u})

end Tuples

/-- The map to the apex forgets no position. -/
theorem conePositions_map_edge_ne_none (X : (DeltaN.{u} 1)ᵒᵖ)
    (i : Fin (conePositions.obj (Join.left X)).card) :
    conePositions.map (Join.edge X (0 : Fin 1)) i ≠ none := by
  have h : conePositions.map (Join.edge X (0 : Fin 1)) = (foldBarToTop X).hom.right :=
    congrArg (fun g => g.hom.right) (Category.comp_id (foldBarToTop X))
  rw [h]
  exact Option.some_ne_none _

variable (hS : IsPerfectQC S) (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))

/-- The modules of a functor to tuples lie over its positions. -/
theorem chains_tupleModules_proj {J : Type (u + 2)} [Category.{0} J]
    (G : J ⥤ PointedTuple (PerfectOver S)) :
    (chains G ≫ tupleModules hS Φ hΦ hpure) ≫ baseProj hS Φ hΦ hpure = nerveMap (G ⋙ toFinPtd) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => baseProj_tupleModules hS Φ hΦ hpure _

variable {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)
  {P : PerfectOver S} (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left}
  (φA : R ⟶ A) (φB : R ⟶ B)

/-- The cone of modules over the sheaves on `S` of the tuples `(A, P, …, P, B)`, with the sheaves on
`R` at its apex. -/
def cone : nerve (Join (DeltaN.{u + 2} 1)ᵒᵖ (Fin 1)) ⟶
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}) :=
  chains (coneOverBase hP φA φB) ≫ tupleModules hS Φ hΦ hpure

/-- The cone lies over the positions. -/
theorem cone_proj : cone hS Φ hΦ hpure hP φA φB ≫ baseProj hS Φ hΦ hpure =
    nerveMap conePositions :=
  chains_tupleModules_proj hS Φ hΦ hpure _

/-- The underlying infinity-categories of the cone. -/
theorem cone_toPresentable : cone hS Φ hΦ hpure hP φA φB ≫ toPresentable hS Φ hΦ hpure =
    largeTupleChains (coneOverBase hP φA φB) ≫
      spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫ Φ := by
  have h := moduleMap_forget hS Φ hΦ hpure
  exact (Category.assoc _ _ _).trans (congrArg (chains (coneOverBase hP φA φB) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)))

include hΦ₀ hΦF in
/-- **The cone of modules is a colimit cone.** -/
theorem isColimitOver_cone (hprod : IsProductOver φA.hom φB.hom) :
    NerveCone.IsColimitOver (baseProj hS Φ hΦ hpure) (cone hS Φ hΦ hpure hP φA φB) := by
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  refine commutativeModulesOver.isColimitOver_of_forget
    isCompatibleWithColimitsOfShape_nDelta_prLTensor _ (cone_proj hS Φ hΦ hpure hP φA φB)
    (fun X => DeltaN.barNum X.unop) (fun f i => DeltaN.cut_bar_map f.unop i)
    conePositions_map_edge_ne_none ⟨fun a b => Subsingleton.elim (α := Fin 1) a b⟩ ?_
  rw [cone_toPresentable]
  exact isColimitOver_coneTuples Φ hΦ hpure hΦ₀ hΦF hP φA φB hprod

end FurtherNotions.TraceBar

end
