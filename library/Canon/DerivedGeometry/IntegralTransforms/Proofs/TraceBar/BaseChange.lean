import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.Along
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.Tuples
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.FoldModel
import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.FoldCone

/-!
# Sheaves on products over a stack as colimits over the base

Let `P` be a perfect stack over `S`.  A map from correspondences of tuples of perfect stacks over
`S` to presentable infinity-categories is also one from those over `P`.  So for a product `R` of two
stacks `A` and `B` over `P` the sheaves on the tuples `(A, P, …, P, B)`, as tuples over `S`, have
those on `R` as a colimit.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main results

* `FurtherNotions.TraceBar.isColimitOver_coneTuples`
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

/-- The correspondences over a perfect stack `P` over `S` are correspondences over `S`. -/
def alongBase (P : PerfectOver S) : correspondences P.obj.left ⟶ correspondences S :=
  spanDiagramsOver.along (PointedTuple.mapFunctor (overBase P)) (sheaves S) PointedTuple.toFinPtd

variable (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))
  {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)
  {P : PerfectOver S}

include hΦ in
theorem alongBase_comp_proj : (alongBase P ≫ Φ) ≫ PrLTensor.proj = correspondencesProj P.obj.left :=
  (Category.assoc _ _ _).trans (congrArg (alongBase P ≫ ·) hΦ)

include hpure in
/-- Pure projections of tuples over `P` go to coCartesian edges. -/
theorem isCoCartesianEdge_alongBase (e : (correspondences P.obj.left) _⦋1⦌)
    (hi : NFin.IsInertEdge ((correspondencesProj P.obj.left).app _ e))
    (h : ∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h)))
    (h' : ∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) :
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} ((alongBase P ≫ Φ).app _ e) :=
  hpure ((alongBase P).app _ e) hi
    (fun hx hl => by
      have := h hx hl
      exact inferInstanceAs (IsIso ((PointedTuple.mapFunctor (overBase P)).map _)))
    fun hx i j hij => by
      have := h' hx i j hij
      exact inferInstanceAs (IsIso ((overBase P).map _))

include hΦ₀ in
/-- The sheaves on tuples over `P` are those on them over `S`. -/
theorem natEquiv_alongBase : NatEquiv (firstVertex (correspondences P.obj.left) ≫ alongBase P ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves P.obj.left) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _) :=
  spanDiagramsOver.natEquiv_along (PointedTuple.mapFunctor (overBase P)) quasicategory_sheaves hΦ₀

include hΦ hpure hΦ₀ hΦF in
/-- **The sheaves on the tuples `(A, P, …, P, B)` have those on a product over `P` as a colimit**,
as presentable infinity-categories. -/
theorem isColimitOver_coneTuples (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left}
    (φA : R ⟶ A) (φB : R ⟶ B) (hprod : IsProductOver φA.hom φB.hom) :
    NerveCone.IsColimitOver PrLTensor.proj.{u, u + 1}
      (largeTupleChains (coneTuples hP φA φB ⋙ PointedTuple.mapFunctor (overBase P)) ≫
        spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫ Φ) := by
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  have hΦ' := alongBase_comp_proj Φ hΦ (P := P)
  have hpure' := isCoCartesianEdge_alongBase Φ hpure (P := P)
  have h := sendsProductsToCoCartesian hP (alongBase P ≫ Φ) hΦ' hpure' (natEquiv_alongBase hΦ₀)
    (hΦF.comp_left (alongBase P)) (foldMap φA φB) (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) rfl rfl
    Fin.zero_ne_one (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)
    (fun j' => Subsingleton.elim (α := Fin 1) _ _) hprod
  have key := commutativeModulesOver.isColimitOver_foldBarCone_of_isCoCartesianEdge
    isCompatibleWithColimitsOfShape_nDelta_prLTensor _
    (chain_foldModule hP (alongBase P ≫ Φ) hΦ' hpure' φA φB) h
  rw [foldBarCone_toNerve_moduleMap] at key
  exact key

end FurtherNotions.TraceBar

end
