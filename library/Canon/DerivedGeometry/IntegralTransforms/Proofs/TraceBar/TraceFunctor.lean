import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.EnvelopingAction
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.ConeFunctor
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.HochschildTrace
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.FoldModel
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap

/-!
# The exterior product exhibits the trace

Let `P` be a product over `S` of two copies of a perfect stack `X`, and `R` the product over `P` of
two stacks `A` and `B` that are equivalent to `X` by the diagonal.  The sheaves on `P`, acting on
those on `X`, are the enveloping algebra of the algebra of sheaves on `X`, and the exterior product
of sheaves on `A` and on `B` exhibits the sheaves on `R` as its trace.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.

## Main results

* `FurtherNotions.TraceBar.exists_traceCone`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open FurtherNotions.BimoduleTuples FurtherTheory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.TraceBar

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The object that underlies the algebra of a map of operads. -/
theorem commutativeAlgebraForget_algebraOfOperadMap {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : NFin.{u} ⟶ V} (hs : IsOperadMap (𝟙 NFin.{u}) q s) :
    ((commutativeAlgebraForget q).app _ (algebraOfOperadMap hs)).1 =
      s.app (op ⦋0⦌) (nerveEquiv.symm (FinPtd.of 1)) :=
  evalVertex_homVertexEquiv s (NFin.pt 1)

/-- Maps out of the chains of two functors agree at objects with the same value. -/
theorem chains_app_eq {J J' : Type (u + 2)} [Category.{0} J] [Category.{0} J'] {Z : SSet.{u + 2}}
    (F : nerve (PointedTuple (PerfectOver S)) ⟶ Z) {G : J ⥤ PointedTuple (PerfectOver S)}
    {G' : J' ⥤ PointedTuple (PerfectOver S)} {j : J} {j' : J'} (h : G.obj j = G'.obj j') :
    (chains G ≫ F).app (op ⦋0⦌) (nerveEquiv.symm j) =
      (chains G' ≫ F).app (op ⦋0⦌) (nerveEquiv.symm j') :=
  congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ h)

section Apex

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
  {P : PerfectOver S} (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left}
  (φA : R ⟶ A) (φB : R ⟶ B)

/-- The apex of the cone of modules is the algebra of the sheaves on `R`. -/
theorem cone_apex : (cone hS Φ hΦ hpure hP φA φB).app _ barConeApex =
    ((commutativeAlgebraForget _).app _
      (constantAlgebra hS Φ hΦ hpure ((overBase P).obj R))).1 := by
  have h : (coneOverBase hP φA φB).obj (Join.right 0) = singleTuple ((overBase P).obj R) :=
    congrArg (PointedTuple.mapFunctor (overBase P)).obj (coneTuples_obj_right hP φA φB 0)
  exact (chains_app_eq (tupleModules hS Φ hΦ hpure) h).trans
    (commutativeAlgebraForget_algebraOfOperadMap
      (isOperadMap_chains_everywhere hS Φ hΦ hpure ((overBase P).obj R))).symm

end Apex

variable {X P : PerfectOver S} {δ : X ⟶ P} {φ₁ φ₂ : P ⟶ X} (h₁ : δ ≫ φ₁ = 𝟙 X)
  (h₂ : δ ≫ φ₂ = 𝟙 X) (hprod : IsProductOver φ₁.hom φ₂.hom) {A B R : PerfectOver P.obj.left}
  {φA : R ⟶ A} {φB : R ⟶ B} (hR : IsProductOver φA.hom φB.hom) (c : overDiagonal δ ⟶ R)
  (ha : equivalencesOverBase P (c ≫ φA)) (hb : equivalencesOverBase P (c ≫ φB))

include h₁ h₂ hprod hR ha hb in
/-- **The trace of the sheaves on `X` is the algebra of the sheaves on `R`**, by the exterior
product, and their enveloping algebra consists of the sheaves on `P`. -/
theorem exists_traceCone (hS : IsPerfectQC S) :
    ∃ (D : (commutativeAlgebras PrLTensor.proj.{u, u + 1}) _⦋0⦌)
      (d : catElements (PrLTensor.algebraDiagram D) ⟶ QCTensor S)
      (H L : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj D)) _⦋0⦌),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram D) (qcProj S) d ∧
      IsAlgebraOver D H (qcProj X.obj.left) (d ≫ qcPullback X.obj.hom) ∧
      IsAlgebraOver D L (qcProj R.obj.left) (d ≫ qcPullback (R.obj.hom ≫ P.obj.hom)) ∧
      (∃ (_ : IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj D)) (N : _),
        IsRegularBimodule _ (onIntervals (isOperadMap_underlyingAssociative H)) N ∧
          IsModuleCategory (moduleDiagram _ (forgetLinear D) N.1)
            (associativeMonoidal (qcProj P.obj.left))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X.obj.left))
              (qcMonoidalPullback δ.hom.left))) ∧
      ∀ Q, IsExteriorProduct (associativeMonoidal (qcProj A.obj.left))
          (associativeMonoidal (qcProj B.obj.left)) (associativeMonoidal (qcProj R.obj.left))
          (qcMonoidalPullback A.obj.hom) (qcMonoidalPullback B.obj.hom)
          (qcMonoidalPullback φA.hom.left) (qcMonoidalPullback φB.hom.left)
          (associativeMonoidal (qcProj P.obj.left)) Q →
        IsStableRelativeTensor.{u} (associativeMonoidal (qcProj P.obj.left))
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj A.obj.left))
            (qcMonoidalPullback A.obj.hom))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj B.obj.left))
            (qcMonoidalPullback B.obj.hom)) Q →
        ∃ c, IsHochschildTrace (commutativeModulesOver.proj PrLTensor.proj D)
          (underlyingAssociative _ H) c ∧
          c.app _ barConeApex = ((commutativeAlgebraForget _).app _ L).1 ∧
          IsBarModel (c ≫ forgetLinear D) (associativeMonoidal (qcProj P.obj.left))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj A.obj.left))
              (qcMonoidalPullback A.obj.hom))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj B.obj.left))
              (qcMonoidalPullback B.obj.hom)) Q := by
  obtain ⟨Φ₀, Φ, hΦ₀, hΦ, -, hΦF, hpure⟩ :=
    exists_sheafOperadLift (U := PerfectOver.forget S) PerfectOver.isPerfectQC
  have hY : ∀ Y : PerfectOver S,
      (PerfectOver.forget S).map ((isTerminalBasePoint hS).from Y) = Y.obj.hom := fun Y =>
    (Category.comp_id _).symm.trans (Over.w ((isTerminalBasePoint hS).from Y).hom)
  obtain ⟨d, hd, hX, hL⟩ :=
    exists_isAlgebraOver_constantAlgebra hS Φ hΦ hpure (toBase R ≫ φ₁) hΦ₀ hΦF
  rw [hY] at hX hL
  have hH := isOperadMap_underlyingAssociative (constantAlgebra hS Φ hΦ hpure X)
  obtain ⟨hq, hM⟩ := exists_isModuleCategory_constantAlgebra hS Φ hΦ hpure
    hasTransports_prLTensor.{u}
    ((onIntervals_comp_fst hH).trans (cutNerve_comp_underlyingAssociative _)) h₁ h₂
    (sendsProductsToCoCartesian hS Φ hΦ hpure hΦ₀ hΦF) hprod hΦ₀ hΦF
  refine ⟨baseAlgebra hS Φ hΦ hpure, d, constantAlgebra hS Φ hΦ hpure X,
    constantAlgebra hS Φ hΦ hpure ((overBase P).obj R), hd, hX, hL, ⟨hq, hM⟩,
    fun Q hQ hT => ⟨cone hS Φ hΦ hpure P.property φA φB, ?_, ?_, ?_⟩⟩
  · exact isHochschildTrace_cone h₁ h₂ hS Φ hΦ hpure hΦ₀ hΦF P.property hprod hR c ha hb
  · exact cone_apex hS Φ hΦ hpure P.property φA φB
  · exact isBarModel_cone hS Φ hΦ hpure hΦ₀ hΦF P.property φA φB hQ hT

end FurtherNotions.TraceBar

end
