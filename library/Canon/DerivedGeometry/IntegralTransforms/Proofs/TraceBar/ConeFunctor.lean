import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.Cone
import Canon.InfinityCat.EnvelopingAlgebra.TraceFunctor

/-!
# The exterior product is the cone of sheaves

Let `P` be a perfect stack over `S`, and `R` a product of two stacks `A` and `B` over `P`.  The
exterior product of the pullbacks to `R` is the functor of the cone of modules of the tuples
`(A, P, …, P, B)` over `R`.

## Main results

* `FurtherNotions.TraceBar.isBarModel_cone`
-/

universe w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SemiInertOver
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open FurtherNotions.BimoduleTuples
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.TraceBar

/-- The functor of a model of a cone is its cone. -/
theorem isConeFunctor_of_isBarModel
    {C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}}
    {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {Q : pullback r l ⟶ T}
    (h : IsBarModel C p r l Q) : IsConeFunctor C p r l Q := by
  obtain ⟨-, f, hf, ⟨R, hR, hapex, hcompat⟩, -⟩ := h
  exact ⟨f, R, hf, fun e he => hR e ((isCoCartesianEdge_iff_isTransportEdge _).1 he), hapex,
    hcompat⟩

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
  {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)
  {P : PerfectOver S} (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left}
  (φA : R ⟶ A) (φB : R ⟶ B)

include hΦ₀ hΦF in
/-- **The exterior product is the functor of the cone of modules**, and the two members of the cone
over `[0]` are the sheaves on `A` and on `B`. -/
theorem isBarModel_cone
    {Q : functorBar (associativeMonoidal (qcProj A.obj.left))
        (associativeMonoidal (qcProj B.obj.left))
        (qcMonoidalPullback A.obj.hom) (qcMonoidalPullback B.obj.hom) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj R.obj.left)) : SSet.{u + 1})}
    (hQ : IsExteriorProduct (associativeMonoidal (qcProj A.obj.left))
      (associativeMonoidal (qcProj B.obj.left)) (associativeMonoidal (qcProj R.obj.left))
      (qcMonoidalPullback A.obj.hom) (qcMonoidalPullback B.obj.hom)
      (qcMonoidalPullback φA.hom.left) (qcMonoidalPullback φB.hom.left)
      (associativeMonoidal (qcProj P.obj.left)) Q)
    (hT : IsStableRelativeTensor.{u} (associativeMonoidal (qcProj P.obj.left))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj A.obj.left))
        (qcMonoidalPullback A.obj.hom))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj B.obj.left))
        (qcMonoidalPullback B.obj.hom)) Q) :
    IsBarModel (cone hS Φ hΦ hpure hP φA φB ≫ toPresentable hS Φ hΦ hpure)
      (associativeMonoidal (qcProj P.obj.left))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj A.obj.left))
        (qcMonoidalPullback A.obj.hom))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj B.obj.left))
        (qcMonoidalPullback B.obj.hom)) Q := by
  have key : ∀ {a : A.obj.left ⟶ P.obj.left} {b : B.obj.left ⟶ P.obj.left},
      toBasePoint hP A = a → toBasePoint hP B = b →
      ∀ {Q : functorBar (associativeMonoidal (qcProj A.obj.left))
          (associativeMonoidal (qcProj B.obj.left)) (qcMonoidalPullback a) (qcMonoidalPullback b) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj R.obj.left)) : SSet.{u + 1})},
      IsExteriorProduct (associativeMonoidal (qcProj A.obj.left))
        (associativeMonoidal (qcProj B.obj.left)) (associativeMonoidal (qcProj R.obj.left))
        (qcMonoidalPullback a) (qcMonoidalPullback b)
        (qcMonoidalPullback φA.hom.left) (qcMonoidalPullback φB.hom.left)
        (associativeMonoidal (qcProj P.obj.left)) Q →
      IsStableRelativeTensor.{u} (associativeMonoidal (qcProj P.obj.left))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj A.obj.left))
          (qcMonoidalPullback a))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj B.obj.left))
          (qcMonoidalPullback b)) Q →
      IsBarModel (largeTupleChains (coneTuples hP φA φB) ≫
          spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := P.obj.left)) ≫
            alongBase P ≫ Φ)
        (associativeMonoidal (qcProj P.obj.left))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj A.obj.left))
          (qcMonoidalPullback a))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj B.obj.left))
          (qcMonoidalPullback b)) Q := by
    rintro _ _ rfl rfl Q hQ hT
    have hΦ' := alongBase_comp_proj Φ hΦ (P := P)
    have hpure' := isCoCartesianEdge_alongBase Φ hpure (P := P)
    obtain ⟨R, hR, hapex, hcompat⟩ := exists_foldRetraction hP φA φB hQ
    have hf := isClassifyingEquivalence_barClassifier hP φA φB
    obtain ⟨a, b, ha, hb, hh⟩ := exists_barEnds hP φA φB hf.2.1
    have h := isBarModel_of_strictModel hP (alongBase P ≫ Φ) hΦ' hpure' (natEquiv_alongBase hΦ₀)
      (hΦF.comp_left (alongBase P)) φA φB (chain_foldModule hP (alongBase P ≫ Φ) hΦ' hpure' φA φB)
      hT hf hR hapex hcompat ha hb hh
    rw [foldBarCone_toNerve_moduleMap] at h
    exact h
  rw [cone_toPresentable]
  exact key (toBasePoint_eq hP A) (toBasePoint_eq hP B) hQ hT

end FurtherNotions.TraceBar

end
