import Canon.Bridge.Proofs.ClassicalLanglands.Mukai.ModelLinear
import Canon.ClassicalLanglands.Mukai.Proofs.StableDerived
import Canon.ClassicalLanglands.Mukai.Statements
import Canon.Lemmas.ClassicalLanglands.DerivedFamily
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Segal
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.Existence
import Canon.Lemmas.ClassicalLanglands.Mukai.Equivalence
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelLinearProjection

/-!
# Proof of Mukai's equivalence

The dual exists as the quotient by the kernel of the Mumford bundle of an ample bundle, families
of derived categories as localisations of tuples of K-flat complexes.  In any family the Poincaré
bundle is a kernel that is multiplicative in both variables and whose two direct images are the
origins shifted by `g`, so the formal inversion of kernels gives the equivalence and its
exchange of convolution and tensor product; linearity is the projection formula.

## Main results

* `AlgebraicGeometry.mukai_equivalence_proved`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Simplicial Opposite
  InfinityCat

noncomputable section

namespace AlgebraicGeometry

open Scheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- The statement, with fewer imports, finds the compactness of `Spec k` by this instance.
attribute [local instance high] IsArtinianScheme.toCompactSpace
  FiniteDimensional.finiteDimensional_self

set_option linter.auxLemma false in
/-- A proof of `mukai_equivalence`.

Route: existence and universality of the dual by `exists_isDualAbelianVariety`; the direct images
of the Poincaré bundle (Mumford) by `exists_edge_pushforward_fst_poincare` and
`exists_edge_pushforward_snd_poincare`; its multiplicativity (see-saw theorem, theorem of the cube)
by `exists_edge_pullback_whiskerLeft_mul` and `exists_edge_pullback_whiskerRight_mul`; flat base
change and the projection formula by `Scheme.IsDerivedQCohFamily.exists_kernelFunctors`; the
inversion and convolution formulas, and that bounded complexes with coherent cohomology correspond,
by `exists_integralFunctors_poincare`.  Departures: the derived categories are infinity-categories,
in a family that exists and is a coCartesian fibration by `Scheme.exists_isDerivedQCohFamily` and
`Scheme.IsDerivedQCohFamily.isCoCartesianFibration`, so stability is
`Scheme.isStableCategory_derivedQCoh_of_locallyOfFiniteType` and linearity over the field is
`Scheme.isBaseLinear_of_isIntegralFunctor` by
`Scheme.IsDerivedQCohFamily.satisfiesProjectionFormula`. -/
theorem mukai_equivalence_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A] (g : ℕ)
    (hg : topologicalKrullDim A.left = g) :
    (∃ (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B) (P : RigidifiedLineBundle η[A] B),
      IsDualAbelianVariety A B P ∧ P.IsTensorLaw ∧ IsAbelianVariety B ∧
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 A) (toUnit A ≫ η[B])).left).obj P.bundle.1 ≅
          SheafOfModules.unit A.left.ringCatSheaf)) ∧
    (∃ (E : SSet.{u + 1})
      (L : nerve (KFlatTuple (quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E)
      (q : E ⟶ operatorBase (quasicompactSeparated (Spec (CommRingCat.of k)))),
      IsDerivedQCohFamily (quasicompactSeparated (Spec (CommRingCat.of k))) L q) ∧
    ∀ (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsAbelianVariety B]
      (P : RigidifiedLineBundle η[A] B), IsDualAbelianVariety A B P → P.IsTensorLaw →
    ∀ (E : SSet.{u + 1})
      (L : nerve (KFlatTuple (quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E)
      (q : E ⟶ operatorBase (quasicompactSeparated (Spec (CommRingCat.of k)))),
      IsDerivedQCohFamily (quasicompactSeparated (Spec (CommRingCat.of k))) L q →
      InfinityCat.IsCoCartesianFibration q ∧
      let S : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨𝟙_ (Over (Spec (CommRingCat.of k))),
          ⟨mukai_equivalence._proof_1 k, mukai_equivalence._proof_2 k⟩⟩
      let X : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨A, ⟨mukai_equivalence._proof_3 k A, mukai_equivalence._proof_4 k A⟩⟩
      let Y : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨B, ⟨mukai_equivalence._proof_3 k B, mukai_equivalence._proof_4 k B⟩⟩
      let XY : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨A ⊗ B, ⟨mukai_equivalence._proof_5 k A B, mukai_equivalence._proof_6 k A B⟩⟩
      let XX : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨A ⊗ A, ⟨mukai_equivalence._proof_7 k A, mukai_equivalence._proof_8 k A⟩⟩
      let p₁ : XY ⟶ X := ObjectProperty.homMk (fst A B)
      let p₂ : XY ⟶ Y := ObjectProperty.homMk (snd A B)
      let r₁ : XX ⟶ X := ObjectProperty.homMk (fst A A)
      let r₂ : XX ⟶ X := ObjectProperty.homMk (snd A A)
      let m : XX ⟶ X := ObjectProperty.homMk μ[A]
      let neg : X ⟶ X := ObjectProperty.homMk ι[A]
      let a : X ⟶ S := ObjectProperty.homMk (toUnit A)
      let b : Y ⟶ S := ObjectProperty.homMk (toUnit B)
      ∃ (Φ : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y)
        (Ψ : (derivedQCoh q Y : SSet.{u + 1}) ⟶ derivedQCoh q X),
        (∃ c, IsSheafInDegree q L (X := XY) P.bundle.1 0 c ∧ IsIntegralFunctor q p₁ p₂ c Φ ∧
          IsIntegralFunctor q p₂ p₁ c Ψ) ∧
        InfinityCat.IsEquivalence Φ ∧
        SSet.IsStableCategory (derivedQCoh q X : SSet.{u + 1}) ∧
        SSet.IsStableCategory (derivedQCoh q Y : SSet.{u + 1}) ∧
        IsBaseLinear q a b Φ ∧
        (∃ N T, IsDerivedPullback q neg N ∧ IsShiftFunctor q L (-(g : ℤ)) T ∧
          InfinityCat.AreNaturallyEquivalentOver
            (SSet.stdSimplex.isTerminalObj₀.from (derivedQCoh q X : SSet.{u + 1}))
            (Φ ≫ Ψ) (N ≫ T)) ∧
        (∀ x, HasBoundedCoherentCohomology q L x ↔
          HasBoundedCoherentCohomology q L (Φ.app _ x)) ∧
        ∃ (G : (derivedQCoh q X : SSet.{u + 1}) ⊗ (derivedQCoh q X : SSet.{u + 1}) ⟶
            derivedQCoh q XX)
          (R : (derivedQCoh q XX : SSet.{u + 1}) ⟶ derivedQCoh q X)
          (T : (derivedQCoh q Y : SSet.{u + 1}) ⊗ (derivedQCoh q Y : SSet.{u + 1}) ⟶
            derivedQCoh q Y),
          IsExternalTensor q r₁ r₂ G ∧ IsDerivedPushforward q m R ∧ IsDerivedTensor q Y T ∧
            InfinityCat.AreNaturallyEquivalentOver
              (SSet.stdSimplex.isTerminalObj₀.from (derivedQCoh q Y : SSet.{u + 1}))
              (G ≫ R ≫ Φ) ((Φ ⊗ₘ Φ) ≫ T) := by
  refine ⟨exists_isDualAbelianVariety hg,
    (exists_isDerivedQCohFamily _).imp fun _ ⟨L, q, h, _⟩ => ⟨L, q, h⟩, ?_⟩
  intro B _ _ P hP hT E L q hq
  refine ⟨hq.isCoCartesianFibration, ?_⟩
  intro S X Y XY XX p₁ p₂ r₁ r₂ m neg a b
  have hfam := isDerivedQCohFamily_qcohFamily (Spec (CommRingCat.of k))
  obtain ⟨Φ, Ψ, ⟨c, hc, hΦ, hΨ⟩, heq, ⟨N, T, hN, hT, hshift⟩, hbdd, G, R, T', hG, hR, hT', hconv⟩ :=
    exists_integralFunctors_poincare (A := X) (B := Y) hfam hP hT hg
  have hlin : IsFamilyLinear (qcohFamily (Spec (CommRingCat.of k))) a b Φ :=
    isBaseLinear_of_isIntegralFunctor hfam.isCoCartesianFibration hfam.isDeltaMonoidal
      (ObjectProperty.hom_ext _ (toUnit_unique _ _))
      (have := (quasicompactSeparated_left XY).1
        have := (quasicompactSeparated_left XY).2
        have := (quasicompactSeparated_left Y).1
        have := (quasicompactSeparated_left Y).2
        hfam.satisfiesProjectionFormula p₂) hΦ
  have sq : IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom := IsPullback.of_hasPullback _ _
  have sr : IsPullback r₁.hom.left r₂.hom.left X.obj.hom X.obj.hom := IsPullback.of_hasPullback _ _
  exact ⟨Φ, Ψ, ⟨c, isSheafInDegree_iff.2 hc, (isIntegralFunctor_iff sq).2 hΦ,
      (isIntegralFunctor_iff sq.flip).2 hΨ⟩, heq,
    isStableCategory_derivedQCoh_of_locallyOfFiniteType hfam X,
    isStableCategory_derivedQCoh_of_locallyOfFiniteType hfam Y, isBaseLinear_iff.2 hlin,
    ⟨N, T, isDerivedPullback_iff.2 hN, isShiftFunctor_iff.2 hT, hshift⟩,
    fun x => hasBoundedCoherentCohomology_iff.trans
      ((hbdd x).trans hasBoundedCoherentCohomology_iff.symm),
    G, R, T', (isExternalTensor_iff sr).2 hG, isDerivedPushforward_iff.2 hR,
    isDerivedTensor_iff.2 hT', hconv⟩

end AlgebraicGeometry
