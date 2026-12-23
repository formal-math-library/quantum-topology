import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.FreeAdjunction
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.ExteriorTensor
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.PartialEvaluation
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Proofs.TensorClosure

/-!
# Sheaves on a fibre product as a relative tensor product

For perfect stacks, base change and generation of the sheaves on the fibre product by exterior
products make every exterior product exhibit these sheaves as the tensor product of the sheaves
on the factors over those on the base, in presentable stable infinity-categories (Ben-Zvi,
Francis and Nadler, Theorem 4.7).

The module family is assumed to be a coCartesian family of presentable stable symmetric monoidal
infinity-categories.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.isStableRelativeTensor_of_isExteriorProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hmod : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1}),
    (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
  (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)))
  {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)

include hq hsm hpres hst hmod hadj in
/-- **Every exterior product of sheaves on a fibre product of perfect stacks is a relative tensor
product**, given base change and that its values generate. -/
theorem isStableRelativeTensor_of_isExteriorProduct (hX₁ : IsPerfectArtinStack X₁)
    (hX₂ : IsPerfectArtinStack X₂) (hY : IsPerfectArtinStack Y)
    (hU : IsPerfectArtinStack (pathReplacement g))
    (hT : IsPerfectArtinStack (fibreProduct f g))
    (hbc : ∀ {G} (adj : InfinityCat.Adjunction (qcatPullback hq g) G) {G'}
      (adj' : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f g)) G'),
      IsExchangeEquivalence adj adj' (qcatPullback hq f)
        (qcatPullback hq (fibreProduct.snd f g)) (fibreProduct.pullbackTransformation f g))
    {P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P)
    (hgen : GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {s | ∃ (v : (functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g))) _⦋0⦌)
        (e : Edge (P.app _ v) s), IsInvertibleEdge e}) :
    IsStableRelativeTensor.{u} (associativeMonoidal (qcohProj Y))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X₁)) (monoidalPullback f))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (pathReplacement g)))
        (monoidalPullback (pathReplacement.proj g))) P := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hsY := isSymmetricMonoidal_qcohProj hq Y
  have hsX := isSymmetricMonoidal_qcohProj hq X₁
  have hsU := isSymmetricMonoidal_qcohProj hq (pathReplacement g)
  have hsT := isSymmetricMonoidal_qcohProj hq (fibreProduct f g)
  let p₁ := fibreProduct.fst f g
  let p₂ := fibreProduct.toPathReplacement f g
  have hm := fun {V W : Prestack k} (h : V ⟶ W) => isMonoidalFunctor_monoidalPullback hq h
  have hpc : ∀ {V W : Prestack k} (h : V ⟶ W),
      SSet.PreservesSmallColimits.{u} (underlyingPullback h) := fun h =>
    preservesSmallColimits_underlyingPullback hq h
      fun Z => (qcoh_stable_cocomplete hq.1 hpres hst hadj Z).2.2
  -- generators
  obtain ⟨hBg, hBs, -⟩ := underlying_inputs hq hpres hst hadj hX₁
  obtain ⟨hEg, hEs, -⟩ := underlying_inputs hq hpres hst hadj hT
  obtain ⟨hCg, -, hCd⟩ := leftModule_inputs hq hpres hst hadj (pathReplacement.proj g) hU
  obtain ⟨Sb, -, hSb, hSbgen⟩ := hBg.exists_generators
  obtain ⟨S, hSsmall, hSc, hSgen⟩ := hCg.exists_generators
  have := hBg.1
  have := hCg.1
  -- the linear adjunctions
  have hlY := (IsMonoidalFunctor.id (associativeMonoidal (qcohProj Y))).isLeftTensored_module
    (isDeltaMonoidal_associativeMonoidal _) (isDeltaMonoidal_associativeMonoidal _)
  have hlU := (hm (pathReplacement.proj g)).isLeftTensored_module
    (isDeltaMonoidal_associativeMonoidal _) (isDeltaMonoidal_associativeMonoidal _)
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj Y)).isCoCartesianFibration.1
  have := hlY.isCoCartesianFibration.1
  have := hlU.isCoCartesianFibration.1
  have hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal (qcohProj Y)) (𝟙 _)) :=
    quasicategory_of_innerFibration
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj Y)) (𝟙 _) ≫
        associativeMonoidal (qcohProj Y))
  have hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal (qcohProj (pathReplacement g)))
      (monoidalPullback (pathReplacement.proj g))) :=
    quasicategory_of_innerFibration
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (pathReplacement g)))
        (monoidalPullback (pathReplacement.proj g)) ≫ associativeMonoidal (qcohProj Y))
  obtain ⟨T, hTT⟩ := (qcohMonoidal hq (pathReplacement g)).exists_isTensorProduct_of_isPresentable
  -- the square of colours
  have hf₁ := isSymmetricMonoidalFunctor_pullback hq p₁
  have hf₂ := isSymmetricMonoidalFunctor_pullback hq p₂
  have hsq : monoidalPullback f ≫ monoidalPullback p₁ =
      monoidalPullback (pathReplacement.proj g) ≫ monoidalPullback p₂ := by
    rw [← monoidalPullback_comp, ← monoidalPullback_comp, toPathReplacement_proj]
  have he : entryColours (D := qcohMonoidal hq X₁) (monoidalPullback_proj f) ⋙
        colourPullback hq p₁ =
      entryColours (D := qcohMonoidal hq (pathReplacement g))
        (monoidalPullback_proj (pathReplacement.proj g)) ⋙ colourPullback hq p₂ := by
    have h₀ : (monoidalPullback f ≫ monoidalPullback p₁) ≫
        associativeMonoidal (qcohProj (fibreProduct f g)) = associativeMonoidal (qcohProj Y) := by
      rw [Category.assoc, monoidalPullback_proj, monoidalPullback_proj]
    exact (entryColours_comp_colourFunctor hf₁ (monoidalPullback_proj p₁)
      (Limits.pullback.lift_fst _ _ _) _ h₀ rfl).trans
        (entryColours_comp_colourFunctor hf₂ (monoidalPullback_proj p₂)
          (Limits.pullback.lift_fst _ _ _) _ h₀ hsq.symm).symm
  -- base change and the projection formula
  have hadjoint {V W : Prestack k} (h : V ⟶ W) (hV : IsPerfectArtinStack V)
      (hW : IsPerfectArtinStack W) : ∃ G, Nonempty (InfinityCat.Adjunction (qcatPullback hq h) G) :=
    exists_adjunction_underlyingPullback hq hpres hst hadj h hV.2.1.1 hW.2.1.1 hV hW
  obtain ⟨G, ⟨adj⟩⟩ := hadjoint g hX₂ hY
  obtain ⟨G', ⟨adj'⟩⟩ := hadjoint p₁ hT hX₁
  obtain ⟨G'', ⟨adj''⟩⟩ := hadjoint (pathReplacement.proj g) hU hY
  have := isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_pullback hq p₁) adj'
  have := isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj g)) adj''
  let adjD : colourPullback hq p₁ ⊣ (colourPullback hq p₁).rightAdjoint :=
    CategoryTheory.Adjunction.ofIsLeftAdjoint _
  have : (entryColours (D := qcohMonoidal hq (pathReplacement g))
      (monoidalPullback_proj (pathReplacement.proj g))).IsLeftAdjoint := by
    rw [← assocColours_comp_colourPullback hq (pathReplacement.proj g)]
    have : (assocColours (qcohMonoidal hq Y)).IsEquivalence := isEquivalence_assocColours _
    infer_instance
  let adjg := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (entryColours (D := qcohMonoidal hq (pathReplacement g))
      (monoidalPullback_proj (pathReplacement.proj g)))
  have hex := isIso_exchangeMap_entryColours hq f g adj adj' (hbc adj adj') adjg adjD he
  have hpf := satisfiesProjectionFormula_pullback hq hsm hpres hst hmod hadj p₁ hT hX₁ adj'
  have : ∀ X Y, IsIso (adjD.projectionMap X Y) := fun X Y =>
    isIso_projectionMap (isSymmetricMonoidalFunctor_pullback hq p₁) adj' hpf adjD X Y
  refine InfinityCat.IsExteriorProduct.isStableRelativeTensor_of_free (𝒜 := qcohMonoidal hq Y)
    (B := qcohMonoidal hq X₁) (C := qcohMonoidal hq (pathReplacement g))
    (E := qcohMonoidal hq (fibreProduct f g)) (bf := pullback p₁) (cf := pullback p₂) hP
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _) hf₁ hf₂
    (isBalancedCocontinuous_of_isExteriorProduct f g hq
      (isPresentablySymmetricMonoidal_qcoh hq hsm hpres hst hmod hadj hT.2.1) (hpc _) (hpc _) hP)
    hBg hBs hSb (DetectsInvertible.of_smallColimitClosure hSbgen) hEg hEs
    (generatesUnderColimits_of_smallColimitClosure hSgen) hSc
    (isCardinalCompact_exteriorProduct hq hpres hst hadj f g hX₁ hU hT hP) hgen
    (hM := hM) (hN := hN) (fun n hn => ?_) adjg adjD he
  have hn' := (hCd n).1 (hSc n hn)
  obtain ⟨-, F, G₁, hF, hG, adjL, hL, -, hFc, hGc⟩ :=
    exists_free_linearAdjunction_pullback hq hsm hpres hst hmod hadj (pathReplacement.proj g) hU hY
      hTT (hM := hM) (hN := hN) hn'
  obtain ⟨n', hp⟩ :=
    (isDualisable_iff_exactPairing (C := qcohMonoidal hq (pathReplacement g))).1 hn'
  exact ⟨n', F, G₁, adjL, hL, hp, hFc, hGc⟩

end DerivedGeometry.Prestack.fibreProduct
