import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.PerfectInputs
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeLinearAdjunction

/-!
# Free linear adjunctions of sheaves

For a map `h : X ⟶ Y` of perfect Artin stacks and a dualisable sheaf `c` on `X` the linear functor
`M ↦ h^* M ⊗ c` from the sheaves on `Y` to those on `X` has a linear right adjoint
`N ↦ h_* (c^∨ ⊗ N)` that preserves small colimits (Ben-Zvi–Francis–Nadler, proof of Theorem 4.7).

The module family is assumed to be a coCartesian family of presentable stable symmetric monoidal
infinity-categories.

## Main results

* `DerivedGeometry.Prestack.exists_free_linearAdjunction_pullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry.Prestack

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
  {X Y : Prestack k} (h : X ⟶ Y)

open leftModuleOfFunctor in
include hsm hpres hst hmod hadj in
/-- **The free linear adjunction of a dualisable sheaf along a map of perfect stacks.** -/
theorem exists_free_linearAdjunction_pullback (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y)
    {T : (QCoh X : SSet.{u + 1}) ⊗ (QCoh X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    (hT : (qcohMonoidal hq X).IsTensorProduct T)
    [hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal (qcohProj Y)) (𝟙 _))]
    [hN : Quasicategory
      (leftModuleOfFunctor (associativeMonoidal (qcohProj X)) (monoidalPullback h))]
    {c : (deltaUnderlying 1 (associativeMonoidal (qcohProj X)) : SSet.{u + 1}) _⦋0⦌}
    (hc : IsDualisable (qcohProj X) ((associativeUnderlying (qcohProj X)).app _ c)) :
    ∃ (c' : (QCoh X : SSet.{u + 1}) _⦋0⦌)
      (F : (⟨_, hM⟩ : QCat.{u + 1}) ⟶ ⟨_, hN⟩) (G : (⟨_, hN⟩ : QCat.{u + 1}) ⟶ ⟨_, hM⟩)
      (hF : IsLinearFunctor (associativeMonoidal (qcohProj Y)) (toAlgebra _ (𝟙 _))
        (toAlgebra _ (monoidalPullback h)) F.hom)
      (hG : IsLinearFunctor (associativeMonoidal (qcohProj Y))
        (toAlgebra _ (monoidalPullback h)) (toAlgebra _ (𝟙 _)) G.hom)
      (adj : InfinityCat.Adjunction F G),
      IsLinearAdjunction (associativeMonoidal (qcohProj Y)) (toAlgebra _ (𝟙 _))
        (toAlgebra _ (monoidalPullback h)) adj ∧
      IsDualPair (homotopyIndex (qcohMonoidal hq X).proj)
          (Truncated.HomotopyCategory.mk ((associativeUnderlying (qcohProj X)).app _ c).1)
          (Truncated.HomotopyCategory.mk c'.1) ∧
      (∀ {T₂ : (deltaUnderlying 1 (associativeMonoidal (qcohProj X)) : SSet.{u + 1}) ⊗
          (deltaUnderlying 1 (associativeMonoidal (qcohProj X)) : SSet.{u + 1}) ⟶
          (deltaUnderlying 1 (associativeMonoidal (qcohProj X)) : SSet.{u + 1})},
        IsMonoidalProduct (associativeMonoidal (qcohProj X)) T₂ →
          AreNaturallyEquivalent (hF.underlying ≫ fibreSource (monoidalPullback_proj h) 0)
            (lift (fibreSource (IsMonoidalFunctor.id _).1 0 ≫
              fibreMap (monoidalPullback h) (monoidalPullback_proj h) (NDelta.corolla 1))
              (SSet.const c) ≫ T₂)) ∧
      SSet.PreservesSmallColimits.{u} hG.underlying := by
  have hsX := isSymmetricMonoidal_qcohProj hq X
  have hsY := isSymmetricMonoidal_qcohProj hq Y
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj Y)).isCoCartesianFibration.1
  have hA₀ : Quasicategory
      (deltaUnderlying 1 (associativeMonoidal (qcohProj Y)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  obtain ⟨gs, ⟨adjg⟩, hgsc⟩ :=
    exists_adjunction_fibreMap_monoidalPullback hq hpres hst hadj h hX hY
  obtain ⟨c', F, G', hF, hG', adj', hadj', hcc', hFc, hGc, -⟩ :=
    exists_free_linearAdjunction (𝒜 := qcohMonoidal hq Y) (C := qcohMonoidal hq X)
      (isMonoidalFunctor_monoidalPullback hq h)
      (isPresentablySymmetricMonoidal_qcoh hq hsm hpres hst hmod hadj hY.2.1)
      (isPresentablySymmetricMonoidal_qcoh hq hsm hpres hst hmod hadj hX.2.1)
      hY.2.1 (fun x hx => (hY.2.2 x).1 hx) hT adjg hgsc hc
  exact ⟨c', F, G', hF, hG', adj', hadj', hcc', hFc, hGc⟩

end DerivedGeometry.Prestack
