import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Balanced
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.DualisableValues
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Sheaves on perfect stacks as tensored infinity-categories

For a perfect Artin stack the underlying infinity-categories of the sheaves, as a monoidal
infinity-category and as tensored over the sheaves on a base, are stable and compactly generated,
their compact objects being the dualisable ones; monoidal pullback has a right adjoint that
preserves small colimits and exterior products of compact objects are compact (Ben-Zvi, Francis
and Nadler, Propositions 3.10 and 3.24).

The module family is assumed to be a coCartesian family of presentable stable symmetric monoidal
infinity-categories.

## Main results

* `InfinityCat.IsEquivalence.compactlyGenerated_stable`: transport along an equivalence.
* `DerivedGeometry.Prestack.underlying_inputs`, `leftModule_inputs`, `rightModule_inputs`.
* `DerivedGeometry.Prestack.exists_adjunction_fibreMap_monoidalPullback`.
* `DerivedGeometry.Prestack.fibreProduct.isCardinalCompact_exteriorProduct`.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat
open scoped Cardinal

namespace InfinityCat

/-- Compact generation and stability pass along equivalences, with the compact objects. -/
theorem IsEquivalence.compactlyGenerated_stable {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : IsEquivalence F) (hg : IsCompactlyGenerated.{w} Y) (hs : IsStableCategory Y) :
    IsCompactlyGenerated.{w} X ∧ IsStableCategory X ∧
      ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ (F.app _ x) ↔ SSet.IsCardinalCompact.{w} ℵ₀ x := by
  have := hF.1
  have := hF.2.1
  obtain ⟨-, -, G, h₁, h₂⟩ := id hF
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, F, h₂.symm, h₁.symm⟩
  exact ⟨⟨hF.1, (hF.isPresentableRelativeTo_iff _).2 hg.2⟩,
    isStableCategory_of_isEquivalence hG hs, hF.isCardinalCompact_iff _⟩

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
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

include hq hpres hst hadj in
/-- **The underlying infinity-category of the monoidal infinity-category of sheaves** on a perfect
stack is stable and compactly generated, its compact objects being the dualisable sheaves. -/
theorem underlying_inputs {X : Prestack k} (hX : IsPerfectArtinStack X) :
    InfinityCat.IsCompactlyGenerated.{u}
        (deltaUnderlying 1 (associativeMonoidal (qcohProj X)) : SSet.{u + 1}) ∧
      IsStableCategory (deltaUnderlying 1 (associativeMonoidal (qcohProj X)) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        IsDualisable (qcohProj X) ((associativeUnderlying (qcohProj X)).app _ x) := by
  have := isSymmetricMonoidal_qcohProj hq X
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj X)).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcohProj X)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := hX.2.1.1
  obtain ⟨h₁, h₂, h₃⟩ := (@isEquivalence_of_isIso _ _ _
    (isIso_associativeUnderlying (qcohProj X)) inferInstance).compactlyGenerated_stable hX.2.1
    (qcoh_stable_cocomplete hq.1 hpres hst hadj X).1
  exact ⟨h₁, h₂, fun x => (h₃ x).symm.trans (hX.2.2 _)⟩

variable {X Y : Prestack k} (h : X ⟶ Y)

include hq hpres hst hadj in
/-- **Sheaves as tensored from the left over the base**: stable, compactly generated, compact
objects the dualisable sheaves. -/
theorem leftModule_inputs (hX : IsPerfectArtinStack X) :
    InfinityCat.IsCompactlyGenerated.{u} (tensoredUnderlying (associativeMonoidal (qcohProj Y))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X))
          (monoidalPullback h)) : SSet.{u + 1}) ∧
      IsStableCategory (tensoredUnderlying (associativeMonoidal (qcohProj Y))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X))
          (monoidalPullback h)) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        IsDualisable (qcohProj X) ((associativeUnderlying (qcohProj X)).app _
          ((leftModuleOfFunctor.fibreSource (monoidalPullback_proj h) 0).app _ x)) := by
  have := isSymmetricMonoidal_qcohProj hq X
  have := isSymmetricMonoidal_qcohProj hq Y
  obtain ⟨hg, hs, hc⟩ := underlying_inputs hq hpres hst hadj hX
  obtain ⟨h₁, h₂, h₃⟩ := (leftModuleOfFunctor.isEquivalence_fibreSource
    (isDeltaMonoidal_associativeMonoidal (qcohProj Y))
    (isDeltaMonoidal_associativeMonoidal (qcohProj X))
    (isMonoidalFunctor_monoidalPullback hq h)).compactlyGenerated_stable hg hs
  exact ⟨h₁, h₂, fun x => (h₃ x).symm.trans (hc _)⟩

include hq hpres hst hadj in
/-- **Sheaves as tensored from the right over the base**: stable, compactly generated, compact
objects the dualisable sheaves. -/
theorem rightModule_inputs (hX : IsPerfectArtinStack X) :
    InfinityCat.IsCompactlyGenerated.{u} (tensoredUnderlying (associativeMonoidal (qcohProj Y))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X))
          (monoidalPullback h)) : SSet.{u + 1}) ∧
      IsStableCategory (tensoredUnderlying (associativeMonoidal (qcohProj Y))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X))
          (monoidalPullback h)) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        IsDualisable (qcohProj X) ((associativeUnderlying (qcohProj X)).app _
          ((rightModuleOfFunctor.markedSource (monoidalPullback_proj h)).app _ x)) := by
  have := isSymmetricMonoidal_qcohProj hq X
  have := isSymmetricMonoidal_qcohProj hq Y
  obtain ⟨hg, hs, hc⟩ := underlying_inputs hq hpres hst hadj hX
  obtain ⟨h₁, h₂, h₃⟩ := (rightModuleOfFunctor.isEquivalence_fibreSource
    (isDeltaMonoidal_associativeMonoidal (qcohProj Y))
    (isDeltaMonoidal_associativeMonoidal (qcohProj X))
    (isMonoidalFunctor_monoidalPullback hq h)).compactlyGenerated_stable hg hs
  exact ⟨h₁, h₂, fun x => (h₃ x).symm.trans (hc _)⟩

include hq hpres hst hadj in
/-- **Monoidal pullback has a right adjoint that preserves small colimits**, on the underlying
infinity-categories. -/
theorem exists_adjunction_fibreMap_monoidalPullback (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y)
    [hA₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcohProj Y)) : SSet.{u + 1})] :
    ∃ G : (⟨_, hX.2.1.1⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hA₀⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
        (fibreMap (monoidalPullback h) (monoidalPullback_proj h) (NDelta.corolla 1) ≫
          associativeUnderlying (qcohProj X)) :
        (⟨_, hA₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX.2.1.1⟩) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom := by
  have := isSymmetricMonoidal_qcohProj hq X
  have := isSymmetricMonoidal_qcohProj hq Y
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_underlyingPullback hq hpres hst hadj h hX.2.1.1 hY.2.1.1
    hX hY
  have hG := preservesSmallColimits_of_adjunction hq hpres hst hadj h hX.2.1.1 hY.2.1.1 adj hX hY
  have := hX.2.1.1
  have := hY.2.1.1
  let ΦY : (⟨_, hA₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY.2.1.1⟩ :=
    ObjectProperty.homMk (associativeUnderlying (qcohProj Y))
  have hΦY : InfinityCat.IsEquivalence ΦY.hom :=
    @isEquivalence_of_isIso _ _ _ (isIso_associativeUnderlying (qcohProj Y)) hA₀
  obtain ⟨gs, hgs, hsq⟩ := exists_rightAdjoint_square (ObjectProperty.homMk
      (fibreMap (monoidalPullback h) (monoidalPullback_proj h) (NDelta.corolla 1) ≫
        associativeUnderlying (qcohProj X)) :
      (⟨_, hA₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX.2.1.1⟩) adj hΦY
    (ΦD := 𝟙 (⟨_, hX.2.1.1⟩ : SSet.QCat.{u + 1})) (isEquivalence_of_isIso (𝟙 _))
    ((Category.comp_id _).trans (fibreMap_monoidalPullback_associativeUnderlying h) ▸
      areNaturallyEquivalent_refl _)
  exact ⟨gs, hgs, preservesSmallColimits_of_comp_isEquivalence hΦY
    (preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hY.2.1.isPresentable.hasColimitsOfShape hK)
      ((congrArg (fun m => SSet.PreservesSmallColimits.{u} m) (Category.id_comp G.hom)).mpr hG)
      hsq.symm)⟩

namespace fibreProduct

variable {X₁ X₂ : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)

open InfinityCat.functorBar in
include hq hpres hst hadj in
/-- **Exterior products of compact sheaves are compact.** -/
theorem isCardinalCompact_exteriorProduct (hX₁ : IsPerfectArtinStack X₁)
    (hU : IsPerfectArtinStack (pathReplacement g))
    (hT : IsPerfectArtinStack (fibreProduct f g))
    {P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P)
    (v : (fibre (barToBase (associativeMonoidal (qcohProj Y))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X₁)) (monoidalPullback f))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback (pathReplacement.proj g))))
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u + 1}) _⦋0⦌)
    (h₁ : SSet.IsCardinalCompact.{u} ℵ₀ ((fibreFst (associativeMonoidal (qcohProj Y))
      (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) _).app _ v))
    (h₂ : SSet.IsCardinalCompact.{u} ℵ₀ ((fibreSnd (associativeMonoidal (qcohProj Y))
      (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) _).app _ v)) :
    SSet.IsCardinalCompact.{u} ℵ₀ (((fibre _ _).ι ≫ P).app _ v) :=
  (underlying_inputs hq hpres hst hadj hT).2.2 _ |>.2
    (InfinityCat.IsExteriorProduct.isDualisable_value (B := qcohMonoidal hq X₁)
      (C := qcohMonoidal hq (pathReplacement g)) (E := qcohMonoidal hq (fibreProduct f g))
      (bf := pullback (fibreProduct.fst f g))
      (cf := pullback (fibreProduct.toPathReplacement f g)) hP
      (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
      (isSymMonFunctor_pullback hq _) (isSymMonFunctor_pullback hq _) v
      (((rightModule_inputs hq hpres hst hadj f hX₁).2.2 _).1 h₁)
      (((leftModule_inputs hq hpres hst hadj (pathReplacement.proj g) hU).2.2 _).1 h₂))

end fibreProduct

end DerivedGeometry.Prestack
