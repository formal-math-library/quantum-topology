import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DescendedModuleFamily
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DetectionInstance
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectBaseChange
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SimplicialDescent

/-!
# Pushforward, detection and base change for perfect stacks over any commutative ring

Over any commutative ring quasi-coherent sheaves are, compatibly with pullback, the sheaves of a
family of modules over animated algebras.  So on fibre products of perfect stacks pushforward
preserves small colimits, exterior products detect zero sheaves and base change holds
(Ben-Zvi, Francis and Nadler, Propositions 3.10 and 3.24).

## Main results

* `DerivedGeometry.Prestack.exists_moduleFamily_descendedSheaves`
* `DerivedGeometry.Prestack.exists_qcPushforward_detection`
* `DerivedGeometry.Prestack.isExchangeEquivalence_qc_fst`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open CartesianMonoidalCategory (fst)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Quasi-coherent sheaves are the sheaves of a family of modules over animated algebras.** -/
theorem exists_moduleFamily_descendedSheaves :
    ∃ (M : SSet.{u + 1}) (q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1})
      (D : ∀ Y : Prestack k, (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
        QCTensor Y),
      FamilySheaves.IsModuleFamily q₂ ∧
      (∀ Y : Prestack k,
        IsEquivalenceOver (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y)) ∧
      (∀ Y : Prestack k,
        IsSymMonFunctor (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y)) ∧
      ∀ {X Y : Prestack k} (f : X ⟶ Y),
        D Y ≫ qcPullback f =
          FamilySheaves.pullback q₂ (Hom.points f) (Hom.points_proj f) ≫ D X := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, _, q₂, _, _, _, D, hq₂, sq, hΨ, hD, hDs, -, hnat⟩ :=
    exists_descendedModuleFamily (k := k)
  exact ⟨M, q₂, D, isModuleFamily_descendedModules hq₂ sq hΨ, hD, hDs, hnat⟩

variable (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k)) {X Y Z : Prestack k}

/-- **Pushforward and detection on fibre products of perfect stacks.** -/
theorem exists_qcPushforward_detection (hX : IsPerfectQC X) (hY : IsPerfectQC Y) (f : X ⟶ Y)
    (g : Z ⟶ Y) :
    ∃ G : underlyingQCat (qcMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
        (fibreProduct.fst (pathReplacement.proj g) f))) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom ∧
      ∀ {ι κ : Type u}
        (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
        (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X))),
        (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) →
        (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
        (∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W) →
        (∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W) →
        ∀ W, (∀ i j, Subsingleton
          ((colourMap (C := qcMonoidal hq (pathReplacement g))
              (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.fst (pathReplacement.proj g) f))).obj (m i) ⊗
            (colourMap (C := qcMonoidal hq X)
              (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.snd (pathReplacement.proj g) f))).obj (n j) ⟶ W)) →
            Limits.IsZero W := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, q₂, D, hp, hD, hDs, hnat⟩ := exists_moduleFamily_descendedSheaves (k := k)
  exact exists_qcPushforward_pathReplacement_detection hq hp D hD hDs hnat f g hX hY

/-- **Base change for fibre products of perfect stacks**: pushforward from the path replacement of
`g` commutes with pullback along `f`. -/
theorem isExchangeEquivalence_qc_fst (hY : IsPerfectQC Y) (hZ : IsPerfectQC Z) (f : X ⟶ Y)
    (g : Z ⟶ Y)
    {Gp : underlyingQCat (qcMonoidal hq (pathReplacement g)) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adjp : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))) Gp)
    {Gb : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶ underlyingQCat (qcMonoidal hq X)}
    (adjb : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))) Gb) :
    IsExchangeEquivalence adjp adjb
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f))
      (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f) ≫
        underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).hom) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, q₂, D, hp, hD, hDs, hnat⟩ := exists_moduleFamily_descendedSheaves (k := k)
  exact isExchangeEquivalence_qc_toPathReplacement hq D hD hDs hnat hp
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj g f hZ hY adjp adjb

end DerivedGeometry.Prestack
