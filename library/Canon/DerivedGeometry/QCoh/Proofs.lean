import Canon.DerivedGeometry.DG.ModuleFamily.Statements
import Canon.Bridge.Proofs.InfinityCat.CatLimits.LimitFormula
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.DerivedGeometry.QCohLimits
import Canon.DerivedGeometry.QCoh.Statements
import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Quasi-coherent sheaves are the limit of modules over points, proved

The clauses are assembled from the module family over dg algebras, coCartesian sections over
points and the formula for limits of infinity-categories.

## Main results

* `DerivedGeometry.qcoh_is_limit_over_points_proved`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

/-- Quasi-coherent sheaves are the limit of modules over points.

Route: the source takes quasi-coherent sheaves to be the right Kan extension of modules along the
Yoneda embedding; here they are coCartesian sections over the dg points, so each formal consequence
is proved for sections.  The dg model is `isEquivalence_toAnimated`, with replacement
`IsCoCartesianFamily.exists_replacement`.  Modules with base change as a functor (the source's
Chapter 1, 3.5.5 and Chapter 12, Corollary 1.3.4) are the coCartesian family of
`isCoCartesianFamily_moduleFamilyProj`.  The formula for limits of infinity-categories (Lurie,
*Higher topos theory*, Corollary 3.3.3.2) is `CatLimits.exists_isEquivalence_sections`, and the
classifying diagram (ibid., Theorem 3.2.0.1) `exists_isClassifyingEquivalence`.  Modules are
presentable (`isPresentable_moduleCategory_of_detecting`), stable
(`isStableCategory_moduleCategory`), compatible with colimits
(`isCompatibleWithColimitsOfShape_modProj`) and base change has a right adjoint
(`exists_transport_restriction`); so sections are stable and have small colimits, computed
pointwise (`Prestack.qcoh_stable_cocomplete`), and their tensor product preserves these
(`Prestack.isCompatibleWithColimitsOfShape_qcohProj`).
Sheaves on `Spec A` are the modules at the initial point (`Prestack.spec_evaluation`).  In place of
the universal property of Kan extensions, colimits of prestacks go to limits of DG categories as
`QCoh` has a left adjoint (`exists_preservesSmallLimits_qcohFunctor`): the linear functors from a
DG category to the modules over the dg algebras make up a prestack. -/
theorem qcoh_is_limit_over_points_proved (k : Type u) [Field k] [CharZero k] :
    IsEquivalence (toAnimated k) ∧
    (∃ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
        (j : moduleFamily k ⟶ X), IsCoCartesianFamily q ∧ IsEquivalence j ∧
          j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1}) ∧
    (∀ Y : Prestack k,
      (∃ (p : SSet.uliftFunctor.{u + 2, u + 1}.obj (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
          CatInfty.{u + 1}) (e : catElements p ⟶ Prestack.modulesOverPoints Y),
        IsClassifyingEquivalence p (Prestack.modulesOverPoints.proj Y) e) ∧
      (∀ (p : SSet.uliftFunctor.{u + 2, u + 1}.obj (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
          CatInfty.{u + 1}) (e : catElements p ⟶ Prestack.modulesOverPoints Y),
        IsClassifyingEquivalence p (Prestack.modulesOverPoints.proj Y) e →
          Nonempty (DiagramLimit p) ∧
          ∀ c : DiagramLimit p,
            ∃ θ : (CatInfty.obj c.apex).obj ⟶ (Prestack.QCoh Y : SSet.{u + 1}),
              IsEquivalence θ ∧ ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
                AreNaturallyEquivalentOver (moduleFamilyProj k)
                  (θ ≫ (Prestack.QCoh Y).ι ≫ Prestack.evaluation Y y ≫ (Mod _).ι)
                  ((CatInfty.functor (c.leg ⟨y⟩)).hom ≫ catElements.inclusion p y ≫ e ≫
                    Prestack.modulesOverPoints.module Y)) ∧
      (∀ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
        (j : moduleFamily k ⟶ X), IsCoCartesianFamily q → IsEquivalence j →
          j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1} →
        ∃ Φ : (Prestack.QCohTensor Y : SSet.{u + 1}) ⟶
            (coCartesianSections q (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}),
          IsEquivalence Φ ∧
          IsSymMonFunctor (Prestack.qcohProj Y)
            (coCartesianSectionsProj q (Y.proj ▷ NFin.{u + 1})) Φ ∧
          ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
            AreNaturallyEquivalentOver q (Prestack.evaluation Y y ≫ (Mod _).ι ≫ j)
              (Φ ≫ coCartesianSectionsEval q (Y.proj ▷ NFin.{u + 1}) y.1.1)) ∧
      IsStableCategory (Prestack.QCoh Y : SSet.{u + 1}) ∧
      HasSmallColimits.{u} (Prestack.QCoh Y : SSet.{u + 1}) ∧
      (∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
        (d : K ⊗ Δ[1] ⟶ (Prestack.QCoh Y : SSet.{u + 1}))
        (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌), ι₁ ≫ d = const x →
          (InfinityCat.IsColimitCocone d x ↔
            ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
              InfinityCat.IsColimitCocone (d ≫ Prestack.underlyingEvaluation Y y)
                ((Prestack.underlyingEvaluation Y y).app _ x))) ∧
      IsSymmetricMonoidal (Prestack.qcohProj Y) ∧
      (∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        IsSymMonFunctor (Prestack.qcohProj Y) (modProj _) (Prestack.evaluation Y y)) ∧
      ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (Prestack.qcohProj Y)) ∧
    (∀ (X Y : Prestack k) (f : X ⟶ Y),
      IsSymMonFunctor (Prestack.qcohProj Y) (Prestack.qcohProj X) (Prestack.pullback f) ∧
        PreservesSmallColimits.{u} (Prestack.underlyingPullback f)) ∧
    (∀ A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      (∃ y : (Prestack.dgPoints (Prestack.Spec A) : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial y.1.1) ∧
      ∀ y : (Prestack.dgPoints (Prestack.Spec A) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y.1.1 →
        IsSymMonFunctor (Prestack.qcohProj (Prestack.Spec A)) (modProj _)
            (Prestack.evaluation (Prestack.Spec A) y) ∧
          IsEquivalence (Prestack.evaluation (Prestack.Spec A) y)) ∧
    ∃ h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1}),
      InfinityCat.PreservesSmallLimits.{u + 1} (qcohFunctor h) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hT : IsEquivalence (toAnimated k) := isEquivalence_toAnimated k
  have hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h := fun R =>
    isPresentable_moduleCategory_of_detecting R Cardinal.isRegular_aleph0 _
      (Set.forall_mem_range.2 fun n => isCardinalCompact_shift_unit R n)
      (detectsInvertible_unitShifts R)
  have hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
        (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
        IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
          F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
            (underlying (modProj (algebraVertex R))).ι ≫ F ∧
          ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
            Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
              (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
                (InducedCategory.homMk G)) := by
    intro R S φ
    obtain ⟨F, F₁, G, hF, -, hF₁, -, hadj⟩ := exists_transport_restriction φ
    exact ⟨F, F₁, G, hF, hF₁, hadj⟩
  have hall := Prestack.qcoh_stable_cocomplete hq.1 hpres
    isStableCategory_moduleCategory
    hadj
  have hstab := fun Y => (hall Y).1
  have hcol := fun Y => (hall Y).2.1
  have hdet := fun Y => (hall Y).2.2
  have hQ : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1}) := fun Y =>
    have : InnerFibration (Prestack.qcohProj Y) :=
      (Prestack.isSymmetricMonoidal_qcohProj hq Y).isCoCartesianFibration.1
    quasicategory_fibre (Prestack.qcohProj Y) _
  refine ⟨hT, ?_, fun Y => ⟨?_, ?_, ?_, hstab Y, hcol Y, hdet Y,
    Prestack.isSymmetricMonoidal_qcohProj hq Y, Prestack.isSymMonFunctor_evaluation hq Y, ?_⟩,
    fun X Y f => ⟨Prestack.isSymMonFunctor_pullback hq f,
      Prestack.preservesSmallColimits_underlyingPullback hq f hdet⟩,
    fun A => ⟨Prestack.exists_dgPoint_isStronglyInitial hT A, Prestack.spec_evaluation hT hq A⟩, ?_⟩
  · exact hq.exists_replacement hT
  · have := animatedAlgebras.quasicategory k
    have hY : SSet.leftFibrations (Prestack.dgPoints.algebra Y) :=
      MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (Prestack.isPullback_dgPoints Y) Y.2
    have := hY.innerFibration
    have : Quasicategory (Prestack.dgPoints Y : SSet.{u + 1}) :=
      quasicategory_of_innerFibration (Prestack.dgPoints.algebra Y)
    have hp : IsCoCartesianFibration (Prestack.modulesOverPoints.proj Y) :=
      hq.1.of_isPullback (Prestack.isPullback_modulesOverPoints Y)
    exact exists_isClassifyingEquivalence hp
  · intro p e he
    refine ⟨⟨CatLimits.universalLimit p⟩, fun c => ?_⟩
    obtain ⟨θ, hθ, hθe⟩ := CatLimits.exists_isEquivalence_sections p he c
    obtain ⟨θ', hθ', h⟩ := Prestack.exists_isEquivalence_qcoh_of_sections hq.1 Y hθ _ hθe
    exact ⟨θ', hθ', fun y => by simpa only [Category.assoc] using h y⟩
  · intro X q j hX hj hw
    exact Prestack.exists_qcohTensor_model hT hq.1 Y hX.1 hj hw
  · intro K hK
    exact Prestack.isCompatibleWithColimitsOfShape_qcohProj hq Y K
      (fun R => isCompatibleWithColimitsOfShape_modProj R K hK)
      (fun R => isSymmetricMonoidal_modProj R) (hasColimitsOfShape_of_isCocomplete (hcol Y) hK)
      (hdet Y K hK)
  · exact exists_preservesSmallLimits_qcohFunctor hT

end DerivedGeometry
