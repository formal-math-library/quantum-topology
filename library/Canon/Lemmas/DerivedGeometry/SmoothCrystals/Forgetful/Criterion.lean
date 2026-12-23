import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.PointComparisons
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects

/-!
# A criterion for pullback to quasi-coherent sheaves to forget the action

Let sections on the de Rham prestack of `Y` and on `Y` be given on tuples of complexes of
D-modules and of quasi-coherent sheaves on a scheme.  If restriction of coCartesian sections along
some points of `Y` is an equivalence, the images of these points under `q` are joined to given
points of the de Rham prestack over their algebras, and the values at the given points forget the
action, then pullback along `q` is the forgetful functor.

## Main result

* `DerivedGeometry.isForgetfulSquare_of_points`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack TwoCells

/-- The forgetful map keeps the positions. -/
theorem forgetOver_toNFin {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (X : P.FullSubcategory) :
    forgetOver X ≫ (kFlatOver X).ι ≫ operatorToNFin (kFlatTuples P) =
      (dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P) :=
  rfl

/-- The family of the pullback of sheaves is the family at the images of the points. -/
theorem familyOf_comp_pullback {k : Type u} [CommRing k] [Algebra ℚ k] {Y Y' : Prestack k}
    (f : Y ⟶ Y') {A : SSet.{u + 1}} (Λ : A ⟶ (QCohTensor Y' : SSet.{u + 1})) :
    MonoidalClosed.uncurry ((Λ ≫ pullback f) ≫ (QCohTensor Y).ι ≫ fst _ _) =
      dgPointsMap f ▷ A ≫ MonoidalClosed.uncurry (Λ ≫ (QCohTensor Y').ι ≫ fst _ _) := by
  refine Eq.trans ?_ (uncurry_comp_coCartesianSectionsRestrict (dgPointsMap f) Λ)
  rfl

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} {Y : Prestack k}

/-- **Pullback forgets the action if it does so at enough points.** -/
theorem isForgetfulSquare_of_points {q : Y ⟶ deRham Y} {Λ : (dModuleOver X).toSSet ⟶ DModTensor Y}
    {Λ₀ : kFlatFibre X ⟶ QCohTensor Y}
    (hΛ : Λ ≫ qcohProj (deRham Y) =
      (operatorFibre (DModuleTuple.proj (P := P)) X).ι ≫ operatorToNFin DModuleTuple.proj)
    (hΛ₀ : Λ₀ ≫ qcohProj Y = (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι ≫
      operatorToNFin Scheme.KFlatTuple.proj)
    {E : SSet.{u + 1}} {j : E ⟶ (dgPoints Y : SSet.{u + 1})}
    (hj : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) j))
    {j' : E ⟶ (dgPoints (deRham Y) : SSet.{u + 1})}
    (W : E ⊗ Δ[1] ⟶ (dgPoints (deRham Y) : SSet.{u + 1})) (hW₀ : ι₀ ≫ W = j ≫ dgPointsMap q)
    (hW₁ : ι₁ ≫ W = j') (hW : W ≫ dgPoints.algebra (deRham Y) = fst _ _ ≫ j ≫ dgPoints.algebra Y)
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (j' ▷ _ ≫ MonoidalClosed.uncurry (Λ ≫ (DModTensor Y).ι ≫ fst _ _))
      (E ◁ forgetOver X ≫ j ▷ _ ≫
        MonoidalClosed.uncurry (Λ₀ ≫ (QCohTensor Y).ι ≫ fst _ _))) :
    IsForgetfulSquare q Λ Λ₀ := by
  refine ⟨forgetOver X, Subcomplex.lift_ι _ _, ?_⟩
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  refine areNaturallyEquivalentOver_of_familyOf_restrict hq hj ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (Λ ≫ ·) (pullback_proj q)).trans (hΛ.trans ?_))
    exact (forgetOver_toNFin X).symm.trans
      ((congrArg (forgetOver X ≫ ·) hΛ₀.symm).trans (Category.assoc _ _ _).symm)
  · have e₀ : j ▷ (dModuleOver X).toSSet ≫ familyOf (q := moduleFamilyProj k)
          (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (forgetOver X ≫ Λ₀) =
        E ◁ forgetOver X ≫ j ▷ _ ≫
          MonoidalClosed.uncurry (Λ₀ ≫ (QCohTensor Y).ι ≫ fst _ _) :=
      (congrArg (j ▷ _ ≫ ·) (familyOf_comp (q := moduleFamilyProj k)
        (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (forgetOver X) Λ₀)).trans
        (whisker_exchange_assoc _ _ _).symm
    have hconst : timesHomotopy W NFin.{u + 1} ≫ dgPoints.algebra (deRham Y) ▷ NFin.{u + 1} =
        fst _ _ ≫ (ι₀ ≫ W) ▷ NFin.{u + 1} ≫ dgPoints.algebra (deRham Y) ▷ NFin.{u + 1} := by
      rw [hW₀, ← comp_whiskerRight, Category.assoc, dgPointsMap_algebra]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [timesHomotopy, Category.assoc, whiskerRight_fst, lift_fst_assoc, hW]
      · simp only [timesHomotopy, Category.assoc, whiskerRight_snd, lift_snd]
    have h' := CatTransfer.areNaturallyEquivalentOver_trans hq
      (areNaturallyEquivalentOver_whiskerRight_familyOf hq W hconst Λ) (hW₁ ▸ h)
    rw [hW₀, comp_whiskerRight_assoc] at h'
    exact cast (congrArg₂ (fun a b => AreNaturallyEquivalentOver (moduleFamilyProj k) a b)
      (congrArg (j ▷ _ ≫ ·) (familyOf_comp_pullback q Λ)).symm e₀.symm) h'

end DerivedGeometry

end
