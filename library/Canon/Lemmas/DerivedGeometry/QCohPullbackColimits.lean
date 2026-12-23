import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Pullback of sheaves preserves colimits

The value of a pulled back sheaf at a dg point is that of the sheaf at the image point, so
pullback preserves the colimits that are detected by the evaluations.

## Main results

* `DerivedGeometry.Prestack.pullback_evaluation_ι`
* `DerivedGeometry.Prestack.preservesSmallColimits_underlyingPullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Pullback followed by evaluation at a dg point is evaluation at its image. -/
theorem pullback_evaluation_ι {X Y : Prestack k} (f : X ⟶ Y)
    (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    pullback f ≫ evaluation X x ≫ (Mod _).ι =
      evaluation Y ((dgPointsMap f).app _ x) ≫ (Mod _).ι := by
  refine ((congrArg (pullback f ≫ ·) (Subcomplex.lift_ι _ _)).trans
    (Eq.trans ?_ (Subcomplex.lift_ι _ _).symm))
  rw [coCartesianSectionsEval, coCartesianSectionsEval]
  have h₁ : pullback f ≫ (QCohTensor X).ι ≫ fst _ _ = ((QCohTensor Y).ι ≫ fst _ _) ≫
      (MonoidalClosed.pre (dgPointsMap f)).app (moduleFamily k) := by
    rw [reassoc_of% (pullback_ι f), whiskerRight_fst, Category.assoc]
  have h₂ : pullback f ≫ lift (SSet.const x) (𝟙 _) =
      lift (SSet.const x) (𝟙 _) ≫ (dgPoints X : SSet.{u + 1}) ◁ pullback f := by
    rw [comp_lift, SSet.comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    (Category.assoc _ _ _))).trans ?_
  refine (congrArg (lift (SSet.const x) (𝟙 _) ≫ ·)
    ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry h₁).trans
        (MonoidalClosed.uncurry_pre_app _ _ (dgPointsMap f))))).trans ?_
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
  rfl

variable [Quasicategory (DGAlgebra k)]

/-- Pullback preserves small colimits, as these are detected by evaluations. -/
theorem preservesSmallColimits_underlyingPullback
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)
    (hdet : ∀ (Z : Prestack k) (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (d : K ⊗ Δ[1] ⟶ (QCoh Z : SSet.{u + 1})) (z : (QCoh Z : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ d = const z → (InfinityCat.IsColimitCocone d z ↔
        ∀ y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌,
          InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Z y)
            ((underlyingEvaluation Z y).app _ z))) :
    PreservesSmallColimits.{u} (underlyingPullback f) := by
  have := (isSymmetricMonoidal_qcohProj hq X).isCoCartesianFibration.1
  have := (isSymmetricMonoidal_qcohProj hq Y).isCoCartesianFibration.1
  refine (preservesSmallColimits_iff _).2 fun K hK d z hd => ?_
  obtain ⟨hz, -⟩ := id hd
  refine (hdet X K hK _ _ (ι₁_comp_comp_eq_const _ hz)).2 fun x => ?_
  have hy := (hdet Y K hK d z hz).1 hd ((dgPointsMap f).app _ x)
  have key : ∀ (R R' : (DGAlgebra k) _⦋0⦌)
      (a : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj R))
      (b : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj R')), R = R' →
      a ≫ (underlying _).ι ≫ (Mod R).ι = b ≫ (underlying _).ι ≫ (Mod R').ι →
      InfinityCat.IsColimitCocone (d ≫ a) (a.app _ z) →
        InfinityCat.IsColimitCocone (d ≫ b) (b.app _ z) := by
    rintro R _ a b rfl hab h
    rwa [← (cancel_mono ((underlying _).ι ≫ (Mod R).ι)).1 hab]
  rw [Category.assoc, ← NatTrans.comp_app_apply]
  refine key _ _ _ (underlyingPullback f ≫ underlyingEvaluation X x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra f) _) x) ?_ hy
  simp only [underlyingPullback, underlyingEvaluation, Category.assoc, Subcomplex.lift_ι_assoc]
  rw [pullback_evaluation_ι]

end DerivedGeometry.Prestack
