import Canon.DerivedGeometry.IntegralTransform
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Pullback of sheaves as a monoidal functor

Pullback is strictly functorial and monoidal, so a commutative square of prestacks gives a
commutative square of monoidal functors.  A point of the path replacement of a map is a point
of the source with a path from a point of the target to its image, and forgetting the path is a
trivial fibration; so the source has the sheaves of its path replacement.

The module family is assumed to be a coCartesian family.

## Main results

* `DerivedGeometry.Prestack.pathReplacement.isWeakEquivalence_fibre_incl`
* `DerivedGeometry.Prestack.monoidalPullback_comp`
* `DerivedGeometry.Prestack.isMonoidalFunctor_monoidalPullback`
* `DerivedGeometry.Prestack.isEquivalence_monoidalPullback_incl`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k}

/-- The constant paths start at the image and have the given end. -/
theorem pathReplacement.incl_proj (g : U ⟶ V) :
    pathReplacement.incl g ≫ pathReplacement.proj g = g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst V.obj.hom U.obj.hom = g.hom.left
  rw [pullback.lift_fst_assoc, pullback.lift_fst]

/-- The constant paths end at the given point. -/
theorem pathReplacement.incl_snd (g : U ⟶ V) :
    pathReplacement.incl g ≫ fibreProduct.snd (𝟙 V) g = 𝟙 U := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd V.obj.hom U.obj.hom = _
  rw [pullback.lift_fst_assoc, pullback.lift_snd]
  rfl

/-- The constant paths are a weak homotopy equivalence on the points of every animated algebra. -/
theorem pathReplacement.isWeakEquivalence_fibre_incl (g : U ⟶ V)
    (A : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (pullback.map U.proj (SSet.const (X := Δ[0]) A)
      (pathReplacement g).proj (SSet.const A) (Hom.points (pathReplacement.incl g)) (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (Hom.points_proj (pathReplacement.incl g)).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let s := SSet.const (X := Δ[0]) A
  let m := pullback.map (pathReplacement g).proj s U.proj s
    (Hom.points (fibreProduct.snd (𝟙 V) g)) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Hom.points_proj (fibreProduct.snd (𝟙 V) g)).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hm : IsPullback (pullback.fst (pathReplacement g).proj s) m
      (Hom.points (fibreProduct.snd (𝟙 V) g)) (pullback.fst U.proj s) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback U.proj s)
    rw [Hom.points_proj]
    convert IsPullback.of_hasPullback (pathReplacement g).proj s using 1
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points (fibreProduct.snd (𝟙 V) g)) :=
    pathFibreProduct.trivialFibrations_snd_id g.hom V.property
  refine HigherCat.IsWeakEquivalence.of_comp_right (g := m)
    (HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback hm hr)) ?_
  · refine (congrArg HigherCat.IsWeakEquivalence (pullback.hom_ext ?_ ?_)).mpr
      (HigherCat.isWeakEquivalence_id _)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
      exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·)
        (congrArg (fun m : U ⟶ U => Hom.points m) (pathReplacement.incl_snd g))).trans
          (Category.comp_id _))
    · exact Eq.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)))
        ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ((pullback.lift_snd _ _ _).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))

variable [Algebra ℚ k]

/-- Monoidal pullback along a composite is the composite. -/
theorem monoidalPullback_comp (f : X ⟶ U) (g : U ⟶ V) :
    monoidalPullback (f ≫ g) = monoidalPullback g ≫ monoidalPullback f := by
  refine pullback.hom_ext ?_ ?_
  · rw [monoidalPullback_fst, pullback_comp, Category.assoc, monoidalPullback_fst,
      reassoc_of% (monoidalPullback_fst g)]
  · exact (monoidalPullback_proj _).trans (((congrArg _ (monoidalPullback_proj f)).trans
      (monoidalPullback_proj g)).symm.trans (Category.assoc _ _ _).symm)

/-- Monoidal pullback is a monoidal functor. -/
theorem isMonoidalFunctor_monoidalPullback [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) (f : X ⟶ U) :
    IsMonoidalFunctor (associativeMonoidal (qcohProj U)) (associativeMonoidal (qcohProj X))
      (monoidalPullback f) := by
  refine ⟨monoidalPullback_proj f, fun e he => ?_⟩
  have := (isSymmetricMonoidal_qcohProj hq X).isCoCartesianFibration.1
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have h := (isSymMonFunctor_pullback hq f).2 _
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isSymmetricMonoidal_qcohProj hq U).isCoCartesianFibration
      (IsPullback.of_hasPullback (qcohProj U) (NDelta.cut 1)) e).2 he)
  exact (congrArg
    (fun φ : associativeMonoidalTotal (qcohProj U) ⟶ (QCohTensor X : SSet.{u + 1}) =>
    IsCoCartesianEdge (qcohProj X) (φ.app _ e)) (pullback.lift_fst _ _ _)).mpr h

/-- A prestack has the sheaves of the path replacement of any map out of it. -/
theorem isEquivalence_monoidalPullback_incl [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) [InnerFibration (moduleFamilyProj k)]
    [Quasicategory (moduleFamily k)] (g : U ⟶ V) :
    InfinityCat.IsEquivalence (monoidalPullback (pathReplacement.incl g)) := by
  have := (isSymmetricMonoidal_qcohProj hq U).isCoCartesianFibration.1
  have := (isSymmetricMonoidal_qcohProj hq (pathReplacement g)).isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u + 1}
  refine (isEquivalence_pullback_of_fibrewise (pathReplacement.incl g) fun A => ?_).2
    |>.isEquivalence_baseChange (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (pullback.lift_fst _ _ _) (monoidalPullback_proj _)
  exact pathReplacement.isWeakEquivalence_fibre_incl g A

end DerivedGeometry.Prestack
