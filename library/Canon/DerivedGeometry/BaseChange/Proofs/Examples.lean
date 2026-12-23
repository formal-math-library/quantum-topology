import Canon.DerivedGeometry.BaseChange
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSheaves
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffinePerfect
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf

/-!
# Perfect morphisms between affines, and identities

A prestack with a strongly initial point is affine and hence a perfect stack.  For the identity of
any prestack, and for a map between two affines, every fibre over an affine is again affine.  So
these maps are perfect morphisms, with nothing assumed about the source or the target.

## Main results

* `FurtherTheory.isPerfectStack_of_isStronglyInitial`: affines are perfect stacks.
* `FurtherTheory.isPerfectMorphism_id`: every identity is a perfect morphism.
* `FurtherTheory.isPerfectMorphism_of_isStronglyInitial`: so is every map of affines.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheory

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A prestack with an initial point is a perfect stack.** -/
theorem isPerfectStack_of_isStronglyInitial {U : Prestack k} {x : U.points _⦋0⦌}
    (hx : IsStronglyInitial x) : IsPerfectStack U := by
  have := animatedAlgebras.quasicategory k
  have hid : leftFibrations (𝟙 (animatedAlgebras k : SSet.{u + 1})) :=
    MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _
  have hpush := hasPushouts_animatedAlgebras (isEquivalence_toAnimated k)
  have hd : HasAffineDiagonal U.proj := by
    refine (hasAffineDiagonal_iff U.property).2 (isAffineMorphism_diagonal_of_affine hpush hid
      U.property (isAffineMorphism_of_isStronglyInitial hpush _ hid ?_ ⟨x, hx⟩
        ⟨_, isStronglyInitial_ofAlgebraFunctor_ground k⟩))
    rw [Category.comp_id]
    exact U.property
  refine PerfectStacks.isPerfectStack_of_hasFiniteAffineOpenCover U hd
    ⟨1, fun _ => Set.univ, fun _ => ⟨fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial,
      fun _ => trivial⟩⟩, ?_⟩, fun x _ => ⟨0, trivial⟩⟩
  refine ⟨⟨x, fun _ => trivial⟩, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hx n
    (σ ≫ (InfinityCat.fullSubcomplex U.points Set.univ).ι) (congrArg Subtype.val hσ)
  exact AffineOpens.exists_extension_of_mem σ τ hτ

/-- **Identities are perfect morphisms**, of every prestack. -/
theorem isPerfectMorphism_id (Y : Prestack k) : FurtherTheory.IsPerfectMorphism (𝟙 Y) := by
  intro A u
  let s : Spec A ⟶ Prestack.fibreProduct u (𝟙 Y) :=
    fibreProduct.lift (𝟙 (Spec A)) u ((Category.id_comp u).trans (Category.comp_id u).symm)
  have hp := (isPointwiseEquivalence_id Y).rlp_monomorphisms_fst u
  refine isPerfectStack_of_isStronglyInitial
    (x := (Hom.points s).app _ (Spec.identityPoint A))
    ((isStronglyInitial_app_iff_of_trivialFibration hp _).1 ?_)
  have e : Hom.points s ≫ Hom.points (fibreProduct.fst u (𝟙 Y)) = 𝟙 _ :=
    congrArg Hom.points (fibreProduct.lift_fst (f := u) (g := 𝟙 Y) (𝟙 (Spec A)) u _)
  rw [← NatTrans.comp_app_apply, e]
  exact AffineOpenPoints.isStronglyInitial_identityPoint A

/-- **Maps of affines are perfect morphisms.** -/
theorem isPerfectMorphism_of_isStronglyInitial {X Y : Prestack k} (f : X ⟶ Y)
    {x : X.points _⦋0⦌} (hx : IsStronglyInitial x) {y : Y.points _⦋0⦌}
    (hy : IsStronglyInitial y) : FurtherTheory.IsPerfectMorphism f := by
  intro A u
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have hpush := hasPushouts_animatedAlgebras (isEquivalence_toAnimated k)
  have hu : IsAffineMorphism (Hom.points u) := by
    refine isAffineMorphism_of_isStronglyInitial hpush _ Y.property ?_
      ⟨_, AffineOpenPoints.isStronglyInitial_identityPoint A⟩ ⟨y, hy⟩
    rw [Hom.points_proj]
    exact (Spec A).property
  have hs : IsStronglyInitial ((Hom.points (pathReplacement.incl f)).app _ x) := by
    refine (isStronglyInitial_app_iff_of_trivialFibration
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom Y.property) _).1 ?_
    have e : Hom.points (pathReplacement.incl f) ≫ Hom.points (fibreProduct.snd (𝟙 Y) f) = 𝟙 _ :=
      congrArg Hom.points (pathReplacement.incl_snd f)
    change IsStronglyInitial ((Hom.points (fibreProduct.snd (𝟙 Y) f)).app _ _)
    rw [← NatTrans.comp_app_apply, e]
    exact hx
  obtain ⟨v, hv⟩ := hu.exists_isStronglyInitial_pullback
    (pathReplacement.leftFibrations_points f) hs
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_iff_of_iso
    (isPullback_points_toPathReplacement u f).isoPullback).2 ⟨v, hv⟩
  exact isPerfectStack_of_isStronglyInitial hw

end FurtherTheory
