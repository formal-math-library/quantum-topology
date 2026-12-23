import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AffineDeformationTheory
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.ElementsDetect
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.LimitCones
import Canon.Lemmas.DerivedGeometry.AnimatedDG.AlgebraLimits
import Canon.Lemmas.InfinityCat.LocalAlongTransformation

/-!
# Affine prestacks are convergent

An animated algebra is the limit of its Postnikov tower: the map to the limit of the tower is an
equivalence on elements, since the affine line is convergent, and so it is an equivalence.  A
corepresented functor preserves this limit.  So every affine prestack is convergent, over every
ring, and has a corepresentable connective deformation theory.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, volume I, Chapter 2,
1.4.4.

## Main results

* `ComplementaryLemmas.DeformationTheory.isConvergent_spec`
* `ComplementaryLemmas.DeformationTheory.hasCorepresentableDeformationTheory_spec`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry animatedAlgebras

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

/-- The shape of a tower receives the cone on its part without the cone point. -/
theorem exists_towerCone : ∃ r : cylinderCone (nerve (AsSmall.{u + 1} ℕᵒᵖ)) ⟶ towerShape.{u},
    cylinderCone.base _ ≫ r = towerInclusion ∧
      leftAnodyne (pushout.inl _ _ ≫ r : Δ[0] ⟶ towerShape.{u}) := by
  let x : AsSmall.{u + 1} (WithInitial ℕᵒᵖ) := AsSmall.up.obj WithInitial.star
  let α : (Functor.const (AsSmall.{u + 1} ℕᵒᵖ)).obj x ⟶
      AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up :=
    { app := fun n => AsSmall.up.map (WithInitial.homTo (AsSmall.down.obj n))
      naturality := fun _ _ _ => ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _) }
  refine ⟨pushout.desc (SSet.const (nerveEquiv.symm x)) (nerveHomotopy α)
    ((comp_const _ _).trans ((ι₀_nerveHomotopy α).trans (nerveMap_const x)).symm), ?_, ?_⟩
  · rw [Category.assoc, pushout.inr_desc, ι₁_nerveHomotopy]
  · rw [pushout.inl_desc]
    exact leftAnodyne_const_asSmall (J := WithInitial ℕᵒᵖ) WithInitial.starInitial

/-- The shape of a tower has small sets of simplices. -/
theorem small_nerve_tower (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((nerve (AsSmall.{u + 1} ℕᵒᵖ)).obj n) :=
  have : Small.{u} (AsSmall.{u + 1} ℕᵒᵖ) :=
    small_of_injective (f := (AsSmall.down (C := ℕᵒᵖ)).obj) fun _ _ h => ULift.ext _ _ h
  have : LocallySmall.{u} (AsSmall.{u + 1} ℕᵒᵖ) := ⟨fun a b =>
    small_of_injective (f := fun g : a ⟶ b => (AsSmall.down (C := ℕᵒᵖ)).map g)
      fun _ _ h => ULift.ext _ _ h⟩
  small_nerve_obj_of_locallySmall _ n

variable {k : Type u} [CommRing k]

/-- **Affine prestacks are convergent**, over every ring. -/
theorem isConvergent_of_isStronglyInitial {Y : Prestack k} {a : Y.points _⦋0⦌}
    (ha : IsStronglyInitial a) : Y.IsConvergent := by
  intro T hT
  have := animatedAlgebras.quasicategory k
  obtain ⟨r, hr, hrv⟩ := exists_towerCone.{u}
  obtain ⟨c, y, hc₁, hc₀, hc, -⟩ :=
    animatedAlgebras.exists_isFinalCone small_nerve_tower (towerInclusion ≫ T)
  obtain ⟨t, ht⟩ := exists_edge_forall_isLocalAlong_iff hr hrv T hc₁ hc₀ hc
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_affineLine k
  have h := isInvertibleEdge_of_animatedValue _ (isInvertibleEdge_of_isLocalAlong_affineLine t
    ((ht (FurtherNotions.affineLine k).property hz).1 (FurtherNotions.isConvergent_affineLine k T hT)))
  refine (ht Y.property ha).2 ?_
  exact (isLocalAlong_ι₁_iff Y.property (snd _ _ ≫ t)).1
    (isLocalAlong_ι₁_of_isInvertibleTransformation Y.property (snd _ _ ≫ t) (fun _ =>
      (isInvertibleEdge_iff_edge _).2 h) rfl)

variable (A : (animatedAlgebras k) _⦋0⦌)

/-- The spectrum of an animated algebra is convergent. -/
theorem isConvergent_spec : (Prestack.Spec A).IsConvergent :=
  isConvergent_of_isStronglyInitial (HomInitial.isStronglyInitial_identity A)

/-- **The spectrum of an animated algebra has a corepresentable connective deformation theory.** -/
theorem hasCorepresentableDeformationTheory_spec :
    HasCorepresentableDeformationTheory (Prestack.Spec A) 0 :=
  (hasCorepresentableDeformationTheory_iff_isConvergent
    (HomInitial.isStronglyInitial_identity A)).2 (isConvergent_spec A)

end ComplementaryLemmas.DeformationTheory

end
