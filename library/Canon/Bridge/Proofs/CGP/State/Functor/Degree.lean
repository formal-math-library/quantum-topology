/-
The degree parts of the graded vector spaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Maps
import Canon.Bridge.Proofs.CGP.State.Functor.States
import Canon.CGP.GradedStateSpace
import Canon.Other.Proofs.TQFT.NonSemisimple.GradedStateSpace

/-!
# The parts of the graded vector spaces

A translation of decorated cobordisms that takes identity cylinders to identity cylinders and
disjoint unions to disjoint unions, together with cobordisms from the spheres of the degrees to
the grading spheres of the opposite degrees that act invertibly beside every identity, makes
`V(S ⊔ Ŝ₋ₘ)` the part of degree `-m` of the graded space of the translation of `S`, compatibly
with the maps of cobordisms.

## Main definitions

* `CGP.IsMonoidalTranslation F`: a translation that keeps identities and disjoint unions.
* `CGP.IsMonoidalTranslation.degreeEquiv`: the isomorphism in one degree.

## Main results

* `CGP.IsMonoidalTranslation.degreeEquiv_mk`: its value on the vector of a filling.
* `CGP.IsMonoidalTranslation.degreeEquiv_comp`: the maps of `M ⊔ Id` correspond.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.DecoratedCobordism (IsComposite isDiffeomorphic_refl)

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- A translation that takes identity cylinders to identity cylinders and disjoint unions to
disjoint unions, the surfaces read through `CGP.DecoratedSurface.toOtherSum`. -/
structure IsMonoidalTranslation (F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther) : Prop extends IsTranslation F where
  identity {S : DecoratedSurface r} {I : DecoratedCobordism S S} :
    I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) →
      (F I).IsDiffeomorphic S.toOther.identityCylinder
  union {S T S' T' : DecoratedSurface r} {M : DecoratedCobordism S S'}
    {N : DecoratedCobordism T T'} {X : DecoratedCobordism (S.sum T) (S'.sum T')} :
    M.IsDisjointUnion N X → ((F X).relabel (S'.toOtherSum T')).IsDiffeomorphic
      (((F M).disjointSum (F N)).relabelIn (S.toOtherSum T))

open Translation

variable {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
  Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}

namespace IsTranslation

variable (hF : IsTranslation F) (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)

/-- The isomorphism of the vector space of a surface with the state space of its translation. -/
def equiv (S : DecoratedSurface r) :
    StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S.toOther :=
  (hF.exists_equiv hP hr S).choose

/-- The isomorphism takes vectors to the classes of states. -/
theorem equiv_mk {E S : DecoratedSurface r} [IsEmpty E.surface.carrier]
    (M : DecoratedCobordism E S) :
    hF.equiv hP hr S (StateSpace.of M) = Canon.universalSpace.vector (P S.toOther) (state F M) :=
  (hF.exists_equiv hP hr S).choose_spec E M

include hF hP hr in
/-- Every cobordism of this library has a map of vector spaces. -/
theorem exists_isStateMap {S T : DecoratedSurface r} (M : DecoratedCobordism S T) :
    ∃ g, IsStateMap M g :=
  ⟨_, hF.isStateMap_conj (fun _ _ W => hF.equiv_mk hP hr W) (fun _ _ W => hF.equiv_mk hP hr W)
    (hP.exists_isStateSpaceMap_of_not_dvd hr (F M)).choose_spec⟩

end IsTranslation

namespace IsMonoidalTranslation

variable (hF : IsMonoidalTranslation F) (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
  {J : ∀ k : ℤ, Canon.DecoratedCobordism (sphere r k).toOther
    (Canon.DecoratedSurface.gradingSphere r (-k))}
  (hJ : ∀ (k : ℤ) (B : Canon.DecoratedSurface r),
    ∃ g : Canon.decoratedStateSpace P (B.disjointUnion (sphere r k).toOther) ≃ₗ[ℂ]
        Canon.decoratedStateSpace P
          (B.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-k))),
      Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum (J k)) g.toLinearMap)

/-- The part of degree `m` of this library as the part of degree `-m` of the other: the space of
`S ⊔ Ŝ₋ₘ`, relabelled as a union and carried by the cobordism of the sphere beside the identity. -/
def degreeEquiv (S : DecoratedSurface r) (m : ℤ) :
    StateSpace r (S.sum (sphere r (-m))) ≃ₗ[ℂ] Canon.decoratedStateSpace P
      (S.toOther.disjointUnion (Canon.DecoratedSurface.gradingSphere r (- -m))) :=
  (hF.toIsTranslation.equiv hP hr _).trans
    ((hP.exists_isStateSpaceMap_relabel_equiv hr (S.toOtherSum (sphere r (-m)))).choose.trans
      (hJ (-m) S.toOther).choose)

/-- The vector of a filling goes to the class of its state, relabelled and composed with the
cobordism of the sphere. -/
theorem degreeEquiv_mk {E S : DecoratedSurface r} [IsEmpty E.surface.carrier] {m : ℤ}
    (M : DecoratedCobordism E (S.sum (sphere r (-m)))) {X}
    (hX : IsComposite ((state F M).relabel (S.toOtherSum (sphere r (-m))))
      (S.toOther.identityCylinder.disjointSum (J (-m))) X) :
    hF.degreeEquiv hP hr hJ S m (StateSpace.of M) = Canon.universalSpace.vector (P _) X := by
  rw [degreeEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, IsTranslation.equiv_mk,
    (hP.exists_isStateSpaceMap_relabel_equiv hr (S.toOtherSum (sphere r (-m)))).choose_spec.2]
  exact ((hJ (-m) S.toOther).choose_spec _).2 _ hX

/-- The map of a disjoint union with the identity of the sphere corresponds to that of the
translation's union with the identity of the grading sphere. -/
theorem degreeEquiv_comp {S T : DecoratedSurface r} {m : ℤ} {M : DecoratedCobordism S T}
    {I : DecoratedCobordism (sphere r (-m)) (sphere r (-m))}
    (hI : I.IsMappingCylinder (Diffeomorph.refl _ (sphere r (-m)).surface.carrier _))
    {X : DecoratedCobordism (S.sum (sphere r (-m))) (T.sum (sphere r (-m)))}
    (hX : M.IsDisjointUnion I X) {g} (hg : IsStateMap X g) {f}
    (hf : Canon.IsStateSpaceMap P ((F M).disjointSum
      (Canon.DecoratedSurface.gradingSphere r (- -m)).identityCylinder) f) :
    (hF.degreeEquiv hP hr hJ T m).toLinearMap ∘ₗ g =
      f ∘ₗ (hF.degreeEquiv hP hr hJ S m).toLinearMap := by
  have h₀ := hF.toIsTranslation.comp_eq_of_isStateMap hP hr
    (fun _ _ W => hF.toIsTranslation.equiv_mk hP hr W)
    (fun _ _ W => hF.toIsTranslation.equiv_mk hP hr W) hg
    (hP.exists_isStateSpaceMap_of_not_dvd hr (F X)).choose_spec
  have hrS := (hP.exists_isStateSpaceMap_relabel_equiv hr
    (S.toOtherSum (sphere r (-m)))).choose_spec.1
  have hrT := (hP.exists_isStateSpaceMap_relabel_equiv hr
    (T.toOtherSum (sphere r (-m)))).choose_spec.1
  obtain ⟨f₁, hf₁⟩ := hP.exists_isStateSpaceMap_of_not_dvd hr
    ((F M).disjointSum (sphere r (-m)).toOther.identityCylinder)
  have h₁ := hP.comp_eq_comp_of_isComposite hr
    (Canon.DecoratedCobordism.isComposite_relabel_identityCylinder (F X) _)
    (Canon.DecoratedCobordism.IsComposite.relabel_left _
      (Canon.DecoratedCobordism.isComposite_identityCylinder_left
        (((F M).disjointSum (sphere r (-m)).toOther.identityCylinder).relabelIn
          (S.toOtherSum (sphere r (-m))))))
    ((hF.union hX).trans (((isDiffeomorphic_refl (F M)).disjointSum (hF.identity hI)).relabelIn _))
    (hP.exists_isStateSpaceMap_of_not_dvd hr (F X)).choose_spec hrT hrS hf₁
  have h₂ := hP.comp_eq_comp_of_isComposite hr
    ((Canon.DecoratedCobordism.isComposite_identityCylinder (F M)).disjointUnion
      (Canon.DecoratedCobordism.isComposite_identityCylinder_left (J (-m)))
      (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _)
      (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _)
      (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _))
    ((Canon.DecoratedCobordism.isComposite_identityCylinder_left (F M)).disjointUnion
      (Canon.DecoratedCobordism.isComposite_identityCylinder (J (-m)))
      (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _)
      (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _)
      (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _))
    (isDiffeomorphic_refl _) hf₁ (hJ (-m) T.toOther).choose_spec
    (hJ (-m) S.toOther).choose_spec hf
  simp only [degreeEquiv, LinearEquiv.coe_trans, LinearMap.comp_assoc]
  rw [h₀]
  simp only [← LinearMap.comp_assoc]
  rw [LinearMap.comp_assoc _ _ (hJ (-m) T.toOther).choose.toLinearMap, h₁,
    ← LinearMap.comp_assoc, h₂]

end IsMonoidalTranslation

end CGP

end
