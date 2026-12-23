/-
The graded theory of this library from that of the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Degree
import Canon.Bridge.Proofs.CGP.State.GradedTensor
import Canon.CGP.CobordismFunctor
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.Union.Exists

/-!
# The graded vector spaces and their maps through a translation

The degree isomorphisms add up to an isomorphism of the graded space of a surface with that of
its translation, reversing the degree.  Carried back along them, the maps of the other part of the library
form a functor on decorated cobordisms which acts in each degree by the maps of `M ⊔ Id`.

## Main definitions

* `CGP.IsMonoidalTranslation.totalEquiv`: the isomorphism of total spaces.
* `CGP.IsMonoidalTranslation.gradedMap`: the morphism of graded spaces of a cobordism.

## Main results

* `CGP.IsMonoidalTranslation.isGradedStateMap_gradedMap`,
  `CGP.IsMonoidalTranslation.isTotal_gradedMap`,
  `CGP.IsMonoidalTranslation.isCobordismFunctor_gradedMap`.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open CategoryTheory
open Canon.DecoratedCobordism (IsComposite isDiffeomorphic_refl)

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}

namespace IsMonoidalTranslation

variable (hF : IsMonoidalTranslation F) (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
  {J : ∀ k : ℤ, Canon.DecoratedCobordism (sphere r k).toOther
    (Canon.DecoratedSurface.gradingSphere r (-k))}
  (hJ : ∀ (k : ℤ) (B : Canon.DecoratedSurface r),
    ∃ g : Canon.decoratedStateSpace P (B.disjointUnion (sphere r k).toOther) ≃ₗ[ℂ]
        Canon.decoratedStateSpace P
          (B.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-k))),
      Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum (J k)) g.toLinearMap)
  {S T U : DecoratedSurface r}

/-- The graded space of a surface as that of its translation, with the degree reversed. -/
def totalEquiv (S : DecoratedSurface r) :
    (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) ≃ₗ[ℂ] Canon.gradedStateSpace P S.toOther :=
  (DFinsupp.mapRange.linearEquiv fun m => hF.degreeEquiv hP hr hJ S m).trans
    (DirectSum.lequivCongrLeft ℂ (M := fun n : ℤ => Canon.decoratedStateSpace P
      (S.toOther.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-n))))
      (Equiv.neg ℤ)).symm

/-- The part of degree `m` goes to the part of degree `-m` by the degree isomorphism. -/
theorem totalEquiv_lof (m : ℤ) (x : StateSpace r (S.sum (sphere r (-m)))) :
    hF.totalEquiv hP hr hJ S (DirectSum.lof ℂ ℤ _ m x) =
      DirectSum.lof ℂ ℤ _ (-m) (hF.degreeEquiv hP hr hJ S m x) := by
  have h : DFinsupp.mapRange.linearEquiv (fun m => hF.degreeEquiv hP hr hJ S m)
      (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m x) =
    DirectSum.lof ℂ ℤ (fun k : ℤ => Canon.decoratedStateSpace P (S.toOther.disjointUnion
      (Canon.DecoratedSurface.gradingSphere r (- -k)))) m (hF.degreeEquiv hP hr hJ S m x) :=
    DFinsupp.mapRange_single (hf := fun i => map_zero _)
  refine (congrArg (DirectSum.lequivCongrLeft ℂ (M := fun n : ℤ => Canon.decoratedStateSpace P
      (S.toOther.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-n))))
      (Equiv.neg ℤ)).symm h).trans ?_
  exact DirectSum.lequivCongrLeft_symm_lof ℂ

/-- The map of `F M ⊔ Id` in one degree of the other part of the library. -/
def otherMap (M : DecoratedCobordism S T) (m : ℤ) :
    Canon.decoratedStateSpace P
        (S.toOther.disjointUnion (Canon.DecoratedSurface.gradingSphere r (- -m))) →ₗ[ℂ]
      Canon.decoratedStateSpace P
        (T.toOther.disjointUnion (Canon.DecoratedSurface.gradingSphere r (- -m))) :=
  (hP.exists_isStateSpaceMap_of_not_dvd hr ((F M).disjointSum
    (Canon.DecoratedSurface.gradingSphere r (- -m)).identityCylinder)).choose

/-- The morphism of graded spaces of a cobordism, carried back from the other part of the library. -/
def gradedMap (M : DecoratedCobordism S T) : GradedStateSpace S ⟶ GradedStateSpace T := fun m =>
  let g : StateSpace r (S.sum (sphere r (-m))) →ₗ[ℂ] StateSpace r (T.sum (sphere r (-m))) :=
    (hF.degreeEquiv hP hr hJ T m).symm.toLinearMap ∘ₗ otherMap (F := F) hP hr M m ∘ₗ
      (hF.degreeEquiv hP hr hJ S m).toLinearMap
  ModuleCat.ofHom
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => map_smul g a.down x }

/-- The morphism is the map `𝕍(M)`. -/
theorem isGradedStateMap_gradedMap (M : DecoratedCobordism S T) :
    IsGradedStateMap M (hF.gradedMap hP hr hJ M) := by
  intro m
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r (-m))
  obtain ⟨X, hX⟩ := M.exists_isDisjointUnion I
  refine ⟨⟨I, X, hI, hX⟩, fun I X hI hX => ?_⟩
  obtain ⟨g, hg⟩ := hF.toIsTranslation.exists_isStateMap hP hr X
  refine ⟨g, hg, fun x => ?_⟩
  have h := LinearMap.congr_fun (hF.degreeEquiv_comp hP hr hJ hI hX hg
    (hP.exists_isStateSpaceMap_of_not_dvd hr _).choose_spec) x
  exact (LinearEquiv.symm_apply_eq (hF.degreeEquiv hP hr hJ T m)).2 h.symm

/-- The morphism has for total map the map of the other part of the library carried back. -/
theorem isTotal_gradedMap (M : DecoratedCobordism S T) {Φ}
    (hΦ : Canon.IsGradedStateSpaceMap P (F M) Φ) :
    GradedTransfer.IsTotal ((hF.totalEquiv hP hr hJ T).symm.toLinearMap ∘ₗ Φ ∘ₗ
      (hF.totalEquiv hP hr hJ S).toLinearMap) (hF.gradedMap hP hr hJ M) := by
  intro m x
  obtain ⟨I, K, f, hI, hK, hf, hΦf⟩ := hΦ (-m)
  have e : f = otherMap (F := F) hP hr M m := Canon.IsStatePairing.isStateSpaceMap_unique
    (hK.isDiffeomorphic_disjointSum.trans ((isDiffeomorphic_refl _).disjointSum
      (hI.isDiffeomorphic (Canon.DecoratedSurface.isIdentity_identityCylinder _))))
    hf (hP.exists_isStateSpaceMap_of_not_dvd hr _).choose_spec
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  rw [totalEquiv_lof, LinearMap.comp_apply, LinearEquiv.coe_coe, totalEquiv_lof, hΦf, e]
  exact congrArg (DirectSum.lof ℂ ℤ _ (-m)) (LinearEquiv.apply_symm_apply _ _)

include hF hP hr hJ in
/-- The morphisms form a functor from decorated cobordisms to graded spaces. -/
theorem isCobordismFunctor_gradedMap :
    IsCobordismFunctor GradedStateSpace (fun {_ _} M => hF.gradedMap hP hr hJ M) := by
  have hZ := Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr
  have hU : ∀ {S T U : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism S T)
      (N : Canon.DecoratedCobordism T U) K K', IsComposite M N K → IsComposite M N K' →
        K.IsDiffeomorphic K' := fun _ _ _ _ h h' => h.isDiffeomorphic h'
  have hA : ∀ {R S T U : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism R S)
      (N : Canon.DecoratedCobordism S T) (L : Canon.DecoratedCobordism T U) MN NL K K',
      IsComposite M N MN → IsComposite MN L K → IsComposite N L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' := fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
    IsComposite.isDiffeomorphic_assoc (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  have hΦ : ∀ {S T : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism S T),
      ∃ Φ, Canon.IsGradedStateSpaceMap P M Φ := fun M =>
    hP.exists_isGradedStateSpaceMap hZ hU hA M
  refine ⟨fun M M' h => ?_, fun S I hI => ?_,
    fun {S T U} M₁ M₂ X hX => ?_⟩
  · obtain ⟨Φ, hM⟩ := hΦ (F M)
    obtain ⟨Φ', hM'⟩ := hΦ (F M')
    obtain rfl := Canon.IsStatePairing.isGradedStateSpaceMap_unique (hF.diffeomorphic h) hM hM'
    exact (hF.isTotal_gradedMap hP hr hJ M hM).unique (hF.isTotal_gradedMap hP hr hJ M' hM')
  · obtain ⟨Φ, hM⟩ := hΦ (F I)
    obtain ⟨Φ', hM'⟩ := hΦ S.toOther.identityCylinder
    obtain rfl := Canon.IsStatePairing.isGradedStateSpaceMap_unique (hF.identity hI) hM hM'
    obtain rfl := hP.isGradedStateSpaceMap_id hZ hU
      (Canon.DecoratedSurface.isIdentity_identityCylinder S.toOther) hM'
    refine (hF.isTotal_gradedMap hP hr hJ I hM).unique fun m x => ?_
    exact (LinearEquiv.symm_apply_apply _ _).symm
  · obtain ⟨Φ₁, h₁⟩ := hΦ (F M₁)
    obtain ⟨Φ₂, h₂⟩ := hΦ (F M₂)
    obtain ⟨Φ, h⟩ := hΦ (F X)
    obtain rfl := hP.isGradedStateSpaceMap_comp hZ hA (hF.composite hX) h₁ h₂ h
    refine (hF.isTotal_gradedMap hP hr hJ X h).unique fun m x => ?_
    show DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (U.sum (sphere r (-m)))) m ((hF.gradedMap hP hr hJ M₂ m).hom
      ((hF.gradedMap hP hr hJ M₁ m).hom x)) = _
    refine (hF.isTotal_gradedMap hP hr hJ M₂ h₂ m _).trans ?_
    refine (congrArg _ (hF.isTotal_gradedMap hP hr hJ M₁ h₁ m x)).trans ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

end IsMonoidalTranslation

end CGP

end
