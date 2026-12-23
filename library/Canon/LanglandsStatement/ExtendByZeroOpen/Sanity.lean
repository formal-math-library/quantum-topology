import Canon.LanglandsStatement.ExtendByZeroOpen
import Canon.Lemmas.SatakeTheory.ExtensionByZero.ClosedPoint
import Canon.Lemmas.SatakeTheory.ExtensionByZero.Intersection

/-!
# Tests of the extension by zero from an open piece of a closed subset

From an open subset to the whole space it is the inclusion `j_! j^* M ⟶ M`, and with restriction to
the closed complement it gives a short exact sequence. It is the identity from a closed subset to
itself, composes with the passages to closures and is zero from the empty subset. On the affine line
it is computed for the complement of the origin and for one of two points.
-/

namespace LanglandsStatement

universe u
open CategoryTheory Limits TopologicalSpace SheafOfModules

noncomputable section

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z Z' : Set X}

attribute [local instance] isIso_trimmedComparison

/-- From a closed subset to itself the map is the identity. -/
theorem extendByZeroOpen_self (hZ : IsClosed Z) (h : IsClosed (Z \ Z)) :
    extendByZeroOpen (R := R) hZ.isLocallyClosed hZ h = 𝟙 _ := by
  refine NatTrans.ext (funext fun M => ?_)
  refine (cancel_epi (trimmedComparison hZ.isLocallyClosed h M)).1 ?_
  refine ((IsIso.hom_inv_id_assoc (trimmedComparison hZ.isLocallyClosed h M) _)).trans ?_
  exact (Category.comp_id _).symm

/-- Followed by restriction to the closure it is the extension by zero from `Z` to its closure. -/
theorem extendByZeroOpen_comp_trans (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
    (h : IsClosed (Z' \ Z))
    (hc : coborder Z' ⊆ coborder (closure Z)) (he : closure (closure Z) ⊆ closure Z')
    (hc' : coborder Z ⊆ coborder (closure Z)) (he' : closure (closure Z) ⊆ closure Z) :
    extendByZeroOpen (R := R) hZ hZ' h ≫
        extendByZeroTrans hZ'.isLocallyClosed isClosed_closure.isLocallyClosed hc he =
      extendByZeroTrans hZ isClosed_closure.isLocallyClosed hc' he' := by
  refine NatTrans.ext (funext fun M => ?_)
  refine (cancel_epi (trimmedComparison hZ h M)).1 ?_
  refine (congrArg (trimmedComparison hZ h M ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (IsIso.hom_inv_id_assoc (trimmedComparison hZ h M) _).trans ?_
  refine coequalizer.hom_ext ?_
  dsimp only [trimmedToClosed, trimmedComparison, extendByZeroTrans, extendByZero]
  simp only [cokernel.map, cokernel.π_desc_assoc, Category.assoc]
  erw [cokernel.π_desc, cokernel.π_desc]
  rfl

/-- Nothing extends from the empty subset. -/
theorem extendByZeroOpen_empty (hZ' : IsClosed Z') (h : IsClosed (Z' \ (∅ : Set X)))
    (M : SheafOfModules.{u} R) :
    (extendByZeroOpen (R := R) (isClosed_empty (X := X)).isLocallyClosed hZ' h).app M = 0 :=
  (isZero_of_stalkAb _ fun _ =>
    isZero_stalkAb_extendByZero (isClosed_empty (X := X)).isLocallyClosed M
      (Set.notMem_empty _)).eq_of_src _ _

/-- At a point of `Z` in `Z'` the map is an isomorphism on stalks. -/
theorem isIso_stalkAb_extendByZeroOpen (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
    (h : IsClosed (Z' \ Z)) (M : SheafOfModules.{u} R) {x : X} (hx : x ∈ Z) (hx' : x ∈ Z') :
    IsIso ((stalkAb R x).map ((extendByZeroOpen (R := R) hZ hZ' h).app M)) := by
  have hxU : x ∈ trimmedCoborder hZ h := ⟨subset_coborder hx, fun hc => hc.2 hx⟩
  have hxW : x ∉ trimmedExterior hZ h := fun hc => hc.2 (subset_closure hx)
  have := isIso_stalkAb_supportedQuotientπ M (trimmedExterior_le hZ h) hxW
  have := isIso_stalkAb_extendByZeroπ hZ'.isLocallyClosed M hx'
  have := isIso_stalkAb_sectionsSupportedInι M hxU
  have hxU' : x ∈ coborderOpens hZ'.isLocallyClosed := subset_coborder hx'
  have := isIso_stalkAb_sectionsSupportedInι M hxU'
  have hle : trimmedCoborder hZ h ≤ coborderOpens hZ'.isLocallyClosed := fun y _ => by
    simp [coborderOpens, coborder_eq_univ_iff.2 hZ']
  have : IsIso ((stalkAb R x).map (sectionsSupportedInOfLE M hle)) :=
    IsIso.of_isIso_fac_right (((stalkAb R x).map_comp _ _).symm.trans
      (congrArg (stalkAb R x).map (sectionsSupportedInOfLE_ι M hle)))
  have : IsIso ((stalkAb R x).map (trimmedToClosed hZ hZ' h M)) := by
    refine IsIso.of_isIso_fac_left
      (f := (stalkAb R x).map (cokernel.π (sectionsSupportedInOfLE M (trimmedExterior_le hZ h))))
      (h := (stalkAb R x).map (sectionsSupportedInOfLE M hle) ≫
        (stalkAb R x).map (extendByZeroπ hZ'.isLocallyClosed M)) ?_
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (stalkAb R x).map (cokernel.π_desc _ _ _)
  change IsIso ((stalkAb R x).map (inv (trimmedComparison hZ h M) ≫ trimmedToClosed hZ hZ' h M))
  rw [Functor.map_comp]
  infer_instance

/-- On the stalks at the common points it is the identity of the stalk of the sheaf. -/
theorem extendByZeroOpen_stalk (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
    (h : IsClosed (Z' \ Z)) (M : SheafOfModules.{u} R) {x : X} (hx : x ∈ Z) (hx' : x ∈ Z') :
    (stalkAb R x).map ((extendByZeroOpen (R := R) hZ hZ' h).app M) ≫
        (stalkExtendByZeroIso hZ'.isLocallyClosed M hx').hom =
      (stalkExtendByZeroIso hZ M hx).hom :=
  isCanonical_extendByZeroOpen hZ hZ' h x hx hx'

/-- From an open `U` to the whole space it is the counit `j_! j^* M ⟶ M`, for any left adjoint
`j_!` of restriction to `U`. -/
theorem extendByZeroOpen_univ {U : Opens X} (h : IsClosed (Set.univ \ (U : Set X)))
    {L : SheafOfModules.{u} (R.over U) ⥤ SheafOfModules.{u} R} (adj : L ⊣ overFunctor R U) :
    ∃ e : overFunctor R U ⋙ L ≅ extendByZero (R := R) U.isOpen.isLocallyClosed, ∀ M,
      e.hom.app M ≫ (extendByZeroOpen U.isOpen.isLocallyClosed isClosed_univ h).app M =
        adj.counit.app M ≫ restrictToClosed M isClosed_univ := by
  obtain ⟨e, he⟩ := exists_comp_leftAdjoint_iso_extendByZero adj
  exact ⟨e, fun M => he M h⟩

/-- An open piece of a closed subset, the subset and the rest of it give a short exact sequence
`0 ⟶ M_Z ⟶ M_{Z'} ⟶ M_{Z' ∖ Z} ⟶ 0`. -/
theorem extendByZeroOpen_shortExact (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hsub : Z ⊆ Z')
    (h : IsClosed (Z' \ Z)) (hc : coborder Z' ⊆ coborder (Z' \ Z))
    (he : closure (Z' \ Z) ⊆ closure Z') (M : SheafOfModules.{u} R) :
    ∃ h0 : (extendByZeroOpen (R := R) hZ hZ' h).app M ≫
        (extendByZeroTrans hZ'.isLocallyClosed h.isLocallyClosed hc he).app M = 0,
      (ShortComplex.mk _ _ h0).ShortExact :=
  ⟨_, shortExact_of_isCanonical (isCanonical_extendByZeroOpen hZ hZ' h)
    (isCanonical_extendByZeroTrans hc he) disjoint_sdiff_self_right
    (Set.union_sdiff_cancel hsub)⟩

/-- An open piece extends by zero injectively. -/
theorem mono_extendByZeroOpen (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hsub : Z ⊆ Z')
    (h : IsClosed (Z' \ Z)) (M : SheafOfModules.{u} R) :
    Mono ((extendByZeroOpen (R := R) hZ hZ' h).app M) :=
  (extendByZeroOpen_shortExact hZ hZ' hsub h (fun _ _ => by simp [coborder_eq_univ_iff.2 h])
    (closure_mono Set.sdiff_subset) M).choose_spec.mono_f

/-- From a piece that is open and closed, followed by restriction to it, it is the identity. -/
theorem extendByZeroOpen_comp_restrict (hZ : IsClosed Z) (hZ' : IsClosed Z') (hsub : Z ⊆ Z')
    (h : IsClosed (Z' \ Z)) (hc : coborder Z' ⊆ coborder Z) (he : closure Z ⊆ closure Z') :
    extendByZeroOpen (R := R) hZ.isLocallyClosed hZ' h ≫
      extendByZeroTrans hZ'.isLocallyClosed hZ.isLocallyClosed hc he = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ((isCanonical_extendByZeroOpen _ hZ' h).comp
    (isCanonical_extendByZeroTrans hc he) (Set.inter_subset_left.trans hsub)).eq isCanonical_id)

section Line

/-- On the affine line the map from the complement of the origin to the line is injective and not
surjective. -/
theorem extendByZeroOpen_puncturedLine :
    Mono ((extendByZeroOpen coordinatePuncturedLine.isOpen.isLocallyClosed isClosed_univ
        isClosed_diff_coordinatePuncturedLine).app coordinateLineUnit) ∧
      ¬ Epi ((extendByZeroOpen coordinatePuncturedLine.isOpen.isLocallyClosed isClosed_univ
        isClosed_diff_coordinatePuncturedLine).app coordinateLineUnit) := by
  refine ⟨mono_extendByZeroOpen _ _ (Set.subset_univ _) _ _, fun hepi => ?_⟩
  have h0 := IsZero.of_epi ((stalkAb _ coordinateOrigin).map
    ((extendByZeroOpen coordinatePuncturedLine.isOpen.isLocallyClosed isClosed_univ
      isClosed_diff_coordinatePuncturedLine).app coordinateLineUnit))
    (isZero_stalkAb_extendByZero coordinatePuncturedLine.isOpen.isLocallyClosed coordinateLineUnit
      fun h => h rfl)
  exact not_isZero_stalkAb_coordinateLineUnit coordinateOrigin (h0.of_iso
    (stalkExtendByZeroIso isClosed_univ.isLocallyClosed coordinateLineUnit
      (Set.mem_univ coordinateOrigin)).symm)

/-- From one of two points of the affine line to both, followed by restriction to the one, it is the
identity. -/
theorem extendByZeroOpen_coordinatePair :
    (extendByZeroOpen isClosed_coordinateOne.isLocallyClosed isClosed_coordinatePair
        isClosed_coordinatePair_diff).app coordinateLineUnit ≫
      (extendByZeroTrans isClosed_coordinatePair.isLocallyClosed
        isClosed_coordinateOne.isLocallyClosed coborder_coordinatePair_subset
        closure_coordinateOne_subset).app coordinateLineUnit = 𝟙 _ :=
  NatTrans.congr_app (extendByZeroOpen_comp_restrict isClosed_coordinateOne isClosed_coordinatePair
    (by simp [coordinatePair]) _ _ _) coordinateLineUnit

end Line

end

end LanglandsStatement
