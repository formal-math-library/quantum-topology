import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Basic
import Canon.Lemmas.MicrolocalSheaf.Derived.Cut

/-!
# Direct images with proper supports along closed embeddings

A section of the direct image of a sheaf along a closed embedding `i` has proper support over the
target of `f` if and only if it has, as a section of the sheaf, proper support for `f ∘ i`. So the
direct images with proper supports compose: `f_! i_* = (f ∘ i)_!`.

## Main results

* `ComplementaryLemmas.pushforwardProperIso`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite Topology TopCat.Sheaf
  TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}} {i : Z ⟶ X} (hi : IsClosedEmbedding i)
  (f : X ⟶ Y)

include hi in
/-- Along a closed embedding the condition on the support of a section is the same before and after
the direct image. -/
theorem hasProperSupport_pushforward_iff (F : Z.Sheaf (ModuleCat.{u} R)) {V : Opens Y}
    (s : F.obj.obj (op ((Opens.map (i ≫ f)).obj V))) :
    HasProperSupport (f := f) ((pushforward (ModuleCat.{u} R) i).obj F).obj s ↔
      HasProperSupport (f := i ≫ f) F.obj s := by
  constructor
  · rintro ⟨C, hC, hK, h₀⟩
    refine ⟨i ⁻¹' C, hC.preimage hi.continuous, fun K hKV hK' ↦ ?_, fun z hz hzC ↦ ?_⟩
    · exact hi.isCompact_preimage (hK K hKV hK')
    · obtain ⟨W, hW, hzW, h⟩ := h₀ (i z) hz hzC
      exact ⟨(Opens.map i).obj W, fun y hy ↦ hW hy, hzW, h⟩
  · rintro ⟨C, hC, hK, h₀⟩
    refine ⟨i '' C, hi.isClosedMap _ hC, fun K hKV hK' ↦ ?_, fun x hx hxC ↦ ?_⟩
    · have : i '' C ∩ f ⁻¹' K = i '' (C ∩ (i ≫ f) ⁻¹' K) := by
        rw [← Set.image_inter_preimage]
        rfl
      rw [this]
      exact (hK K hKV hK').image hi.continuous
    · let W : Opens X := (Opens.map f).obj V ⊓ ⟨(i '' C)ᶜ, (hi.isClosedMap _ hC).isOpen_compl⟩
      have hW : W ≤ (Opens.map f).obj V := inf_le_left
      refine ⟨W, hW, ⟨hx, hxC⟩, ?_⟩
      -- the section is locally zero on the preimage of `W`
      refine TopCat.Presheaf.section_ext F ((Opens.map i).obj W) _ _ fun z hz ↦ ?_
      obtain ⟨N, hN, hzN, h⟩ := h₀ z hz.1 fun hzC ↦ hz.2 ⟨z, hzC, rfl⟩
      have hW' : (Opens.map i).obj W ≤ (Opens.map (i ≫ f)).obj V := fun y hy ↦ hy.1
      have e₁ := F.presheaf.germ_res_apply (homOfLE hW') z hz s
      have e₂ := F.presheaf.germ_res_apply (homOfLE hN) z hzN s
      refine e₁.trans (e₂.symm.trans ?_)
      exact (congrArg (F.presheaf.germ N z hzN).hom h).trans
        ((map_zero (F.presheaf.germ N z hzN).hom).trans
          (map_zero (F.presheaf.germ ((Opens.map i).obj W) z hz).hom).symm)

/-- The sections with proper support, before and after the direct image along a closed
embedding. -/
def pushforwardProperSupportIso :
    pushforward (ModuleCat.{u} R) i ⋙ sheafToPresheaf _ _ ⋙ properSupportPresheaf R f ≅
      sheafToPresheaf _ _ ⋙ properSupportPresheaf R (i ≫ f) :=
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun _ ↦ LinearEquiv.toModuleIso
    { toFun := fun s ↦ ⟨s.1, (hasProperSupport_pushforward_iff hi f F _).1 s.2⟩
      invFun := fun s ↦ ⟨s.1, (hasProperSupport_pushforward_iff hi f F _).2 s.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) fun _ ↦ rfl) fun _ ↦ rfl

/-- The direct images with proper supports compose when the first map is a closed embedding. -/
def pushforwardProperIso : pushforward (ModuleCat.{u} R) i ⋙ properPushforwardModule R f ≅
    properPushforwardModule R (i ≫ f) :=
  Functor.isoWhiskerRight (pushforwardProperSupportIso hi f) (presheafToSheaf _ _)

/-! ### Subspaces that are open and closed -/

variable (hi' : IsOpenEmbedding i)

include hi in
/-- The direct image along the inclusion of an open and closed subspace is the extension by
zero. -/
theorem isIso_extendByZero_counit_pushforward (F : Z.Sheaf (ModuleCat.{u} R)) :
    IsIso ((extendByZeroAdjunction (R := R) hi').counit.app
      ((pushforward (ModuleCat.{u} R) i).obj F)) := by
  let adj := extendByZeroAdjunction (R := R) hi'
  have := isIso_extendByZeroUnit (R := R) hi'
  refine isIso_of_moduleStalk _ fun x ↦ ?_
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    have h : IsIso ((pullback (ModuleCat.{u} R) i).map
        (adj.counit.app ((pushforward (ModuleCat.{u} R) i).obj F))) :=
      have : IsIso (adj.unit.app ((pullback (ModuleCat.{u} R) i).obj
            ((pushforward (ModuleCat.{u} R) i).obj F)) ≫ (pullback (ModuleCat.{u} R) i).map
              (adj.counit.app ((pushforward (ModuleCat.{u} R) i).obj F))) := by
        rw [adj.right_triangle_components]; exact IsIso.id _
      IsIso.of_isIso_comp_left (adj.unit.app _) _
    exact (NatIso.isIso_map_iff (pullbackStalkIso (R := R) i z) _).1
      (inferInstanceAs (IsIso ((moduleStalk R z).map _)))
  · exact ⟨0, (isZero_extendByZero_stalk hi' hx _).eq_of_src _ _,
      (isZero_pushforward_stalk hi hx F).eq_of_src _ _⟩

/-- The extension by zero from an open and closed subspace is the direct image. -/
def extendByZeroIsoPushforward :
    Microlocal.extendByZero (R := R) hi' ≅ pushforward (ModuleCat.{u} R) i :=
  have := isIso_openCounit (R := R) hi'
  have (F : Z.Sheaf (ModuleCat.{u} R)) : IsIso ((Functor.whiskerLeft
      (pushforward (ModuleCat.{u} R) i) (extendByZeroAdjunction (R := R) hi').counit).app F) :=
    isIso_extendByZero_counit_pushforward hi hi' F
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (pushforward (ModuleCat.{u} R) i)
    (extendByZeroAdjunction (R := R) hi').counit)
  (Functor.isoWhiskerRight (asIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).counit)
    (Microlocal.extendByZero hi')).symm ≪≫ Functor.associator _ _ _ ≪≫
    asIso (Functor.whiskerLeft (pushforward (ModuleCat.{u} R) i)
      (extendByZeroAdjunction (R := R) hi').counit) ≪≫ Functor.rightUnitor _

/-- The direct image from an open and closed subspace is left adjoint to the restriction. -/
def pushforwardPullbackAdjunction :
    pushforward (ModuleCat.{u} R) i ⊣ pullback (ModuleCat.{u} R) i :=
  (extendByZeroAdjunction (R := R) hi').ofNatIsoLeft (extendByZeroIsoPushforward hi hi')

end ComplementaryLemmas
