import Canon.AlgebraicTopology.Spectrum.LSpectrum.Unital
import Mathlib.CategoryTheory.Comma.Over.Pullback

universe u v

open CategoryTheory Limits Opposite

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃)

section Free

variable [HasBinaryCoproducts 𝕃.Algebra]

/-- `M ∨ S`, Mathlib's `(Under.costar S).obj M`, is free under `S` on `M`: every map of
`𝕃`-spectra `f : M → N` into an `𝕃`-spectrum under `S` extends uniquely along `M → M ∨ S` to a
map under `S`.
Catalogue: ht-def-free-l-spectrum-under-s. -/
theorem LSmashStructure.freeUnderSphere_existsUnique (M : 𝕃.Algebra) (N : Under L.sphere)
    (f : M ⟶ N.right) :
    ∃! g : (Under.costar L.sphere).obj M ⟶ N,
      (coprod.inr : M ⟶ L.sphere ⨿ M) ≫ g.right = f := by
  have hM : ((Under.costar L.sphere).obj M).hom = (coprod.inl : L.sphere ⟶ L.sphere ⨿ M) :=
    (Under.costar_obj_hom _ _).trans (coprod.inl_desc _ _)
  refine ⟨Under.homMk (coprod.desc N.hom f : L.sphere ⨿ M ⟶ N.right) ?_, ?_, ?_⟩
  · rw [hM]
    exact coprod.inl_desc _ _
  · exact coprod.inr_desc _ _
  · intro g hg
    refine Under.UnderMorphism.ext ?_
    refine coprod.hom_ext ?_ ?_
    · have := Under.w g
      rw [hM] at this
      exact this.trans (coprod.inl_desc _ _).symm
    · exact hg.trans (coprod.inr_desc _ _).symm

/-- The free `𝕃`-spectrum under `S` (Mathlib's `Under.costar S`) on the initial `𝕃`-spectrum is
`S` itself: its unit `S → ∅ ∨ S` is an isomorphism.
Catalogue: ht-def-free-l-spectrum-under-s. -/
theorem LSmashStructure.isIso_freeUnderSphere_hom_of_isInitial {I : 𝕃.Algebra} (hI : IsInitial I) :
    IsIso ((Under.costar L.sphere).obj I).hom := by
  have hM : ((Under.costar L.sphere).obj I).hom = (coprod.inl : L.sphere ⟶ L.sphere ⨿ I) :=
    (Under.costar_obj_hom _ _).trans (coprod.inl_desc _ _)
  have h : IsIso (coprod.inl : L.sphere ⟶ L.sphere ⨿ I) := by
    refine ⟨⟨coprod.desc (𝟙 _) (hI.to _), coprod.inl_desc _ _, ?_⟩⟩
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc_assoc, Category.id_comp, Category.comp_id]
    · exact hI.hom_ext _ _
  rw [hM]
  exact h

end Free

section Pushouts

variable [HasPushouts 𝕃.Algebra]

/-- `S ◁ N ≅ N`: for `S` under itself, the map `N → S ◁ N` is an isomorphism.
Catalogue: ht-def-mixed-smash-products-of-l-spectra-under-s. -/
theorem LSmashStructure.isIso_mixedSmashLeft_inr_sphere (N : 𝕃.Algebra) :
    IsIso (pushout.inr _ _ : N ⟶ L.sphereMixedSmashLeft (Under.mk (𝟙 L.sphere)) N) := by
  have : IsIso ((L.smash.map (Under.mk (𝟙 L.sphere)).hom).app N) := by
    change IsIso ((L.smash.map (𝟙 L.sphere)).app N)
    rw [CategoryTheory.Functor.map_id]
    exact (inferInstance : IsIso (𝟙 ((L.smash.obj L.sphere).obj N)))
  exact pushout_inr_iso_of_left_iso _ _

/-- If `N` is unital (`λ_N` invertible), `M ∧_𝕃 N → M ◁ N` is an isomorphism.
Catalogue: ht-def-mixed-smash-products-of-l-spectra-under-s. -/
theorem LSmashStructure.isIso_mixedSmashLeft_inl (M : Under L.sphere) (N : 𝕃.Algebra)
    [IsIso (L.unitMap.app N)] :
    IsIso (pushout.inl _ _ : (L.smash.obj M.right).obj N ⟶ L.sphereMixedSmashLeft M N) :=
  pushout_inl_iso_of_right_iso _ _

/-- `N ▷ S ≅ N`: for `S` under itself, the map `N → N ▷ S` is an isomorphism.
Catalogue: ht-def-mixed-smash-products-of-l-spectra-under-s. -/
theorem LSmashStructure.isIso_mixedSmashRight_inr_sphere (N : 𝕃.Algebra) :
    IsIso (pushout.inr _ _ : N ⟶ L.sphereMixedSmashRight N (Under.mk (𝟙 L.sphere))) := by
  have : IsIso ((L.smash.obj N).map (Under.mk (𝟙 L.sphere)).hom) := by
    change IsIso ((L.smash.obj N).map (𝟙 L.sphere))
    rw [CategoryTheory.Functor.map_id]
    exact (inferInstance : IsIso (𝟙 ((L.smash.obj N).obj L.sphere)))
  exact pushout_inr_iso_of_left_iso _ _

/-- If `N` is unital (`λ_N` invertible), `N ∧_𝕃 M → N ▷ M` is an isomorphism.
Catalogue: ht-def-mixed-smash-products-of-l-spectra-under-s. -/
theorem LSmashStructure.isIso_mixedSmashRight_inl (N : 𝕃.Algebra) (M : Under L.sphere)
    [IsIso (L.unitMap.app N)] :
    IsIso (pushout.inl _ _ : (L.smash.obj N).obj M.right ⟶ L.sphereMixedSmashRight N M) :=
  pushout_inl_iso_of_right_iso _ _

/-- `M ◁ N` is the free module `R⟨N⟩` of `LSpectrum.Basic` taken with `R = M` and unit `η`: the
same pushout of `M ∧_𝕃 N ← S ∧_𝕃 N → N`.
Catalogue: ht-def-mixed-smash-products-of-l-spectra-under-s. -/
theorem LSmashStructure.sphereMixedSmashLeft_eq_freeModule (M : Under L.sphere)
    (N : 𝕃.Algebra) : L.sphereMixedSmashLeft M N = L.freeModule M.hom N :=
  rfl

section Unital

variable {L}
variable (hS : (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere)

/-- `S` is a left unit for `⋆_𝕃`: `S ⋆_𝕃 N ≅ N` under `S`, by `N → S ∪_S N → S ⋆_𝕃 N`.
Catalogue: ht-def-unital-operadic-smash-product-of-l-spectra-under-s. -/
theorem LSmashStructure.unitalSmash_sphere_iso (N : Under L.sphere) :
    Nonempty (LSmashStructure.sphereUnitalSmash hS (Under.mk (𝟙 L.sphere)) N ≅ N) := by
  set S₀ : Under L.sphere := Under.mk (𝟙 L.sphere)
  have h₀ : IsIso S₀.hom := by
    change IsIso (𝟙 L.sphere)
    infer_instance
  have h₁ : IsIso ((L.smash.map S₀.hom).app L.sphere) := inferInstance
  have h₂ : IsIso ((L.smash.map S₀.hom).app N.right) := inferInstance
  have hθ : IsIso (L.unitalSmashθ S₀ N) := by
    have e : pushout.inr _ _ ≫ L.unitalSmashθ S₀ N = (L.smash.map S₀.hom).app N.right :=
      pushout.inr_desc _ _ _
    have : IsIso (pushout.inr _ _ ≫ L.unitalSmashθ S₀ N) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_left (pushout.inr _ _) _
  have hi₁ : IsIso (pushout.inr S₀.hom N.hom) := pushout_inr_iso_of_left_iso _ _
  have hi₂ : IsIso (pushout.inl (LSmashStructure.unitalSmashΔ hS S₀ N) (L.unitalSmashθ S₀ N)) :=
    pushout_inl_iso_of_right_iso _ _
  refine ⟨(Under.isoMk (@asIso _ _ _ _ _ hi₁ ≪≫ @asIso _ _ _ _ _ hi₂) ?_).symm⟩
  exact (pushout.condition_assoc _).symm

/-- The canonical map `M ◁ N → M ⋆_𝕃 N`: the maps `M ∧_𝕃 N → M ⋆_𝕃 N` and
`N → M ∪_S N → M ⋆_𝕃 N` agree on `S ∧_𝕃 N`, so factor through the mixed smash product.
Catalogue: ht-def-unital-operadic-smash-product-of-l-spectra-under-s. -/
theorem LSmashStructure.exists_mixedSmashLeft_to_unitalSmash (M N : Under L.sphere) :
    ∃ φ : L.sphereMixedSmashLeft M N.right ⟶ (LSmashStructure.sphereUnitalSmash hS M N).right,
      pushout.inl _ _ ≫ φ = pushout.inr (LSmashStructure.unitalSmashΔ hS M N)
        (L.unitalSmashθ M N) ∧
      pushout.inr _ _ ≫ φ = pushout.inr M.hom N.hom ≫
        pushout.inl (LSmashStructure.unitalSmashΔ hS M N) (L.unitalSmashθ M N) := by
  have w : (L.smash.map M.hom).app N.right ≫
      pushout.inr (LSmashStructure.unitalSmashΔ hS M N) (L.unitalSmashθ M N) =
      L.unitMap.app N.right ≫ pushout.inr M.hom N.hom ≫
        pushout.inl (LSmashStructure.unitalSmashΔ hS M N) (L.unitalSmashθ M N) := by
    have hθ : pushout.inr _ _ ≫ L.unitalSmashθ M N = (L.smash.map M.hom).app N.right :=
      pushout.inr_desc _ _ _
    have hΔ : pushout.inr _ _ ≫ LSmashStructure.unitalSmashΔ hS M N =
        L.unitMap.app N.right ≫ pushout.inr _ _ :=
      pushout.inr_desc _ _ _
    rw [← hθ, Category.assoc, ← pushout.condition, ← Category.assoc, hΔ, Category.assoc]
  exact ⟨pushout.desc _ _ w, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

/-- For S-modules `M`, `N` (with `S` itself an S-module, EKMM I.8), the map
`M ∧_𝕃 N → M ⋆_𝕃 N` is an isomorphism: `Δ` is then invertible.
Catalogue: ht-def-unital-operadic-smash-product-of-l-spectra-under-s. -/
theorem LSmashStructure.isIso_unitalSmash_inr_of_isIso_unitMap (M N : Under L.sphere)
    [IsIso (L.unitMap.app L.sphere)] [IsIso (L.unitMap.app M.right)]
    [IsIso (L.unitMap.app N.right)] :
    IsIso (pushout.inr _ _ : (L.smash.obj M.right).obj N.right ⟶
      (LSmashStructure.sphereUnitalSmash hS M N).right) := by
  have hu : (L.smash.obj L.sphere).map M.hom ≫ L.unitMap.app M.right =
      L.unitMap.app L.sphere ≫ M.hom := L.unitMap.naturality M.hom
  have hv : (L.smash.obj L.sphere).map N.hom ≫ L.unitMap.app N.right =
      L.unitMap.app L.sphere ≫ N.hom := L.unitMap.naturality N.hom
  have e₁ : (L.smash.map M.hom).app L.sphere ≫
      (L.braid M.right L.sphere).hom ≫ L.unitMap.app M.right =
      L.unitMap.app L.sphere ≫ M.hom := by
    rw [reassoc_of% (L.braid_naturality_left M.hom L.sphere), hu, reassoc_of% hS]
  have hΔ : LSmashStructure.unitalSmashΔ hS M N =
      pushout.map _ _ M.hom N.hom ((L.braid M.right L.sphere).hom ≫ L.unitMap.app M.right)
        (L.unitMap.app N.right) (L.unitMap.app L.sphere) e₁ hv := by
    refine pushout.hom_ext ?_ ?_
    · rw [LSmashStructure.unitalSmashΔ, pushout.inl_desc, pushout.inl_desc, Category.assoc]
    · rw [LSmashStructure.unitalSmashΔ, pushout.inr_desc, pushout.inr_desc]
  have : IsIso (LSmashStructure.unitalSmashΔ hS M N) := by
    rw [hΔ]
    infer_instance
  exact pushout_inr_iso_of_left_iso _ _

end Unital

end Pushouts

/-- The transpose of `x ≫ λ_N : X → F_𝕃(S, N)` is `x` precomposed with the right unit
`λ ∘ τ : X ∧_𝕃 S → X`. -/
theorem LSmashStructure.homEquiv_symm_comp_unitAdjoint {X N : 𝕃.Algebra} (x : X ⟶ N) :
    ((L.adj L.sphere).homEquiv X N).symm (x ≫ L.unitAdjoint N) =
      ((L.braid X L.sphere).hom ≫ L.unitMap.app X) ≫ x := by
  rw [LSmashStructure.unitAdjoint, Adjunction.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply, Functor.flip_obj_map,
    reassoc_of% (L.braid_naturality_left x L.sphere), Category.assoc]
  congr 1
  exact L.unitMap.naturality x

/-- `N` is counital iff every map out of `X ∧_𝕃 S` into `N` factors uniquely through the right
unit `λ ∘ τ : X ∧_𝕃 S → X` (the Yoneda form of `λ : N ≅ F_𝕃(S, N)`).
Catalogue: ht-def-counital-l-spectrum-and-the-mirror-category-s. -/
theorem LSmashStructure.isCounital_iff_bijective (N : 𝕃.Algebra) :
    L.IsCounital N ↔ ∀ X : 𝕃.Algebra,
      Function.Bijective fun x : X ⟶ N => ((L.braid X L.sphere).hom ≫ L.unitMap.app X) ≫ x := by
  have key : ∀ X : 𝕃.Algebra, (fun x : X ⟶ N => ((L.braid X L.sphere).hom ≫ L.unitMap.app X) ≫ x) =
      ((L.adj L.sphere).homEquiv X N).symm ∘ fun x => x ≫ L.unitAdjoint N := by
    intro X
    funext x
    exact (L.homEquiv_symm_comp_unitAdjoint x).symm
  constructor
  · intro h X
    have : IsIso (L.unitAdjoint N) := h
    rw [key]
    refine (Equiv.bijective _).comp ⟨fun a b hab => ?_, fun y => ⟨y ≫ inv (L.unitAdjoint N), ?_⟩⟩
    · have h := congrArg (· ≫ inv (L.unitAdjoint N)) hab
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
      exact h
    · simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro h
    refine isIso_of_yoneda_map_bijective _ fun X => ?_
    have e : (fun x : X ⟶ N => x ≫ L.unitAdjoint N) = ((L.adj L.sphere).homEquiv X N) ∘
        fun x : X ⟶ N => ((L.braid X L.sphere).hom ≫ L.unitMap.app X) ≫ x := by
      rw [key]
      funext x
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [e]
    exact (Equiv.bijective _).comp (h X)

/-- The trivial (terminal) `𝕃`-spectrum is counital.
Catalogue: ht-def-counital-l-spectrum-and-the-mirror-category-s. -/
theorem LSmashStructure.isCounital_of_isTerminal {T : 𝕃.Algebra} (hT : IsTerminal T) :
    L.IsCounital T := by
  have hF : IsTerminal ((L.function.obj (op L.sphere)).obj T) :=
    IsTerminal.ofUniqueHom (fun X => (L.adj L.sphere).homEquiv X T (hT.from _))
      fun X m => ((L.adj L.sphere).homEquiv X T).symm.injective (hT.hom_ext _ _)
  exact ⟨⟨hT.from _, hT.hom_ext _ _, hF.hom_ext _ _⟩⟩

/-- The example of EKMM II.2: once `λ_S : S ∧_𝕃 S → S` is invertible, `F_𝕃(S, N)` is counital for
every `𝕃`-spectrum `N`.
Catalogue: ht-def-counital-l-spectrum-and-the-mirror-category-s. -/
theorem LSmashStructure.isCounital_function_sphere [IsIso (L.unitMap.app L.sphere)]
    (N : 𝕃.Algebra) : L.IsCounital ((L.function.obj (op L.sphere)).obj N) := by
  rw [isCounital_iff_bijective]
  intro X
  have h₁ : IsIso (L.unitMap.app ((L.smash.obj L.sphere).obj X)) := by
    have e : L.unitMap.app ((L.smash.obj L.sphere).obj X) =
        (L.assoc L.sphere L.sphere X).inv ≫ (L.smash.map (L.unitMap.app L.sphere)).app X := by
      rw [← L.unitMap_assoc, Iso.inv_hom_id_assoc]
    rw [e]
    infer_instance
  have h₂ : IsIso (L.unitMap.app ((L.smash.obj X).obj L.sphere)) := by
    have e : L.unitMap.app ((L.smash.obj X).obj L.sphere) =
        inv ((L.smash.obj L.sphere).map (L.braid L.sphere X).hom) ≫
          L.unitMap.app ((L.smash.obj L.sphere).obj X) ≫ (L.braid L.sphere X).hom := by
      rw [IsIso.eq_inv_comp]
      exact L.unitMap.naturality (L.braid L.sphere X).hom
    rw [e]
    infer_instance
  set ρ := (L.braid X L.sphere).hom ≫ L.unitMap.app X
  have h₃ : IsIso ((L.smash.flip.obj L.sphere).map ρ) := by
    rw [Functor.map_comp, Functor.flip_obj_map, Functor.flip_obj_map, ← L.unitMap_assoc]
    infer_instance
  have e : (fun x : X ⟶ (L.function.obj (op L.sphere)).obj N => ρ ≫ x) =
      (L.adj L.sphere).homEquiv _ N ∘ (fun g => (L.smash.flip.obj L.sphere).map ρ ≫ g) ∘
        ((L.adj L.sphere).homEquiv X N).symm := by
    funext x
    dsimp only [Function.comp_apply]
    rw [Adjunction.homEquiv_naturality_left]
    exact congrArg (ρ ≫ ·) (Equiv.apply_symm_apply ((L.adj L.sphere).homEquiv X N) x).symm
  rw [e]
  refine (Equiv.bijective _).comp (Function.Bijective.comp ⟨fun a b hab => ?_, fun y =>
    ⟨inv ((L.smash.flip.obj L.sphere).map ρ) ≫ y, ?_⟩⟩ (Equiv.bijective _))
  · have h := congrArg (inv ((L.smash.flip.obj L.sphere).map ρ) ≫ ·) hab
    simp only [IsIso.inv_hom_id_assoc] at h
    exact h
  · simp only [IsIso.hom_inv_id_assoc]

/-- Every object of the mirror category `𝓜^S` is counital.
Catalogue: ht-def-counital-l-spectrum-and-the-mirror-category-s. -/
theorem LSmashStructure.CounitalLSpectrum.isIso_unitAdjoint (N : L.CounitalLSpectrum) :
    IsIso (L.unitAdjoint N.obj) :=
  N.property

end CoordinateFree
