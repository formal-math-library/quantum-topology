import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.OpenPart

/-!
# Sections of the parts of a module over opens

A module and its part over an open have the same inverse image along a morphism that lands in the
open.  The global sections of the part over the image of an open immersion are those of the inverse
image, and global sections of the parts over the affine opens that agree under restriction come from
a global section of the module.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_toOpenPart`;
* `AlgebraicGeometry.Scheme.Modules.bijective_pullbackSection_openPart`;
* `AlgebraicGeometry.Scheme.Modules.exists_section_of_affineOpens`.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Over an open a module is its part over it. -/
theorem isIso_pullback_map_toOpenPart (f : Y ⟶ X) {U : X.Opens} (h : f ⁻¹ᵁ U = ⊤)
    (M : X.Modules) : IsIso ((pullback f).map ((toOpenPart U).app M)) := by
  have h₁ : IsIso ((restrictFunctor U.ι).map ((restrictAdjunction U.ι).unit.app M)) :=
    isIso_of_comp_hom_eq_id _ ((restrictAdjunction U.ι).left_triangle_components M)
  have h₂ : IsIso ((pullback U.ι).map ((toOpenPart U).app M)) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι) _).1 h₁
  let g : Y ⟶ U := IsOpenImmersion.lift U.ι f (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact h.ge (trivial : y ∈ (⊤ : TopologicalSpace.Opens _)))
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  rw [← hg]
  refine (NatIso.isIso_map_iff (pullbackComp g U.ι) _).1 ?_
  exact inferInstanceAs (IsIso ((pullback g).map ((pullback U.ι).map ((toOpenPart U).app M))))

/-- Restriction to an equal open is bijective. -/
theorem bijective_res_of_le (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (h' : U ≤ V) :
    Function.Bijective (M.res h) := by
  obtain rfl := le_antisymm h h'
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr Function.bijective_id
  exact res_self x

/-- The part of a module over the image of an open immersion has the sections of its inverse
image. -/
theorem bijective_pullbackSection_openPart (j : Y ⟶ X) [IsOpenImmersion j] {U : X.Opens}
    (hj : Set.range j = (U : Set X)) (M : X.Modules) :
    Function.Bijective (pullbackSectionHom j ((openPart U).obj M) (U := ⊤) (V := ⊤) le_rfl) := by
  have hU : j ''ᵁ ⊤ = U := TopologicalSpace.Opens.ext ((Set.image_univ).trans hj)
  have h : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ U := fun y _ => hj.le ⟨y, rfl⟩
  have e : ⇑(pullbackSectionHom j ((openPart U).obj M) (U := ⊤) (V := ⊤) le_rfl) =
      pullbackSectionHom j ((openPart U).obj M) h ∘ ((openPart U).obj M).res (le_top : U ≤ ⊤) :=
    funext fun x => (pullbackSection_res _ h le_top x).symm
  rw [e]
  refine (bijective_pullbackSection_of_isOpenImmersion j _ h hU).comp ?_
  have hb := bijective_res_of_le M (U.ι.image_mono (U.ι.preimage_mono (le_top : U ≤ ⊤)))
    (((partOpen_eq U ⊤).le.trans (le_inf inf_le_left inf_le_left)).trans (partOpen_eq U U).ge)
  have hr : ∀ x : Γ((openPart U).obj M, ⊤), partSection (((openPart U).obj M).res
      (le_top : U ≤ ⊤) x) = M.res (U.ι.image_mono (U.ι.preimage_mono (le_top : U ≤ ⊤)))
        (partSection x) := fun x => openPart_map_eq_res le_top x
  exact ⟨fun x y hxy => hb.1 ((hr x).symm.trans ((congrArg partSection hxy).trans (hr y))),
    fun y => (hb.2 (partSection y)).imp fun x hx => (hr x).trans hx⟩

/-- **Global sections of the parts over the affine opens** that agree under restriction come from a
global section. -/
theorem exists_section_of_affineOpens [X.IsSeparated] (M : X.Modules)
    (g : ∀ U : X.Opens, IsAffineOpen U → Γ((openPart U).obj M, ⊤))
    (hg : ∀ U U' hU hU' (h : U' ≤ U), partRes h M ⊤ (g U hU) = g U' hU') :
    ∃ s : Γ(M, ⊤), ∀ U hU, ((toOpenPart U).app M).app ⊤ s = g U hU := by
  let F : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
  have hc : TopCat.Presheaf.IsCompatible F.1 (fun U : {U : X.Opens // IsAffineOpen U} =>
      partOpen U.1 ⊤) (fun U => partSection (g U.1 U.2)) := fun U V => by
    have hUV := U.2.inf V.2
    have h : partOpen U.1 ⊤ ⊓ partOpen V.1 ⊤ ≤ partOpen (U.1 ⊓ V.1) ⊤ := by
      rw [partOpen_eq, partOpen_eq, partOpen_eq]
      exact fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, trivial⟩
    have h₁ := congrArg (M.res h) (hg U.1 _ U.2 hUV inf_le_left)
    have h₂ := congrArg (M.res h) (hg V.1 _ V.2 hUV inf_le_right)
    exact (res_res _ _ _).symm.trans ((h₁.trans h₂.symm).trans (res_res _ _ _))
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun U : {U : X.Opens // IsAffineOpen U} =>
    partOpen U.1 ⊤) ⊤ (fun U => homOfLE le_top) (fun x _ => by
      obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, (partOpen_eq U ⊤).ge ⟨hxU, trivial⟩⟩)
    (fun U => partSection (g U.1 U.2)) hc
  exact ⟨s, fun U hU => (congrArg (fun t => t s) (toOpenPart_app_app U M ⊤)).trans (hs ⟨U, hU⟩)⟩

end AlgebraicGeometry.Scheme.Modules
