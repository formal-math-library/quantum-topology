import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback

/-!
# Inverse images along the identity and restriction of sections

Pulling back sections along the identity is restriction, so on a quasi-coherent module restriction
between affine opens is a base change along restriction of functions.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackId_hom_pullbackSection`.
* `AlgebraicGeometry.Scheme.Modules.isBaseChangeMap_res`.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

variable {Y : Scheme.{u}}

/-- Pulling back along the identity is restriction. -/
theorem pullbackId_hom_pullbackSection (M : Y.Modules) {U V : Y.Opens} (h : V ≤ U)
    (x : Γ(M, U)) :
    ((pullbackId Y).hom.app M).app V (pullbackSectionHom (𝟙 Y) M h x) = M.res h x := by
  have key := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction (𝟙 Y))
    (pullbackId Y).hom M
  rw [conjugateEquiv_pullbackId_hom] at key
  have e := congr(($key).app U x)
  let L := (pullbackId Y).hom.app M
  refine (ConcreteCategory.congr_hom (L.mapPresheaf.naturality (homOfLE h).op)
    (((pullbackPushforwardAdjunction (𝟙 Y)).unit.app M).app U x)).trans ?_
  exact congrArg (M.res h) e.symm

/-- The identity morphism acts on functions by restriction. -/
theorem id_appLE {U V : Y.Opens} (h : V ≤ U) :
    (𝟙 Y : Y ⟶ Y).appLE U V h = Y.presheaf.map (homOfLE h).op := by
  simp [Scheme.Hom.appLE]

/-- Restriction of sections of a quasi-coherent module between affine opens is a base change
along restriction of functions. -/
theorem isBaseChangeMap_res (M : Y.Modules) [M.IsQuasicoherent] {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (Y.presheaf.map (homOfLE h).op).hom.IsBaseChangeMap (M.presheaf.map (homOfLE h).op).hom := by
  have h' : V ≤ 𝟙 Y ⁻¹ᵁ U := h
  have hself : V ≤ 𝟙 Y ⁻¹ᵁ V := le_rfl
  let e : Γ(M, V) ≃+ Γ((pullback (𝟙 Y)).obj M, V) := AddEquiv.ofBijective _
    (bijective_pullbackSection_of_isOpenImmersion (𝟙 Y) M hself (by simp))
  have happ : (𝟙 Y : Y ⟶ Y).appLE U V h' = Y.presheaf.map (homOfLE h).op := id_appLE h
  have happ' : (𝟙 Y : Y ⟶ Y).appLE V V hself = 𝟙 _ :=
    (id_appLE le_rfl).trans (Y.presheaf.map_id _)
  have hbc := isBaseChangeMap_pullbackSection (𝟙 Y) M hU hV h'
  refine hbc.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _)
    (fun r => (ConcreteCategory.congr_hom happ r).symm) (AddEquiv.refl _) e.symm (fun _ _ => rfl)
    (fun s y => e.injective ?_) (fun x => e.injective ?_)
  · rw [e.apply_symm_apply]
    refine Eq.trans ?_ (pullbackSection_smul M hself s (e.symm y)).symm
    rw [happ']
    exact congrArg (s • ·) (e.apply_symm_apply y).symm
  · rw [e.apply_symm_apply]
    exact pullbackSection_res M hself h x

end Scheme.Modules

end AlgebraicGeometry
