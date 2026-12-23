import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The terms of the Čech complex of a base change

For a cartesian square over `Spec A' ⟶ Spec A`, a quasi-coherent `M` and affine opens of a
separated scheme, the pullback of sections over each intersection is a base change along
`A ⟶ A'`. So the adjunct of the map of Čech systems of modules is invertible on non-empty sets
of indices.

## Main results

* `isBaseChangeMap_pullbackSection_preimage`: base change over an affine open.
* `isIso_transpose_cechModulePullbackSystem`: the adjunct on non-empty sets.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A A' : CommRingCat.{u}} {φ : A ⟶ A'} {X X' : Scheme.{u}} {f : X ⟶ Spec A}
  {f' : X' ⟶ Spec A'} {g : X' ⟶ X}

/-- In a cartesian square over affine bases the upper map is affine. -/
lemma isAffineHom_of_isPullback_spec (H : IsPullback g f' f (Spec.map φ)) : IsAffineHom g :=
  MorphismProperty.of_isPullback H.flip inferInstance

/-- The functions of the base on an open, through the whole base. -/
lemma baseToSections_eq_appLE (W : X.Opens) :
    baseToSections f W = (Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ W le_top := by
  rw [baseToSections, Scheme.Hom.appTop, Scheme.Hom.appLE]

/-- Over an affine open and its preimage, pullback of sections is base change along `A ⟶ A'`. -/
theorem isBaseChangeMap_pullbackSection_preimage (H : IsPullback g f' f (Spec.map φ))
    (M : X.Modules) [M.IsQuasicoherent] {D : X.Opens} (hD : IsAffineOpen D) {D' : X'.Opens}
    (hD' : D' = g ⁻¹ᵁ D) :
    letI := Module.compHom Γ(M, D) (baseToSections f D).hom
    letI := Module.compHom Γ((pullback g).obj M, D') (baseToSections f' D').hom
    φ.hom.IsBaseChangeMap (pullbackSectionHom g M hD'.le) := by
  have := isAffineHom_of_isPullback_spec H
  have hDaff : IsAffineOpen D' := hD' ▸ hD.preimage g
  have hUY : D' = f' ⁻¹ᵁ ⊤ ⊓ g ⁻¹ᵁ D := by simp [hD']
  have hle : (⊤ : (Spec A').Opens) ≤ (Spec.map φ) ⁻¹ᵁ (⊤ : (Spec A).Opens) := by simp
  have hp := (isIso_pushoutSection_iff H.flip (US := ⊤) (UX := ⊤) (UT := D) le_top hle hUY).1
    (isIso_pushoutSection_of_isAffineOpen H.flip le_top hle hUY (isAffineOpen_top _) hD
      (isAffineOpen_top _))
  let := Module.compHom Γ(M, D) (f.appLE ⊤ D le_top).hom
  let := Module.compHom Γ((pullback g).obj M, D') (f'.appLE ⊤ D' (by simp)).hom
  have h₁ : ((Spec.map φ).appLE ⊤ ⊤ hle).hom.IsBaseChangeMap (pullbackSectionHom g M hD'.le) :=
    CommRingCat.isBaseChangeMap_comp_of_isPushout hp
      (isBaseChangeMap_pullbackSection g M hD hDaff hD'.le)
  refine @RingHom.IsBaseChangeMap.of_addEquiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Module.compHom Γ(M, D) (baseToSections f D).hom) _
    (Module.compHom Γ((pullback g).obj M, D') (baseToSections f' D').hom) _ h₁
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv (Scheme.ΓSpecIso A').commRingCatIsoToRingEquiv
    ?_ (AddEquiv.refl _) (AddEquiv.refl _) ?_ ?_ fun _ ↦ rfl
  · intro r
    have e : (Spec.map φ).appLE ⊤ ⊤ hle ≫ (Scheme.ΓSpecIso A').hom =
        (Scheme.ΓSpecIso A).hom ≫ φ := by
      rw [← Scheme.ΓSpecIso_naturality, Scheme.Hom.appTop, Scheme.Hom.appLE]
      simp
    exact (ConcreteCategory.congr_hom e r).symm
  · intro r x
    show f.appLE ⊤ D le_top r • x = baseToSections f D ((Scheme.ΓSpecIso A).hom r) • x
    rw [baseToSections_eq_appLE, ← ConcreteCategory.comp_apply, Iso.hom_inv_id_assoc]
  · intro r x
    show f'.appLE ⊤ D' _ r • x = baseToSections f' D' ((Scheme.ΓSpecIso A').hom r) • x
    rw [baseToSections_eq_appLE, ← ConcreteCategory.comp_apply, Iso.hom_inv_id_assoc]

variable {ι : Type}

/-- The adjunct of the map of Čech systems of modules is invertible on non-empty sets. -/
theorem isIso_transpose_cechModulePullbackSystem [X.IsSeparated]
    (H : IsPullback g f' f (Spec.map φ)) (M : X.Modules) [M.IsQuasicoherent] {U : ι → X.Opens}
    (haff : ∀ i, IsAffineOpen (U i)) {s : Finset ι} (hs : s.Nonempty) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom).homEquiv _ _).symm
      ((cechModulePullbackSystem g M U f f' H.w).app s)) := by
  let β := (cechModulePullbackSystem g M U f f' H.w).app s
  let := Module.compHom Γ(M, s.inf U) (baseToSections f (s.inf U)).hom
  let := Module.compHom Γ((pullback g).obj M, s.inf (preimageCover g U))
    (baseToSections f' (s.inf (preimageCover g U))).hom
  let eM := cechTermEquiv f U M s
  let eN := cechTermEquiv f' (preimageCover g U) ((pullback g).obj M) s
  have hu : φ.hom.IsBaseChangeMap
      (N := (cechModuleSystem f' (preimageCover g U) ((pullback g).obj M)).obj s)
      β.hom.toAddMonoidHom := by
    refine (isBaseChangeMap_pullbackSection_preimage H M (isAffineOpen_finsetInf haff hs)
      (inf_preimageCover g U s)).of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ ↦ rfl)
      eM.symm eN.symm (fun r x ↦ eM.injective ?_) (fun r y ↦ eN.injective ?_)
      (fun x ↦ eN.injective ?_)
    · rw [eM.apply_symm_apply]
      exact ((cechTermEquiv_smul f U M s r (eM.symm x)).trans
        (congrArg _ (eM.apply_symm_apply x))).symm
    · rw [eN.apply_symm_apply]
      exact ((cechTermEquiv_smul f' _ _ s r (eN.symm y)).trans
        (congrArg _ (eN.apply_symm_apply y))).symm
    · rw [eN.apply_symm_apply]
      exact (cechTermEquiv_pullback g M U f f' H.w s (eM.symm x)).trans
        (congrArg _ (eM.apply_symm_apply x))
  rw [ConcreteCategory.isIso_iff_bijective]
  refine (ModuleCat.isBaseChangeMap_tmul φ.hom _).bijective_of_comp hu _ fun x ↦ ?_
  have e := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom).homEquiv_unit _ _
    (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom).homEquiv _ _).symm β)
  rw [Equiv.apply_symm_apply] at e
  exact (congr($(e).hom x)).symm

end AlgebraicGeometry.Scheme.Modules
