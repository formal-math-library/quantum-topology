import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.CocycleLaw
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointAction

/-!
# The unit law of an equivariant sheaf, at points

An isomorphism `σ^* E ≅ pr₂^* E` on `G × X` is the identity at the unit of `G` if and only if the
unit acts trivially on the sections of `E` over stable affine opens that cover `X`.

## Main results

* `ComplementaryLemmas.iso_unit_iff`: the unit law of `ComplementaryLemmas.SheafEquivariance` at points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {E : X.Modules} {σ π : Y ⟶ X}

theorem injective_congrHom_app {f g : Y ⟶ X} (h : f = g) (U : Y.Opens) :
    Function.Injective ((congrHom E h).app U) := by
  subst h
  exact Function.injective_id

theorem injective_idHom_app (U : X.Opens) : Function.Injective ((idHom E).app U) := by
  have : IsIso ((idHom E).app U) := inferInstanceAs (IsIso (((pullbackId X).hom.app E).app U))
  exact (ConcreteCategory.bijective_of_isIso _).1

variable {e : X ⟶ Y} (φ : (pullback σ).obj E ≅ (pullback π).obj E) (h : e ≫ σ = e ≫ π)
  (he : e ≫ π = 𝟙 X)

theorem pullbackHomComp_eq_sectionAction {V : X.Opens} {W : Y.Opens} (hσ : W ≤ σ ⁻¹ᵁ V)
    (hW : V ≤ e ⁻¹ᵁ W) (hV : V ≤ (e ≫ σ) ⁻¹ᵁ V) (m : Γ(E, V)) :
    (idHom E).app V ((congrHom E he).app V
      ((pullbackHomComp e φ.hom).app V (pullbackSectionHom (e ≫ σ) E hV m))) =
        sectionAction φ.hom he hσ hW m := by
  rw [pullbackHomComp_pullbackSection e φ.hom he hW hσ hV m, sectionAction_apply,
    valueAtSection_apply]

theorem congrHom_pullbackSection_eq {V : X.Opens} (hV : V ≤ (e ≫ σ) ⁻¹ᵁ V) (m : Γ(E, V)) :
    (idHom E).app V ((congrHom E he).app V
      ((congrHom E h).app V (pullbackSectionHom (e ≫ σ) E hV m))) = m := by
  have hV' : V ≤ (e ≫ π) ⁻¹ᵁ V := by
    rw [he]
    exact le_rfl
  rw [congrHom_pullbackSection E h hV hV', congrHom_pullbackSection E he hV' le_rfl,
    idHom_pullbackSection E le_rfl, res_self]

theorem pullbackIsoComp_eq_iff :
    pullbackIsoComp e φ = (pullbackCongr h).app E ↔ pullbackHomComp e φ.hom = congrHom E h := by
  rw [Iso.ext_iff, pullbackIsoComp_hom, pullbackCongr_app_hom]

variable {φ h}

/-- If an isomorphism between two inverse images is the identity along a common section, the section
acts trivially. -/
theorem sectionAction_eq_id (hφ : pullbackIsoComp e φ = (pullbackCongr h).app E) {V : X.Opens}
    {W : Y.Opens} (hσ : W ≤ σ ⁻¹ᵁ V) (hW : V ≤ e ⁻¹ᵁ W) :
    sectionAction φ.hom he hσ hW = AddMonoidHom.id _ := by
  have hV : V ≤ (e ≫ σ) ⁻¹ᵁ V := by
    rw [h, he]
    exact le_rfl
  refine AddMonoidHom.ext fun m => ?_
  rw [← pullbackHomComp_eq_sectionAction φ he hσ hW hV, (pullbackIsoComp_eq_iff φ h).1 hφ,
    congrHom_pullbackSection_eq h he hV, AddMonoidHom.id_apply]

/-- An isomorphism between two inverse images is the identity along a common section if the section
acts trivially on the sections over affine opens that cover the scheme. -/
theorem pullbackIsoComp_eq_pullbackCongr [E.IsQuasicoherent] {κ : Type u} {V : κ → X.Opens}
    (hV : ∀ k, IsAffineOpen (V k)) (hcov : ∀ x, ∃ k, x ∈ V k)
    (H : ∀ k, ∃ (W : Y.Opens) (hσ : W ≤ σ ⁻¹ᵁ V k) (hW : V k ≤ e ⁻¹ᵁ W),
      sectionAction φ.hom he hσ hW = AddMonoidHom.id _) :
    pullbackIsoComp e φ = (pullbackCongr h).app E := by
  have hO (k) : V k = (e ≫ σ) ⁻¹ᵁ V k := by
    rw [h, he]
    rfl
  refine (pullbackIsoComp_eq_iff φ h).2
    (QuasicoherentCharts.pullback_hom_ext (e ≫ σ) hV hcov hO fun k m => ?_)
  obtain ⟨W, hσ, hW, H⟩ := H k
  refine injective_congrHom_app he _ (injective_idHom_app _ ?_)
  rw [pullbackHomComp_eq_sectionAction φ he hσ hW, congrHom_pullbackSection_eq h he, H,
    AddMonoidHom.id_apply]

end AlgebraicGeometry.Scheme.Modules

namespace ComplementaryLemmas

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G]

variable (G X) in
theorem pointSection_one_left :
    (pointSection X (1 : 𝟙_ (Over S) ⟶ G)).left = ((λ_ X).inv ≫ η[G] ▷ X).left :=
  congrArg Over.Hom.left pointSection_one

variable (G X) in
theorem unitSection_snd_left : ((λ_ X).inv ≫ η[G] ▷ X).left ≫ (snd G X).left = 𝟙 X.left := by
  rw [← pointSection_one_left]
  exact pointSection_left_snd X 1

variable (G) in
theorem le_preimage_unitSection (U : X.left.Opens) :
    U ≤ ((λ_ X).inv ≫ η[G] ▷ X).left ⁻¹ᵁ ((snd G X).left ⁻¹ᵁ U) := by
  rw [← pointSection_one_left]
  exact le_preimage_pointSection 1 U

variable [ModObj G X] {E : X.left.Modules}

theorem sectionAction_unitSection
    (ψ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ⟶ (pullback (snd G X).left).obj E)
    {U : X.left.Opens} (hU : IsStableOpen G X U) :
    sectionAction ψ (unitSection_snd_left G X) hU.ge (le_preimage_unitSection G U) =
      actionAtPoint ψ hU 1 :=
  sectionAction_congr ψ (pointSection_one_left G X).symm _ _ _ _ _

/-- By the unit law the unit of the group acts trivially on sections. -/
theorem actionAtPoint_one_eq_id
    {φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ≅ (pullback (snd G X).left).obj E}
    (hφ : pullbackIsoComp ((λ_ X).inv ≫ η[G] ▷ X).left φ =
      (pullbackCongr (unitSection_smul_left G X)).app E)
    {U : X.left.Opens} (hU : IsStableOpen G X U) :
    actionAtPoint φ.hom hU 1 = AddMonoidHom.id _ :=
  (sectionAction_unitSection φ.hom hU).symm.trans
    (sectionAction_eq_id (unitSection_snd_left G X) hφ hU.ge (le_preimage_unitSection G U))

/-- **The unit law at points**: an isomorphism is the identity at the unit of the group if and only
if the unit acts trivially on the sections over stable affine opens that cover the scheme. -/
theorem iso_unit_iff [E.IsQuasicoherent] {κ : Type u} {U : κ → X.left.Opens}
    (hU : ∀ k, IsStableOpen G X (U k)) (hUa : ∀ k, IsAffineOpen (U k)) (hcov : ∀ x, ∃ k, x ∈ U k)
    (φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ≅ (pullback (snd G X).left).obj E) :
    pullbackIsoComp ((λ_ X).inv ≫ η[G] ▷ X).left φ =
        (pullbackCongr (unitSection_smul_left G X)).app E ↔
      ∀ k m, actionAtPoint φ.hom (hU k) 1 m = m := by
  refine ⟨fun hφ k => DFunLike.congr_fun (actionAtPoint_one_eq_id hφ (hU k)), fun H => ?_⟩
  have h (k) : actionAtPoint φ.hom (hU k) 1 = AddMonoidHom.id _ := AddMonoidHom.ext (H k)
  exact pullbackIsoComp_eq_pullbackCongr (unitSection_snd_left G X) hUa hcov fun k =>
    ⟨(snd G X).left ⁻¹ᵁ U k, (hU k).ge, le_preimage_unitSection G (U k),
      (sectionAction_unitSection φ.hom (hU k)).trans (h k)⟩

end ComplementaryLemmas
