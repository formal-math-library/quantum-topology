import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Mathlib.AlgebraicGeometry.Properties

/-!
# Global generators of line bundles

A global section generating a module near every point trivialises it; a section of a line bundle
generates near a point as soon as a pullback of it generates near a point over it; a generator
coming from a trivialisation stays non-zero after pullback.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_forall_isGenerator`.
* `AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isGenerator_of_pullbackSection`.
* `AlgebraicGeometry.Scheme.Modules.pullbackSection_inv_one_ne_zero`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A module with a global section generating near every point is trivial. -/
theorem nonempty_iso_unit_of_forall_isGenerator {L : X.Modules} (s : Γ(L, ⊤))
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U), IsGenerator L (L.res (le_top (a := U)) s)) :
    Nonempty (L ≅ SheafOfModules.unit X.ringCatSheaf) :=
  have hs : IsGenerator L s := isGenerator_of_locally fun x ↦
    let ⟨U, hU, hgen⟩ := h x
    ⟨U, hU, hgen⟩
  ⟨hs.exists_iso_unit.choose⟩

/-- A section of a line bundle whose pullback generates near a point generates near the image of
that point. -/
theorem IsInvertible.exists_isGenerator_of_pullbackSection {L : Y.Modules} (hL : L.IsInvertible)
    (g : X ⟶ Y) (s : Γ(L, ⊤)) {x : X} {W : X.Opens} (hx : x ∈ W)
    (hW : IsGenerator ((Modules.pullback g).obj L)
      (pullbackSectionHom g L (le_top : W ≤ g ⁻¹ᵁ ⊤) s)) :
    ∃ (U : Y.Opens) (_ : g x ∈ U), IsGenerator L (L.res (le_top (a := U)) s) := by
  obtain ⟨V, hV, e, he⟩ := hL.exists_isGenerator (g x)
  obtain ⟨a, ha⟩ := (he V le_rfl).2 (L.res le_top s)
  simp only [res_self] at ha
  let W' := W ⊓ g ⁻¹ᵁ V
  let t := pullbackSectionHom g L (le_top : W' ≤ g ⁻¹ᵁ ⊤) s
  let c : Γ(X, W') := g.appLE V W' inf_le_right a
  have ht : t = c • pullbackSectionHom g L (inf_le_right : W' ≤ g ⁻¹ᵁ V) e := by
    rw [← pullbackSection_smul, ha, pullbackSection_res]
  have hgen : IsGenerator ((Modules.pullback g).obj L) t := by
    have := hW.res (inf_le_left : W' ≤ W)
    rwa [res_pullbackSection] at this
  obtain ⟨d, hd⟩ := (hgen W' le_rfl).2 (pullbackSectionHom g L (inf_le_right : W' ≤ g ⁻¹ᵁ V) e)
  simp only [res_self] at hd
  have hcd : c * d = 1 := (hgen W' le_rfl).1 (by
    simp only [res_self, mul_smul, hd, one_smul]
    exact ht.symm)
  have hga : g x ∈ Y.basicOpen a := by
    have : x ∈ X.basicOpen c := by
      rw [Scheme.basicOpen_of_isUnit _ (IsUnit.of_mul_eq_one d hcd)]
      exact ⟨hx, hV⟩
    rw [Scheme.basicOpen_appLE] at this
    exact this.2
  refine ⟨Y.basicOpen a, hga, fun U hU ↦ ?_⟩
  have hu : IsUnit (Y.presheaf.map (homOfLE (hU.trans (Y.basicOpen_le a))).op a) := by
    have h := (RingedSpace.isUnit_res_basicOpen Y.toRingedSpace a).map
      (Y.presheaf.map (homOfLE hU).op).hom
    exact (congrArg IsUnit (ConcreteCategory.congr_hom
      (Y.presheaf.map_comp (homOfLE (Y.basicOpen_le a)).op (homOfLE hU).op) a)).mpr h
  have h1 : L.res hU (L.res (le_top (a := Y.basicOpen a)) s) =
      Y.presheaf.map (homOfLE (hU.trans (Y.basicOpen_le a))).op a •
        L.res (hU.trans (Y.basicOpen_le a)) e := by
    rw [← res_smul, ha, res_res, res_res]
  simp only [h1, smul_smul]
  exact (he U _).comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu)

/-- The generator given by a trivialisation stays non-zero under pullback. -/
theorem pullbackSection_inv_one_ne_zero [Nonempty X] (g : X ⟶ Y) {L : Y.Modules}
    (θ : L ≅ SheafOfModules.unit Y.ringCatSheaf) :
    pullbackSectionHom g L (le_top : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤) (θ.inv.app ⊤ (1 : Γ(Y, ⊤))) ≠ 0 := by
  intro h0
  have h1 := congrArg (((pullback g).map θ.hom ≫ (pullbackUnitIso g).hom).app ⊤) h0
  rw [map_zero] at h1
  change (pullbackUnitIso g).hom.app ⊤ (((pullback g).map θ.hom).app ⊤ _) = 0 at h1
  rw [pullbackSection_naturality] at h1
  have hθ : θ.hom.app ⊤ (θ.inv.app ⊤ (1 : Γ(Y, ⊤))) = (1 : Γ(Y, ⊤)) :=
    congr(Hom.app $(θ.inv_hom_id) ⊤ (1 : Γ(Y, ⊤)))
  erw [hθ] at h1
  have h2 : (pullbackUnitIso g).hom.app ⊤
      (pullbackSectionHom g (SheafOfModules.unit Y.ringCatSheaf) (le_top : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤)
        (1 : Γ(Y, ⊤))) = (1 : Γ(X, ⊤)) := by
    refine (ConcreteCategory.congr_hom ((pullbackUnitIso g).hom.mapPresheaf.naturality
      (homOfLE (le_top : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤)).op) _).trans ?_
    refine (congrArg (X.presheaf.map _) ?_).trans (map_one (X.presheaf.map _).hom)
    exact (congr(Hom.app $((Adjunction.homEquiv_unit _ _ _ _).symm.trans
      (homEquiv_pullbackUnitIso g)) ⊤ (1 : Γ(Y, ⊤)))).trans (map_one (g.app ⊤).hom)
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  exact one_ne_zero (α := Γ(X, ⊤)) (h2.symm.trans h1)

end AlgebraicGeometry.Scheme.Modules
