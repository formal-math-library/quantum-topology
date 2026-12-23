import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationSections
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Coordinates of an affine space over a scheme

A scheme isomorphic over `S` to an affine space, through functions `δ i`, has over every affine
open of `S` the polynomial ring in the `δ i` as functions.

## Main results

* `Scheme.Modules.isCoordinates_of_isIso_homOfVector`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S P : Scheme.{u}} (q : P ⟶ S) {n : ℕ} (δ : Fin n → Γ(P, ⊤))

/-- Functions identifying a scheme with an affine space are coordinates. -/
theorem isCoordinates_of_isIso_homOfVector
    [IsIso (AffineSpace.homOfVector q fun i : ULift.{u} (Fin n) => δ i.down)] :
    IsCoordinates q δ := by
  intro W hW
  have : IsAffine W.toScheme := hW
  let v : ULift.{u} (Fin n) → Γ((q ⁻¹ᵁ W).toScheme, ⊤) :=
    fun i => (q ⁻¹ᵁ W).ι.appTop (δ i.down)
  let e := AffineSpace.homOfVector q fun i : ULift.{u} (Fin n) => δ i.down
  let u := AffineSpace.homOfVector (q ∣_ W) v
  have hu : u ≫ AffineSpace.map _ W.ι = (q ⁻¹ᵁ W).ι ≫ e := by
    refine AffineSpace.hom_ext ?_ fun i => ?_
    · simp [u, e]
    · simp [u, e, v]
  have hH : IsPullback ((q ⁻¹ᵁ W).ι ≫ e) (q ∣_ W) (𝔸(ULift.{u} (Fin n); S) ↘ S) W.ι := by
    refine (isPullback_morphismRestrict q W).flip.of_iso (Iso.refl _) (asIso e) (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp [e]
  have hu' : u = (hH.isoIsPullback _ _ (AffineSpace.isPullback_map W.ι)).hom := by
    refine (AffineSpace.isPullback_map W.ι).hom_ext ?_ ?_
    · simp [hu]
    · simp [u]
  have : IsIso u := hu' ▸ inferInstance
  let T := AffineSpace.isoOfIsAffine (ULift.{u} (Fin n)) W.toScheme
  let ψ : CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) Γ(W.toScheme, ⊤)) ⟶
      Γ((q ⁻¹ᵁ W).toScheme, ⊤) := (Scheme.ΓSpecIso _).inv ≫ (u ≫ T.hom).appTop
  have hψ : ψ.hom = MvPolynomial.eval₂Hom (q ∣_ W).appTop.hom v := by
    refine MvPolynomial.ringHom_ext' ?_ fun i => ?_
    · change (CommRingCat.ofHom MvPolynomial.C ≫ ψ).hom = _
      rw [MvPolynomial.eval₂Hom_comp_C]
      have h : CommRingCat.ofHom MvPolynomial.C ≫ ψ =
          (u ≫ 𝔸(ULift.{u} (Fin n); W.toScheme) ↘ W.toScheme).appTop := by
        simp [ψ, T]
        rw [← Category.assoc, ← CommRingCat.ofHom_comp, MvPolynomial.eval₂Hom_comp_C]
        rfl
      rw [h, AffineSpace.homOfVector_over]
    · simp [ψ, T, u]
  have hbij : Function.Bijective ψ := ConcreteCategory.bijective_of_isIso ψ
  let a : MvPolynomial (Fin n) Γ(S, W) ≃+*
      MvPolynomial (ULift.{u} (Fin n)) Γ(W.toScheme, ⊤) :=
    (MvPolynomial.renameEquiv _ Equiv.ulift.symm).toRingEquiv.trans
      (MvPolynomial.mapEquiv _ W.topIso.symm.commRingCatIsoToRingEquiv)
  have haC : ∀ r, a (MvPolynomial.C r) = MvPolynomial.C (W.topIso.inv r) := fun r => by
    simp [a]
  have haX : ∀ i, a (MvPolynomial.X i) = MvPolynomial.X (ULift.up i) := fun i => by
    simp [a]
  have key : (MvPolynomial.eval₂Hom (q.app W).hom
      fun i => (P.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ W ≤ ⊤)).op).hom (δ i)) =
      ((q ⁻¹ᵁ W).topIso.hom.hom.comp ψ.hom).comp a.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · have hr : W.topIso.inv ≫ (q ∣_ W).appTop ≫ (q ⁻¹ᵁ W).topIso.hom = q.app W := by
        rw [morphismRestrict_appTop]
        simp [Scheme.Opens.topIso, Scheme.Hom.app_eq_appLE,
          Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
      simp only [hψ, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, haC, MvPolynomial.eval₂Hom_C]
      exact (ConcreteCategory.congr_hom hr r).symm
    · rw [hψ, MvPolynomial.eval₂Hom_X']
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, haX, MvPolynomial.eval₂Hom_X', v]
      rw [← CommRingCat.comp_apply]
      congr 1
      simp [Scheme.Opens.topIso, ← Functor.map_comp]
  rw [key]
  exact ((ConcreteCategory.bijective_of_isIso (q ⁻¹ᵁ W).topIso.hom).comp hbij).comp a.bijective

end AlgebraicGeometry.Scheme.Modules
