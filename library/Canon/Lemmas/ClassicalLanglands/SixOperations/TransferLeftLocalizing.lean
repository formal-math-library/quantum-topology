/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageImmersion
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormValue
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferPowerLocalizing
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf

/-!
# `D_{X←Z}` is localizing for the left action of functions

Let `U` be an affine open of `X` with coordinates whose preimage is affine with coordinates.
Over the preimage of a basic open `D(g)` of `U` a section of `D_{X←Z}` times a power of `g`
extends, and a section vanishing there is killed by a power of `g`.

## Main results

* `ClassicalLanglands.isLeftLocalizingOn_transferBimoduleLeft`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (f : Z ⟶ X) {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hn : U ≤ dimensionLocus X n)
  (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) {m : ℕ}
  (cV : CoordinateSystem k Γ(Z.left, f.left ⁻¹ᵁ U) (Fin m))
  (hm : f.left ⁻¹ᵁ U ≤ dimensionLocus Z m)

include hU c hn hV cV hm in
/-- **The transfer bimodule is localizing for the left action of functions.** -/
theorem isLeftLocalizingOn_transferBimoduleLeft :
    (transferBimoduleLeft f).IsLeftLocalizingOn f.left (immersionScalars f) U := by
  classical
  let V := f.left ⁻¹ᵁ U
  have hscal : ∀ (b : Γ(X.left, U)) (W : Z.left.Opens) (hW : W ≤ V),
      ((inverseImageRing f.left.base (differentialOperatorSheaf X).obj).obj.map
        (homOfLE hW).op).hom (RelativeBimodule.leftScalar f.left (immersionScalars f) b) =
          toGerms hW (mulOn X U b) := fun b W hW => rfl
  refine ⟨fun g t => ?_, fun g t ht => ?_⟩
  all_goals
    let W := f.left ⁻¹ᵁ X.left.basicOpen g
    have hWV : W ≤ V := f.left.preimage_mono (X.left.basicOpen_le g)
    let := pullAlgebra f (le_refl V)
    let := pullAlgebra f hWV
    let := restrictionAlgebra Z hWV
    have := pullAlgebra_isScalarTower f (le_refl V)
    have := pullAlgebra_isScalarTower f hWV
    have : IsScalarTower Γ(X.left, U) Γ(Z.left, V) Γ(Z.left, W) :=
      .of_algebraMap_eq fun a => (restrict_pullbackSections f (le_refl V) hWV a).symm
    have hWaff : IsAffineOpen W := by
      show IsAffineOpen (f.left ⁻¹ᵁ X.left.basicOpen g)
      rw [Scheme.preimage_basicOpen]
      exact hV.basicOpen _
    have : IsLocalization.Away (algebraMap Γ(X.left, U) Γ(Z.left, V) g) Γ(Z.left, W) := by
      have e : W = Z.left.basicOpen (pullbackSections f (le_refl V) g) := by
        show f.left ⁻¹ᵁ X.left.basicOpen g = _
        rw [Scheme.preimage_basicOpen, Scheme.Hom.app_eq_appLE]
        rfl
      exact IsAffineOpen.isLocalization_of_eq_basicOpen hV _ (homOfLE hWV) e
    have hinjV := transferFormValue_injective f hU c hn hV cV hm le_rfl (le_refl V)
    have hinjW := transferFormValue_injective f hU c hn hV cV hm le_rfl hWV
  · obtain ⟨N, hN⟩ := exists_isDifferentialOperatorLE_transferFormValue f hU c hn hV cV hm
      le_rfl hWV hWaff.isCompact t
    obtain ⟨e, q, hq⟩ := c.exists_comp_pow_eq_comp (B := Γ(Z.left, V)) g hN
    obtain ⟨φ, hφ⟩ := exists_transferFormValue_eq f hU c hn hV cV hm le_rfl (le_refl V)
      (c.isDifferentialOperatorLE_transferOperator Γ(Z.left, V) le_rfl : IsDifferentialOperatorLE
        Γ(X.left, U) q.totalDegree (c.transferOperator Γ(Z.left, V) q))
    refine ⟨e, φ, hinjW (LinearMap.ext fun a => ?_)⟩
    refine (transferFormValue_restrict f hU c hn hV cV hm le_rfl le_rfl hWV φ a).trans ?_
    refine Eq.trans (congrArg (restrictSections Z hWV) (LinearMap.congr_fun hφ a)) ?_
    refine (hq a).trans ?_
    refine (transferFormValue_smul f hU c hn hV cV hm le_rfl hWV (g ^ e) t a).symm.trans ?_
    refine congrArg (fun s => transferFormValue f hU c hn hV cV hm le_rfl hWV s a) ?_
    refine congrArg (fun s => (formRelativeAction f).smul s t) ?_
    refine ((hscal (g ^ e) W hWV).symm.trans ?_)
    rw [map_pow, map_pow, RelativeBimodule.map_leftScalar]
  · obtain ⟨N, hN⟩ := exists_isDifferentialOperatorLE_transferFormValue f hU c hn hV cV hm
      le_rfl (le_refl V) hV.isCompact t
    obtain ⟨e, he⟩ := c.exists_comp_pow_eq_zero (B' := Γ(Z.left, W)) g hN fun a =>
      (transferFormValue_restrict f hU c hn hV cV hm le_rfl le_rfl hWV t a).symm.trans
        ((LinearMap.congr_fun
          (congrArg (transferFormValue f hU c hn hV cV hm le_rfl hWV) ht) a).trans
          (LinearMap.congr_fun (map_zero (transferFormValue f hU c hn hV cV hm le_rfl hWV)) a))
    refine ⟨e, hinjV (LinearMap.ext fun a => ?_)⟩
    rw [← map_pow]
    refine (transferFormValue_smul f hU c hn hV cV hm le_rfl le_rfl (g ^ e) t a).trans ?_
    exact (he a).trans
      (LinearMap.congr_fun (map_zero (transferFormValue f hU c hn hV cV hm le_rfl le_rfl)) a).symm

end ClassicalLanglands
