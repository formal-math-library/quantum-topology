import Canon.ClassicalLanglands.DModule.Dimension
import Canon.DerivedGeometry.CoordinateSystem
import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Coordinates on the part of dimension `n`

On a scheme over a ring every point at which it is smooth of relative dimension `n` has arbitrarily
small affine neighbourhoods with `n` coordinates.

## Main results

* `ClassicalLanglands.exists_coordinateSystem_of_mem_dimensionLocus`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite RingHom TopologicalSpace

namespace ClassicalLanglands

/-- A standard smooth algebra of relative dimension `n` has `n` coordinates. -/
theorem nonempty_coordinateSystem_of_isStandardSmooth (k A : Type*) [CommRing k] [CommRing A]
    [Algebra k A] (n : ℕ) [h : Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    Nonempty (CoordinateSystem k A (Fin n)) := by
  obtain ⟨ι, σ, _, _, P, hP⟩ := h
  have hc : Nat.card ((Set.range P.map)ᶜ : Set ι) = n := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_range_of_injective P.map_inj, ← hP]
    rfl
  let e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin n := Finite.equivFinOfCardEq hc
  exact ⟨⟨fun i => P.val (e.symm i), P.basisKaehler.reindex e, fun i => by
    rw [Module.Basis.reindex_apply, Algebra.SubmersivePresentation.basisKaehler_apply]⟩⟩

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- **Near a point of the part of dimension `n` there are `n` coordinates.** -/
theorem exists_coordinateSystem_of_mem_dimensionLocus {n : ℕ} {U : X.left.Opens} {x : X.left}
    (hx : x ∈ U) (hn : x ∈ dimensionLocus X n) : ∃ W : X.left.Opens, W ≤ U ∧ x ∈ W ∧
      IsAffineOpen W ∧ Nonempty (CoordinateSystem k Γ(X.left, W) (Fin n)) := by
  obtain ⟨Y, hY, hxY⟩ := Opens.mem_sSup.1 hn
  change X.left.Opens at Y
  let S := Spec (CommRingCat.of k)
  obtain ⟨U₂, hU₂, V₂, hV₂, hxV₂, e₂, h₂⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (f := Y.ι ≫ X.hom)
      (self := hY) ⟨x, hxY⟩
  obtain ⟨V₁, hV₁, hxV₁, hVU⟩ := Opens.isBasis_iff_nbhd.mp (Y : Scheme).isBasis_affineOpens
    (show (⟨x, hxY⟩ : (Y : Scheme)) ∈ Y.ι ⁻¹ᵁ U from hx)
  obtain ⟨r, s, hxs, e, h⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine (f := Y.ι ≫ X.hom)
    (isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).right
    (isStandardSmoothOfRelativeDimension_localizationPreserves n).away
    ⟨x, hxY⟩ ⟨⊤, isAffineOpen_top S⟩ ⟨U₂, hU₂⟩ ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩ hxV₁ hxV₂ e₂ h₂ trivial
  let T := (Y : Scheme).basicOpen s
  let W : X.left.Opens := Y.ι ''ᵁ T
  have h1 : ((Y.ι ≫ X.hom).appLE ⊤ T le_top).hom.IsStandardSmoothOfRelativeDimension n := by
    have : IsLocalization.Away r Γ(S, S.basicOpen r) :=
      (isAffineOpen_top S).isLocalization_basicOpen r
    have heq : (Y.ι ≫ X.hom).appLE ⊤ T le_top = CommRingCat.ofHom
        (algebraMap Γ(S, ⊤) Γ(S, S.basicOpen r)) ≫ (Y.ι ≫ X.hom).appLE (S.basicOpen r) T e := by
      rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Scheme.Hom.map_appLE]
    rw [heq]
    exact (isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).left
      _ r _ h
  have h2 : (X.hom.appLE ⊤ W le_top).hom.IsStandardSmoothOfRelativeDimension n := by
    rw [← Scheme.Hom.appLE_comp_appLE Y.ι X.hom ⊤ W T le_top (Y.ι.preimage_image_eq _).ge,
      Scheme.Opens.ι_appLE] at h1
    simpa only [show (homOfLE (le_refl W)).op = 𝟙 (op W) from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id, Category.comp_id] using! h1
  have h3 : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, W) :=
    zero_add n ▸ h2.comp (IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv)
  refine ⟨W, ?_, ⟨_, hxs, rfl⟩, (hV₁.basicOpen s).image_of_isOpenImmersion Y.ι,
    nonempty_coordinateSystem_of_isStandardSmooth k Γ(X.left, W) n⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hVU ((Y : Scheme).basicOpen_le s hy)

end ClassicalLanglands
