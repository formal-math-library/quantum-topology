/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.OperatorSettings
import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Charts adapted to a smooth locally closed subscheme

Let `f : Z → X` be an immersion of smooth schemes over a field of characteristic zero. Each point
off the boundary of `Z` has an affine open neighbourhood that either misses `Z` or has coordinates
the last of which generate the functions vanishing on `Z`.

## Main results

* `ClassicalLanglands.preimageSections`
* `ClassicalLanglands.surjective_preimageSections`
* `ClassicalLanglands.ker_preimageSections_basicOpen`
* `ClassicalLanglands.exists_adapted_affineOpen`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)

/-- The functions on an open pulled back to its preimage, as a map of `k`-algebras. -/
abbrev preimageSections (U : X.left.Opens) : Γ(X.left, U) →ₐ[k] Γ(Z.left, f.left ⁻¹ᵁ U) :=
  pullbackSections f le_rfl

theorem preimageSections_apply (U : X.left.Opens) (a : Γ(X.left, U)) :
    preimageSections f U a = f.left.app U a := by
  rw [Scheme.Hom.app_eq_appLE]
  rfl

theorem preimageSections_restrict {U U' : X.left.Opens} (h : U' ≤ U) (a : Γ(X.left, U)) :
    preimageSections f U' (restrictSections X h a) =
      restrictSections Z (f.left.preimage_mono h) (preimageSections f U a) := by
  rw [restrict_pullbackSections, ← pullbackSections_restrict f le_rfl h]

variable [IsImmersion f.left] {U : X.left.Opens} (hU : IsAffineOpen U)
  (hb : U ≤ f.left.coborderRange)

include hU hb in
/-- An affine open off the boundary has affine preimage. -/
theorem isAffineOpen_preimage_of_le_coborderRange : IsAffineOpen (f.left ⁻¹ᵁ U) := by
  have hU' := hU.preimage_of_isOpenImmersion f.left.coborderRange.ι
    (by simpa using hb)
  have := hU'.preimage f.left.liftCoborder
  rwa [← Scheme.Hom.comp_preimage, Scheme.Hom.liftCoborder_ι] at this

include hU hb in
/-- The functions on an affine open off the boundary surject onto those of its preimage. -/
theorem surjective_preimageSections : Function.Surjective (preimageSections f U) := by
  have himage : f.left.coborderRange.ι ''ᵁ (f.left.coborderRange.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 hb]
  have h := f.left.liftCoborder.app_surjective _ (hU.preimage_of_isOpenImmersion
    f.left.coborderRange.ι (by simpa using hb))
  have key : ∀ V : X.left.Opens, f.left.coborderRange.ι ''ᵁ (f.left.coborderRange.ι ⁻¹ᵁ U) = V →
      Function.Surjective (f.left.app V) := by
    rintro V rfl
    rw [liftCoborder_app] at h
    intro z
    obtain ⟨a, ha⟩ := h (Z.left.presheaf.map (eqToHom (by rw [Scheme.Hom.liftCoborder_preimage])).op z)
    exact ⟨a, (ConcreteCategory.bijective_of_isIso _).1 ha⟩
  exact fun z => (key U himage z).imp fun a ha => (preimageSections_apply f U a).trans ha

include hU hb in
/-- The functions vanishing on `Z` localise. -/
theorem ker_preimageSections_basicOpen (g : Γ(X.left, U)) :
    RingHom.ker (preimageSections f (X.left.basicOpen g)) =
      (RingHom.ker (preimageSections f U)).map
        (restrictSections X (X.left.basicOpen_le g)) := by
  refine le_antisymm (fun b hb' => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
  · let := restrictionAlgebra X (X.left.basicOpen_le g)
    have : IsLocalization.Away g Γ(X.left, X.left.basicOpen g) := hU.isLocalization_basicOpen g
    obtain ⟨⟨a, s, hs⟩, hab⟩ := IsLocalization.surj (Submonoid.powers g) b
    have h0 : restrictSections Z (f.left.preimage_mono (X.left.basicOpen_le g))
        (preimageSections f U a) = 0 := by
      rw [← preimageSections_restrict f (X.left.basicOpen_le g),
        show restrictSections X (X.left.basicOpen_le g) a = b * _ from hab.symm,
        map_mul, RingHom.mem_ker.1 hb', zero_mul]
    have h0' : restrictSections Z (Z.left.basicOpen_le (f.left.app U g))
        (preimageSections f U a) = 0 := by
      have hle : Z.left.basicOpen (f.left.app U g) ≤ f.left ⁻¹ᵁ X.left.basicOpen g :=
        (Scheme.preimage_basicOpen f.left g).ge
      rw [← restrictSections_restrictSections Z (f.left.preimage_mono (X.left.basicOpen_le g)) hle,
        h0, map_zero]
    let := restrictionAlgebra Z (Z.left.basicOpen_le (f.left.app U g))
    have : IsLocalization.Away (f.left.app U g)
        Γ(Z.left, Z.left.basicOpen (f.left.app U g)) :=
      (isAffineOpen_preimage_of_le_coborderRange f hU hb).isLocalization_basicOpen _
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (f.left.app U g)) Γ(Z.left, Z.left.basicOpen (f.left.app U g)) _).1 h0'
    have hga : g ^ m * a ∈ RingHom.ker (preimageSections f U) := by
      rw [RingHom.mem_ker, map_mul, map_pow, preimageSections_apply]
      exact hm
    have hu : IsUnit (restrictSections X (X.left.basicOpen_le g) (g ^ m * s)) :=
      IsLocalization.map_units Γ(X.left, X.left.basicOpen g)
        (⟨g ^ m * s, mul_mem ⟨m, rfl⟩ hs⟩ : Submonoid.powers g)
    refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
    rw [map_mul, mul_assoc, mul_comm (restrictSections X _ s),
      show b * restrictSections X _ s = restrictSections X _ a from hab, ← map_mul]
    exact Ideal.mem_map_of_mem _ hga
  · rw [Ideal.mem_comap, RingHom.mem_ker, preimageSections_restrict, RingHom.mem_ker.1 ha,
      map_zero]

end

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)
  [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom]

omit [CharZero k] in
/-- **Charts off the boundary.** An affine open neighbourhood within a given open either misses
`Z` or has coordinates adapted to it. -/
theorem exists_adapted_affineOpen {W : X.left.Opens} (hW : W ≤ f.left.coborderRange) {x : X.left}
    (hx : x ∈ W) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
      (f.left ⁻¹ᵁ U = ⊥ ∨ IsAffineOpen (f.left ⁻¹ᵁ U) ∧
        Function.Surjective (preimageSections f U) ∧
        ∃ (r d : ℕ) (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)),
          RingHom.ker (preimageSections f U) = c.subspaceIdeal) := by
  by_cases hxZ : x ∈ Set.range f.left
  swap
  · have hopen : x ∈ (W : Set X.left) ∩ (closure (Set.range f.left))ᶜ :=
      ⟨hx, fun h => hxZ (closure_inter_coborder.le ⟨h, hW hx⟩)⟩
    obtain ⟨U, hU, hxU, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := W ⊓ ⟨(closure (Set.range f.left))ᶜ, isClosed_closure.isOpen_compl⟩) (x := x) hopen
    exact ⟨U, hU, hxU, hle.trans inf_le_left, Or.inl <| eq_bot_iff.2 fun z hz =>
      ((hle hz).2 (subset_closure ⟨z, rfl⟩)).elim⟩
  obtain ⟨U₀, hxU₀, hU₀, n, ⟨c₀⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  obtain ⟨g₀, hg₀, hxg₀⟩ := hU₀.exists_basicOpen_le (⟨x, hx⟩ : W) hxU₀
  let U₁ := X.left.basicOpen g₀
  have hU₁ : IsAffineOpen U₁ := hU₀.basicOpen g₀
  let c₁ := basicOpenCoordinates X hU₀ g₀ c₀
  have hb : U₁ ≤ f.left.coborderRange := hg₀.trans hW
  have hV := isAffineOpen_preimage_of_le_coborderRange f hU₁ hb
  let π := preimageSections f U₁
  have hπ : Function.Surjective π := surjective_preimageSections f hU₁ hb
  have := smooth_sections (X := X) hU₁
  have := smooth_sections (X := Z) hV
  have : Algebra.Smooth k (Γ(X.left, U₁) ⧸ RingHom.ker π) :=
    Algebra.Smooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective hπ).symm
  let q := (hU₁.primeIdealOf ⟨x, hxg₀⟩).asIdeal
  have hq : RingHom.ker π ≤ q := fun a ha => by
    by_contra hna
    obtain ⟨z, rfl⟩ := hxZ
    have hpre : hU₁.primeIdealOf ⟨f.left z, hxg₀⟩ ∈ hU₁.fromSpec ⁻¹ᵁ X.left.basicOpen a := by
      rw [hU₁.fromSpec_preimage_basicOpen a]
      exact hna
    have hmem : hU₁.fromSpec (hU₁.primeIdealOf ⟨f.left z, hxg₀⟩) ∈ X.left.basicOpen a := hpre
    rw [hU₁.fromSpec_primeIdealOf] at hmem
    have hz : z ∈ f.left ⁻¹ᵁ X.left.basicOpen a := hmem
    rw [Scheme.preimage_basicOpen, show f.left.app U₁ a = 0 from
      (preimageSections_apply f U₁ a).symm.trans (RingHom.mem_ker.1 ha),
      Scheme.basicOpen_zero] at hz
    exact hz
  obtain ⟨g, r, d, h, hg, -, -, H⟩ := c₁.exists_adapted_of_smooth q hq
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization.Away g Γ(X.left, X.left.basicOpen g) := hU₁.isLocalization_basicOpen g
  obtain ⟨c, -, hc⟩ := H Γ(X.left, X.left.basicOpen g)
  have hxg : x ∈ X.left.basicOpen g := by
    have hpre : hU₁.primeIdealOf ⟨x, hxg₀⟩ ∈ hU₁.fromSpec ⁻¹ᵁ X.left.basicOpen g := by
      rw [hU₁.fromSpec_preimage_basicOpen g]
      exact hg
    have hmem : hU₁.fromSpec (hU₁.primeIdealOf ⟨x, hxg₀⟩) ∈ X.left.basicOpen g := hpre
    rwa [hU₁.fromSpec_primeIdealOf] at hmem
  have hle : X.left.basicOpen g ≤ f.left.coborderRange := (X.left.basicOpen_le g).trans hb
  exact ⟨X.left.basicOpen g, hU₁.basicOpen g, hxg, (X.left.basicOpen_le g).trans hg₀, Or.inr
    ⟨isAffineOpen_preimage_of_le_coborderRange f (hU₁.basicOpen g) hle,
      surjective_preimageSections f (hU₁.basicOpen g) hle, r, d, c,
      (ker_preimageSections_basicOpen f hU₁ hb g).trans hc.symm⟩⟩

end ClassicalLanglands
