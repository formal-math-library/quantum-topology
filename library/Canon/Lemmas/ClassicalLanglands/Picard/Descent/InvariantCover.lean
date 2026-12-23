import Canon.Lemmas.ClassicalLanglands.Picard.Descent.InvariantFunctions
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Invariant functions of a proper cover of a smooth variety

Let `π : Z ⟶ J` be proper and dominant, `Z` integral, `J` smooth and integral over an algebraically
closed field of characteristic zero, and let endomorphisms of `Z` over `J` be transitive on the
closed fibres over a non-empty open set. On every affine open of `J` the functions are exactly the
invariant functions on the preimage: this is the input of `invariantSections`.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] {Z : Scheme.{u}}

/-- The value at a point of a function on an open set containing it. -/
theorem evalPoint_topIso_inv {W : Z.Opens} (z : Spec (.of k) ⟶ W.toScheme) (a : Γ(Z, W)) :
    evalPoint z (W.topIso.inv a) = (Scheme.ΓSpecIso (.of k)).hom ((z ≫ W.ι).appLE W ⊤
      (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]) a)
    := by
  have h : (z ≫ W.ι).appLE W ⊤ (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
      Scheme.Hom.preimage_top]) = W.topIso.inv ≫ z.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE (V := ⊤) z W.ι W ⊤ (by rw [Scheme.Opens.ι_preimage_self])
        (by rw [Scheme.Hom.preimage_top])]
    congr 1
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  rw [h]
  rfl

variable [IsAlgClosed k] [CharZero k]

/-- The hypothesis of `invariantSections` for a cover transitive on the general closed fibres. -/
theorem invariantFunctions_of_transitive [IsIntegral Z] {J : Scheme.{u}} [IsIntegral J]
    (f : J ⟶ Spec (.of k)) [Smooth f] (π : Z ⟶ J) [IsProper π] [IsDominant π] {ι : Type*}
    (σ : ι → (Z ⟶ Z)) (hσ : ∀ i, σ i ≫ π = π) (U : J.Opens) (hU : Nonempty U)
    (htrans : ∀ z₁ z₂ : Spec (.of k) ⟶ Z, z₁ ≫ π ≫ f = 𝟙 _ → z₁ ≫ π = z₂ ≫ π →
      (∀ p, π (z₁ p) ∈ U) → ∃ i, z₁ ≫ σ i = z₂)
    {V : J.Opens} (hV : IsAffineOpen V) :
    Function.Injective (π.app V) ∧ ∀ a : Γ(Z, π ⁻¹ᵁ V), (∀ i, (σ i).appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V)
      (by rw [← Scheme.Hom.comp_preimage, hσ]) a = a) → a ∈ Set.range (π.app V) := by
  by_cases hne : Nonempty V
  swap
  · obtain rfl : V = ⊥ := Opens.ext (Set.eq_empty_of_forall_notMem fun x hx ↦ hne ⟨⟨x, hx⟩⟩)
    have : Subsingleton Γ(Z, π ⁻¹ᵁ (⊥ : J.Opens)) := inferInstanceAs (Subsingleton Γ(Z, (⊥ : Z.Opens)))
    exact ⟨fun x y _ ↦ Subsingleton.elim x y, fun a _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  let R := Γ(J, V)
  let c : k →+* R :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom
  let _ : Algebra k R := c.toAlgebra
  have : IsDomain R := inferInstanceAs (IsDomain Γ(J, V))
  have hsm : c.Smooth := by
    refine (RingHom.Smooth.respectsIso).2 _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
      (f.smooth_appLE (isAffineOpen_top _) hV _)
  have : Algebra.Smooth k R := hsm
  have : CharZero R := charZero_of_injective_algebraMap c.injective
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_localization_maximal fun p _ hp ↦ by
    have : p.IsPrime := hp.isPrime
    have : IsDomain (Localization.AtPrime p) :=
      IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
    have := Algebra.Smooth.uniqueFactorizationMonoid_atPrime k R p
    infer_instance
  let e := hV.isoSpec
  let π₁ : (π ⁻¹ᵁ V).toScheme ⟶ Spec (.of R) := π ∣_ V ≫ e.hom
  have hneZ : Nonempty (π ⁻¹ᵁ V) := by
    obtain ⟨⟨x, hx⟩⟩ := hne
    obtain ⟨z, hz⟩ := π.denseRange.exists_mem_open V.isOpen ⟨x, hx⟩
    exact ⟨⟨z, hz⟩⟩
  have : IsIntegral (π ⁻¹ᵁ V).toScheme :=
    have : Nonempty (π ⁻¹ᵁ V).toScheme := hneZ
    isIntegral_of_isOpenImmersion (π ⁻¹ᵁ V).ι
  have : Surjective π := ⟨fun y ↦ by
    have : y ∈ closure (Set.range π) := π.denseRange y
    rwa [π.isClosedMap.isClosed_range.closure_eq] at this⟩
  have : Surjective (π ∣_ V) :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_morphismRestrict π V).flip ‹_›
  have : IsProper (π ∣_ V) :=
    MorphismProperty.of_isPullback (P := @IsProper) (isPullback_morphismRestrict π V).flip ‹_›
  have : IsDominant π₁ := by
    have : Surjective π₁ := inferInstanceAs (Surjective (π ∣_ V ≫ e.hom))
    infer_instance
  have happ : ∀ r : R, π₁.appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
      (π ⁻¹ᵁ V).topIso.inv (π.app V r) := fun r ↦ by
    have h : (Scheme.ΓSpecIso (.of R)).inv ≫ π₁.appTop = π.app V ≫ (π ⁻¹ᵁ V).topIso.inv := by
      simp only [π₁, e, R, Scheme.Hom.comp_appTop, hV.isoSpec_hom_appTop, morphismRestrict_appTop]
      erw [Category.assoc, Iso.inv_hom_id_assoc]
      simp [Scheme.Opens.topIso_inv, Scheme.Hom.app_eq_appLE]
      exact (π.map_appLE _ _).trans (π.appLE_map _ _).symm
    exact congrArg (fun φ ↦ φ.hom r) h
  refine ⟨fun r s hrs ↦ ?_, fun a ha ↦ ?_⟩
  · exact appTop_injective_of_isDominant π₁ ((happ r).trans ((congrArg _ hrs).trans (happ s).symm))
  obtain ⟨h, hh, hhU⟩ : ∃ h : R, h ≠ 0 ∧ J.basicOpen h ≤ U := by
    obtain ⟨⟨x, hx⟩⟩ := hne
    obtain ⟨⟨u, hu⟩⟩ := hU
    obtain ⟨y, hyV, hyU⟩ : ∃ y, y ∈ V ∧ y ∈ U :=
      (nonempty_preirreducible_inter V.isOpen U.isOpen ⟨x, hx⟩ ⟨u, hu⟩)
    obtain ⟨h, hle, hy⟩ := hV.exists_basicOpen_le (V := U) ⟨y, hyU⟩ hyV
    refine ⟨h, ?_, hle⟩
    rintro rfl
    rw [Scheme.basicOpen_zero] at hy
    exact hy
  suffices hc : ∀ φ : R →ₐ[k] k, φ h ≠ 0 → ∀ z₁ z₂ : Spec (.of k) ⟶ (π ⁻¹ᵁ V).toScheme,
      z₁ ≫ π₁ = Spec.map (CommRingCat.ofHom φ.toRingHom) →
      z₂ ≫ π₁ = Spec.map (CommRingCat.ofHom φ.toRingHom) →
      evalPoint z₁ ((π ⁻¹ᵁ V).topIso.inv a) = evalPoint z₂ ((π ⁻¹ᵁ V).topIso.inv a) by
    obtain ⟨r, hr⟩ :=
      exists_appTop_eq_of_const_on_fibres (k := k) π₁ ((π ⁻¹ᵁ V).topIso.inv a) hh hc
    refine ⟨r, ?_⟩
    rw [happ] at hr
    exact (ConcreteCategory.bijective_of_isIso (π ⁻¹ᵁ V).topIso.inv).1 hr
  intro φ hφ z₁ z₂ h₁ h₂
  have hz : ∀ {z : Spec (.of k) ⟶ (π ⁻¹ᵁ V).toScheme},
      z ≫ π₁ = Spec.map (CommRingCat.ofHom φ.toRingHom) →
      (z ≫ (π ⁻¹ᵁ V).ι) ≫ π = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV.fromSpec := by
    intro z hz
    rw [← hz]
    simp only [π₁, e, Category.assoc, IsAffineOpen.isoSpec_hom, hV.toSpecΓ_fromSpec,
      morphismRestrict_ι]
  have hk : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV.fromSpec) ≫ f = 𝟙 _ := by
    have hfs : hV.fromSpec ≫ f = Spec.map (CommRingCat.ofHom c) := by
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV
        (by rw [Scheme.Hom.preimage_top]; exact le_top)]
      simp [c, IsAffineOpen.fromSpec_top]
    rw [Category.assoc, hfs, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    exact φ.commutes r
  have hmem : ∀ p, π ((z₁ ≫ (π ⁻¹ᵁ V).ι) p) ∈ U := fun p ↦ by
    apply hhU
    rw [← hV.fromSpec_image_basicOpen]
    refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) p, ?_, ?_⟩
    · change φ h ∉ (p : PrimeSpectrum k).asIdeal
      have hb : (p : PrimeSpectrum k).asIdeal = ⊥ :=
        ((p : PrimeSpectrum k).asIdeal.eq_bot_or_top).resolve_right p.isPrime.ne_top
      rw [hb]
      simpa using hφ
    · exact (congr($(hz h₁) p)).symm
  obtain ⟨i, hi⟩ := htrans (z₁ ≫ (π ⁻¹ᵁ V).ι) (z₂ ≫ (π ⁻¹ᵁ V).ι)
    (by rw [← Category.assoc, hz h₁, hk]) ((hz h₁).trans (hz h₂).symm) hmem
  rw [evalPoint_topIso_inv, evalPoint_topIso_inv]
  conv_lhs => rw [← ha i]
  rw [← CommRingCat.comp_apply (f := (σ i).appLE _ _ _), Scheme.Hom.appLE_comp_appLE]
  simp only [hi]

end ClassicalLanglands.Picard
