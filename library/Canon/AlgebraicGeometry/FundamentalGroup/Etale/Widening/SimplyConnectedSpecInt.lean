import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Unramified.Dedekind
import Canon.AlgebraicGeometry.FundamentalGroup.Etale

universe u

open CategoryTheory

noncomputable section

namespace SimplyConnectedSpecInt

open AlgebraicGeometry

theorem ringHom_field_int_elim (k : Type*) [Field k] (φ : k →+* ℤ) : False := by
  have h2 : (2 : k) ≠ 0 := fun h => by
    have := congrArg φ h
    rw [map_ofNat, map_zero] at this
    exact absurd this (by decide)
  have h := congrArg φ (mul_inv_cancel₀ h2)
  rw [map_mul, map_ofNat, map_one] at h
  omega

theorem isEmpty_spec_int_to_spec_field (k : Type) [Field k] :
    IsEmpty (Spec (.of ℤ) ⟶ Spec (.of k)) :=
  ⟨fun f => ringHom_field_int_elim k
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso (.of ℤ)).hom).hom⟩

theorem not_exists_sepClosed_structure_morphism :
    ¬ ∃ (k : Type) (_ : Field k) (_ : IsSepClosed k), Nonempty (Spec (.of ℤ) ⟶ Spec (.of k)) :=
  fun ⟨k, _, _, ⟨f⟩⟩ => (isEmpty_spec_int_to_spec_field k).elim f

theorem int_surjective_of_unramified_domain (B : Type) [CommRing B] [IsDomain B]
    [Module.Finite ℤ B] [Algebra.FormallyUnramified ℤ B] [CharZero B] :
    Function.Surjective (algebraMap ℤ B) := by
  have := isDedekindDomain.of_formallyUnramified ℤ B
  let L := FractionRing B
  have : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective B L)
  have : IsIntegralClosure B ℤ L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : @IsScalarTower ℤ ℚ L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have : Algebra.IsAlgebraic ℚ L := isAlgebraic_of_isFractionRing ℤ B ℚ L
  have : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) L :=
    IsIntegralClosure.isLocalization ℤ ℚ L B
  have : FiniteDimensional ℚ L := .of_isLocalization ℤ B (nonZeroDivisors ℤ)
  have : NumberField L := ⟨⟩
  have hd : ∀ p : ℤ, Prime p → ¬ p ∣ NumberField.discr L := fun p hp =>
    (NumberField.not_dvd_discr_iff_forall_mem L B hp).mpr fun P _ _ => inferInstance
  have hu : (NumberField.discr L).natAbs = 1 := by
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    exact hd p (Nat.prime_iff_prime_int.mp hp) (Int.ofNat_dvd_left.mpr hpd)
  have hr : Module.finrank ℚ L = 1 := by
    by_contra h
    have := NumberField.abs_discr_gt_two (K := L)
      (lt_of_le_of_ne Module.finrank_pos (Ne.symm h))
    rw [Int.abs_eq_natAbs, hu] at this
    omega
  have htop := Subalgebra.bot_eq_top_of_finrank_eq_one hr
  intro b
  obtain ⟨q, hq⟩ := Algebra.mem_bot.mp
    (htop ▸ Algebra.mem_top : algebraMap B L b ∈ (⊥ : Subalgebra ℚ L))
  have hb : _root_.IsIntegral ℤ (algebraMap B L b) :=
    (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom ℤ B L)
  rw [← hq] at hb
  have hq' : _root_.IsIntegral ℤ q :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ L) (algebraMap ℚ L).injective).mp hb
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  refine ⟨n, IsFractionRing.injective B L ?_⟩
  rw [← hq, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem int_bijective_of_etale (A : Type) [CommRing A] [Module.Finite ℤ A] [Algebra.Etale ℤ A]
    [ConnectedSpace (PrimeSpectrum A)] : Function.Bijective (algebraMap ℤ A) := by
  have : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have hinj : Function.Injective (algebraMap ℤ A) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    rw [Algebra.algebraMap_eq_smul_one, smul_eq_zero] at hn
    exact hn.resolve_right one_ne_zero
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) ⊥ ⊥
    (by rw [Ideal.comap_bot_of_injective _ hinj])
  have hBinj : Function.Injective (algebraMap ℤ (A ⧸ Q)) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    have : algebraMap ℤ A n ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hn
    rw [← Ideal.mem_comap, hQc] at this
    exact this
  have : CharZero (A ⧸ Q) := charZero_of_injective_algebraMap hBinj
  have : @Algebra.FormallyUnramified ℤ (A ⧸ Q) _ _ (Ring.toIntAlgebra _) := by
    convert (Algebra.FormallyUnramified.comp ℤ A (A ⧸ Q))
    exact Subsingleton.elim _ _
  have hBsurj := int_surjective_of_unramified_domain (A ⧸ Q)
  let e : ℤ ≃+* A ⧸ Q := RingEquiv.ofBijective (algebraMap ℤ (A ⧸ Q)) ⟨hBinj, hBsurj⟩
  let s : A →+* ℤ := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ x, Ideal.Quotient.mk Q x = algebraMap ℤ (A ⧸ Q) (s x) := fun x =>
    (e.apply_symm_apply _).symm
  have hsub : ∀ x, x - algebraMap ℤ A (s x) ∈ Q := fun x => by
    rw [← Ideal.Quotient.eq, hs]
    simp only [algebraMap_int_eq, eq_intCast, map_intCast]
  have hQ2 : Q ≤ Q ^ 2 := by
    let I : Ideal (A ⧸ Q ^ 2) := Q.map (Ideal.Quotient.mk (Q ^ 2))
    have hI : IsNilpotent I := ⟨2, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
    let g₂ : A →ₐ[ℤ] A ⧸ Q ^ 2 := ((algebraMap ℤ (A ⧸ Q ^ 2)).comp s).toIntAlgHom
    have hg := Algebra.FormallyUnramified.ext I hI (g₁ := Ideal.Quotient.mkₐ ℤ (Q ^ 2))
      (g₂ := g₂) fun x => by
        rw [Ideal.Quotient.eq]
        change Ideal.Quotient.mk (Q ^ 2) x - ((s x : ℤ) : A ⧸ Q ^ 2) ∈
          Q.map (Ideal.Quotient.mk (Q ^ 2))
        have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Q ^ 2)) (hsub x)
        simpa only [map_sub, algebraMap_int_eq, eq_intCast, map_intCast] using this
    intro x hx
    have h0 : s x = 0 := hBinj (by rw [← hs, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])
    have := congrArg (fun g : A →ₐ[ℤ] A ⧸ Q ^ 2 => g x) hg
    change Ideal.Quotient.mk (Q ^ 2) x = ((s x : ℤ) : A ⧸ Q ^ 2) at this
    rw [h0, Int.cast_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have hidem : IsIdempotentElem Q :=
    le_antisymm Ideal.mul_le_left (by rw [← pow_two]; exact hQ2)
  have : IsNoetherianRing A := IsNoetherianRing.of_finite ℤ A
  obtain ⟨f, hf, hQf⟩ := (Ideal.isIdempotentElem_iff_of_fg Q (IsNoetherian.noetherian Q)).mp hidem
  have hf0 : f = 0 := by
    have hcl : IsClopen (PrimeSpectrum.zeroLocus ({f} : Set A)) :=
      PrimeSpectrum.isClopen_iff_zeroLocus.mpr ⟨f, hf, rfl⟩
    have hne : (PrimeSpectrum.zeroLocus ({f} : Set A)).Nonempty :=
      ⟨⟨Q, hQ⟩, by simp only [hQf, PrimeSpectrum.mem_zeroLocus, Submodule.subset_span]⟩
    have huniv := hcl.eq_univ hne
    obtain ⟨n, hn⟩ : IsNilpotent f := nilpotent_iff_mem_prime.mpr fun J hJ => by
      have : (⟨J, hJ⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.zeroLocus ({f} : Set A) :=
        huniv ▸ Set.mem_univ _
      exact this rfl
    rw [← hf.pow_succ_eq n, pow_succ, hn, zero_mul]
  have hQbot : Q = ⊥ := by rw [hQf, hf0, Submodule.span_singleton_eq_bot.mpr rfl]
  refine ⟨hinj, fun a => ⟨s a, ?_⟩⟩
  have := hsub a
  rw [hQbot, Ideal.mem_bot, sub_eq_zero] at this
  exact this.symm

theorem isAlgebraicallySimplyConnected_spec_int :
    (Spec (.of ℤ)).IsAlgebraicallySimplyConnected := by
  refine ⟨inferInstance, fun Y hY => ?_⟩
  let f : Y.left ⟶ Spec (.of ℤ) := Y.hom
  have hfi : IsFinite f := Y.prop.1
  have het : Etale f := Y.prop.2
  change IsIso f
  clear_value f
  have : IsAffine Y.left := isAffine_of_isAffineHom f
  let ψ : CommRingCat.of ℤ ⟶ Γ(Y.left, ⊤) := (Scheme.ΓSpecIso _).inv ≫ f.appTop
  have hf : f = Y.left.isoSpec.hom ≫ Spec.map ψ := by
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec]
    change f = f ≫ Spec.map (Scheme.ΓSpecIso _).hom ≫ Spec.map (Scheme.ΓSpecIso _).inv
    rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  rw [hf] at het hfi ⊢
  have : Etale (Y.left.isoSpec.inv ≫ Y.left.isoSpec.hom ≫ Spec.map ψ) := inferInstance
  rw [Iso.inv_hom_id_assoc] at this
  have hψ : ψ.hom.Etale := HasRingHomProperty.Spec_iff.mp this
  have : IsFinite (Y.left.isoSpec.inv ≫ Y.left.isoSpec.hom ≫ Spec.map ψ) := inferInstance
  rw [Iso.inv_hom_id_assoc] at this
  have hψf : ψ.hom.Finite := (IsFinite.SpecMap_iff _).mp this
  rw [isIso_comp_left_iff, isIso_SpecMap_iff]
  have hψ' : ψ.hom = algebraMap ℤ Γ(Y.left, ⊤) := RingHom.ext_int _ _
  rw [hψ'] at hψ hψf ⊢
  have : Algebra.Etale ℤ Γ(Y.left, ⊤) := RingHom.etale_algebraMap.mp hψ
  have : Module.Finite ℤ Γ(Y.left, ⊤) := RingHom.finite_algebraMap.mp hψf
  have : ConnectedSpace (PrimeSpectrum Γ(Y.left, ⊤)) :=
    Y.left.isoSpec.hom.homeomorph.surjective.connectedSpace Y.left.isoSpec.hom.continuous
  exact int_bijective_of_etale Γ(Y.left, ⊤)

theorem isAlgebraicallySimplyConnected_spec_sepClosed (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] : (Spec (.of Ω)).IsAlgebraicallySimplyConnected := by
  refine ⟨inferInstance, fun Y hY => ?_⟩
  let f : Y.left ⟶ Spec (.of Ω) := Y.hom
  have : IsFinite f := Y.prop.1
  have het : Etale f := Y.prop.2
  change IsIso f
  clear_value f
  have : IsAffine Y.left := isAffine_of_isAffineHom f
  let ψ : CommRingCat.of Ω ⟶ Γ(Y.left, ⊤) := (Scheme.ΓSpecIso _).inv ≫ f.appTop
  have hf : f = Y.left.isoSpec.hom ≫ Spec.map ψ := by
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec]
    change f = f ≫ Spec.map (Scheme.ΓSpecIso _).hom ≫ Spec.map (Scheme.ΓSpecIso _).inv
    rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  rw [hf] at het ⊢
  have : Etale (Y.left.isoSpec.inv ≫ Y.left.isoSpec.hom ≫ Spec.map ψ) := inferInstance
  rw [Iso.inv_hom_id_assoc] at this
  have hψ : ψ.hom.Etale := HasRingHomProperty.Spec_iff.mp this
  rw [isIso_comp_left_iff, isIso_SpecMap_iff]
  let _ : Algebra Ω Γ(Y.left, ⊤) := ψ.hom.toAlgebra
  have : Algebra.Etale Ω Γ(Y.left, ⊤) := RingHom.etale_algebraMap.mp hψ
  have := Algebra.FormallyUnramified.finite_of_free Ω Γ(Y.left, ⊤)
  have : IsArtinianRing Γ(Y.left, ⊤) := isArtinian_of_tower Ω inferInstance
  have : ConnectedSpace (PrimeSpectrum Γ(Y.left, ⊤)) :=
    Y.left.isoSpec.hom.homeomorph.surjective.connectedSpace Y.left.isoSpec.hom.continuous
  have : Subsingleton (PrimeSpectrum Γ(Y.left, ⊤)) :=
    subsingleton_of_preconnected_totallyDisconnected
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (PrimeSpectrum Γ(Y.left, ⊤)))
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(Y.left, ⊤)
  have hc : ⇑ψ.hom = e.symm ∘ algebraMap Ω (PrimeSpectrum Γ(Y.left, ⊤) → Ω) := by
    funext a
    exact (e.symm.commutes a).symm
  rw [hc]
  refine e.symm.bijective.comp ⟨fun a b h => congrFun h p₀, fun g => ⟨g p₀, ?_⟩⟩
  funext p
  exact congrArg g (Subsingleton.elim p₀ p)

end SimplyConnectedSpecInt
