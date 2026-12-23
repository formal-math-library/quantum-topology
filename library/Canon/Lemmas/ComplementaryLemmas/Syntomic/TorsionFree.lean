import Canon.Lemmas.ComplementaryLemmas.Syntomic.RelativePresentation
import Mathlib.Algebra.Module.Presentation.Differentials
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Flat

/-!
# Differentials of syntomic algebras that are generically étale

Let `C` be a syntomic `B`-algebra whose relative differentials are killed by a non-zero-divisor.
Then the differentials of `B` embed, locally, into those of `C`.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.Syntomic

/-- A relative complete intersection whose differentials are killed by a non-zero-divisor has a
cotangent complex without first homology. -/
theorem subsingleton_h1Cotangent {B C : Type*} [CommRing B] [CommRing C] [Algebra B C] {n c : ℕ}
    (P : Algebra.Presentation B C (Fin n) (Fin c)) (hc : c ≤ n) {a : C}
    (ha : a ∈ nonZeroDivisors C) (h : ∀ x : Ω[C⁄B], a • x = 0) :
    Subsingleton (Algebra.H1Cotangent B C) := by
  let D := Localization.Away a
  let N := Fin c →₀ C
  let M := P.toExtension.CotangentSpace
  let f : N →ₗ[C] M := P.toExtension.cotangentComplex ∘ₗ Algebra.Presentation.differentials.hom₁ P
  let i : N →ₗ[C] M :=
    P.cotangentSpaceBasis.repr.symm.toLinearMap ∘ₗ Finsupp.lmapDomain C C (Fin.castLE hc)
  have hf : Function.Injective f := by
    have : Module.Flat C D := IsLocalization.flat D (Submonoid.powers a)
    have : Module.Finite C M := Module.Finite.of_basis P.cotangentSpaceBasis
    have hi : Function.Injective i := P.cotangentSpaceBasis.repr.symm.injective.comp
      (Finsupp.mapDomain_injective (Fin.castLE_injective hc))
    have hex : Function.Exact f P.toExtension.toKaehler :=
      (Algebra.Presentation.differentials.surjective_hom₁ P).comp_exact_iff_exact.2
        P.toExtension.exact_cotangentComplex_toKaehler
    have h0 (x : D ⊗[C] Ω[C⁄B]) : x = 0 := by
      obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := D) a
      induction x with
      | zero => rfl
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul d x =>
        have : d = a • (↑u⁻¹ * d) := by
          rw [Algebra.smul_def, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
        rw [this, smul_tmul, h, tmul_zero]
    have hsurj : Function.Surjective (f.baseChange D) := fun x ↦
      (lTensor_exact D hex P.toExtension.toKaehler_surjective x).1 (h0 _)
    have hinj := OrzechProperty.injective_of_surjective_of_injective (i.baseChange D) _
      (Module.Flat.lTensor_preserves_injective_linearMap i hi) hsurj
    have hN : Function.Injective (TensorProduct.mk C D N 1) := by
      convert! (Module.Flat.rTensor_preserves_injective_linearMap (M := N) (Algebra.linearMap C D)
        (IsLocalization.injective D (Submonoid.powers_le.2 ha))).comp
          (TensorProduct.lid C N).symm.injective using 1
      ext
      simp
    exact fun x y h ↦ hN (hinj (by simp [h]))
  refine P.equivH1Cotangent.symm.subsingleton_congr.2
    ((Algebra.Extension.subsingleton_h1Cotangent P.toExtension).2 ?_)
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := Algebra.Presentation.differentials.surjective_hom₁ P x
  rw [hf (hx.trans (map_zero f).symm), map_zero]

/-- A differential of `B` that vanishes on `C` vanishes near the image of each prime of `C`, if `C`
is syntomic over `B` and its relative differentials are killed by a non-zero-divisor. -/
theorem exists_notMem_smul_eq_zero {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C] (h : Algebra.IsSyntomic B C)
    {a : C} (ha : a ∈ nonZeroDivisors C) (haΩ : ∀ x : Ω[C⁄B], a • x = 0) (q : Ideal C) [q.IsPrime]
    {η : Ω[B⁄A]} (hη : KaehlerDifferential.map A A B C η = 0) :
    ∃ b : B, algebraMap B C b ∉ q ∧ b • η = 0 := by
  obtain ⟨s, hs, n, c, hc, ⟨P⟩, -⟩ := exists_presentation h (q.comap (algebraMap B C)) q
  let C' := Localization.Away s
  have : Module.Flat B C' := (isSyntomic_away h s).flat
  have : Subsingleton (Algebra.H1Cotangent B C') := by
    refine subsingleton_h1Cotangent P hc (a := algebraMap C C' a)
      (IsLocalization.map_nonZeroDivisors_le (Submonoid.powers s) C' ⟨a, ha, rfl⟩) fun x ↦ ?_
    have hx : x ∈ Submodule.span C' (Set.range
        (KaehlerDifferential.map B B C C' ∘ KaehlerDifferential.D B C)) := by
      rw [KaehlerDifferential.span_range_map_derivation_of_isLocalization B C C'
        (Submonoid.powers s)]
      trivial
    refine (Submodule.span_le.2 ?_ :
      _ ≤ LinearMap.ker (LinearMap.lsmul C' Ω[C'⁄B] (algebraMap C C' a))) hx
    rintro _ ⟨y, rfl⟩
    change algebraMap C C' a • KaehlerDifferential.map B B C C' (KaehlerDifferential.D B C y) = 0
    rw [algebraMap_smul, ← map_smul, haΩ, map_zero]
  let q' := q.map (algebraMap C C')
  have : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) C' q ‹_›
    ((Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical ‹_›)).2 hs)
  have h1 : (1 : C') ⊗ₜ[B] η = 0 := by
    refine (injective_iff_map_eq_zero (KaehlerDifferential.mapBaseChange A B C')).2
      (fun x hx ↦ ?_) (Eq.trans ?_ (map_zero _).symm)
    · obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange A B C' x).1 hx
      rw [Subsingleton.elim y 0, map_zero]
    · have e : (KaehlerDifferential.map A A C C').restrictScalars B ∘ₗ
          KaehlerDifferential.map A A B C = KaehlerDifferential.map A A B C' := by
        refine Derivation.liftKaehlerDifferential_unique _ _ ?_
        ext b
        simp [← IsScalarTower.algebraMap_apply]
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, ← e, LinearMap.comp_apply, hη, map_zero]
  by_contra! hc
  let j : B →ₗ[B] Ω[B⁄A] := LinearMap.toSpanSingleton B _ η
  let I : Ideal B := LinearMap.ker j
  have hj : Function.Injective (I.liftQ j le_rfl) := LinearMap.ker_eq_bot.1
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have h2 : (1 : C') ⊗ₜ[B] (I.mkQ 1) = 0 := by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := C') _ hj ?_
    rw [LinearMap.lTensor_tmul, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply, one_smul, h1, map_zero]
  have h3 := congrArg (tensorQuotEquivQuotSMul C' I) h2
  rw [map_zero] at h3
  have h4 := (tensorQuotEquivQuotSMul_tmul_mk I (1 : C') 1).symm.trans h3
  rw [one_smul, Submodule.Quotient.mk_eq_zero] at h4
  have h5 : I • (⊤ : Submodule B C') ≤ q'.restrictScalars B := by
    refine Submodule.smul_le.2 fun b hb x _ ↦ ?_
    have hbq : algebraMap B C b ∈ q := not_not.1 fun h ↦ hc b h (LinearMap.mem_ker.1 hb)
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply B C]
    exact q'.mul_mem_right x (Ideal.mem_map_of_mem _ hbq)
  exact (Ideal.ne_top_iff_one q').1 (Ideal.IsPrime.ne_top ‹_›) (h5 h4)

/-- If `C` becomes unramified over `B` when `a` is inverted, then a power of `a` kills the relative
differentials of `C`. -/
theorem exists_pow_smul_eq_zero {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [Algebra.FiniteType B C] (a : C) (D : Type*) [CommRing D] [Algebra C D] [Algebra B D]
    [IsScalarTower B C D] [IsLocalization.Away a D] [Algebra.FormallyUnramified B D] :
    ∃ k : ℕ, ∀ x : Ω[C⁄B], a ^ k • x = 0 := by
  have h := LocalizedModule.subsingleton_iff_support_subset.1 (LocalizedModule.subsingleton_iff.2
    ((IsLocalizedModule.subsingleton_iff (Submonoid.powers a)
      (KaehlerDifferential.map B B C D)).1 inferInstance))
  rw [Module.support_eq_zeroLocus, ← PrimeSpectrum.zeroLocus_span {a},
    PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at h
  obtain ⟨k, hk⟩ := h (Ideal.mem_span_singleton_self a)
  exact ⟨k, Module.mem_annihilator.1 hk⟩

/-- If `p` is a non-zero-divisor in `A`, then it is one in each flat `A`-algebra. -/
theorem natCast_mem_nonZeroDivisors_of_flat {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : φ.Flat) {p : ℕ} (hp : (p : A) ∈ nonZeroDivisors A) : (p : B) ∈ nonZeroDivisors B := by
  algebraize [φ]
  refine mem_nonZeroDivisors_iff_right.2 fun x hx ↦
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) hp ?_
  change (p : A) • x = (p : A) • (0 : B)
  rw [smul_zero, Algebra.smul_def, map_natCast, mul_comm, hx]

end ComplementaryLemmas.Syntomic
