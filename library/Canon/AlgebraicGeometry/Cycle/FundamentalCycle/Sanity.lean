import Canon.AlgebraicGeometry.Cycle.FundamentalCycle
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.SimpleModule.Basic

namespace PrimeSpectrum

/-- `ℤ/4` is nontrivial. -/
theorem nontrivial_zmod_four : Nontrivial (ZMod 4) :=
  ⟨⟨0, 1, by decide⟩⟩

/-- `ℤ/4` is a local ring. -/
theorem isLocalRing_zmod_four : IsLocalRing (ZMod 4) := by
  have := nontrivial_zmod_four
  have h : ∀ a : ZMod 4, (∃ b, a * b = 1) ∨ ∃ b, (1 - a) * b = 1 := by decide
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
    (h a).imp (fun ⟨b, hb⟩ ↦ IsUnit.of_mul_eq_one b hb) (fun ⟨b, hb⟩ ↦ IsUnit.of_mul_eq_one b hb)

/-- `ℤ ⧸ (4)` is finite. -/
theorem finite_int_quotient_four : Finite (ℤ ⧸ Ideal.span {(4 : ℤ)}) :=
  Finite.of_equiv (ZMod 4)
    (Int.quotientSpanEquivZMod 4 : ℤ ⧸ Ideal.span {(4 : ℤ)} ≃+* ZMod 4).toEquiv.symm

/-- `ℤ ⧸ (4)` is a local ring. -/
theorem isLocalRing_int_quotient_four : IsLocalRing (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
  have := nontrivial_zmod_four
  have := isLocalRing_zmod_four
  let e : ℤ ⧸ Ideal.span {(4 : ℤ)} ≃+* ZMod 4 := Int.quotientSpanEquivZMod 4
  have : Nontrivial (ℤ ⧸ Ideal.span {(4 : ℤ)}) := e.surjective.nontrivial
  exact IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective

/-- The order of vanishing of `4` in `ℤ` is `2`. -/
theorem ord_int_four : Ring.ord ℤ 4 = 2 := by
  rw [show (4 : ℤ) = 2 * 2 by norm_num, Ring.ord_mul ℤ (mem_nonZeroDivisors_of_ne_zero two_ne_zero),
    Ring.ord_of_irreducible Int.prime_two.irreducible]
  exact one_add_one_eq_two

/-- `ℓ_{ℤ/4}(ℤ/4) = 2`. -/
theorem length_self_int_quotient_four :
    Module.length (ℤ ⧸ Ideal.span {(4 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) = 2 := by
  have hsurj : Function.Surjective (algebraMap ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) := fun y ↦ by
    obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨n, rfl⟩
  exact (Module.length_eq_of_surjective hsurj).symm.trans ord_int_four

/-- The localisation of a local ring at its maximal ideal has the same length as the ring. -/
theorem length_localization_atPrime_maximalIdeal (B : Type*) [CommRing B] [IsLocalRing B] :
    Module.length (Localization.AtPrime (IsLocalRing.maximalIdeal B))
      (Localization.AtPrime (IsLocalRing.maximalIdeal B)) = Module.length B B := by
  let e : B ≃ₐ[B] Localization.AtPrime (IsLocalRing.maximalIdeal B) :=
    IsLocalization.atUnits B (IsLocalRing.maximalIdeal B).primeCompl
      (fun x ↦ by simpa using! fun a ↦ a)
  have hsurj : Function.Surjective
      (algebraMap B (Localization.AtPrime (IsLocalRing.maximalIdeal B))) := fun y ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (e.commutes x).symm⟩
  exact (Module.length_eq_of_surjective hsurj).symm.trans e.toLinearEquiv.length_eq.symm

/-- The localisation of a domain at `(0)` (its fraction field) has length `1`. -/
theorem length_localization_atPrime_bot (B : Type*) [CommRing B] [IsDomain B] :
    Module.length (Localization.AtPrime (⊥ : Ideal B)) (Localization.AtPrime (⊥ : Ideal B)) =
      1 := by
  have hF : IsField (Localization.AtPrime (⊥ : Ideal B)) := by
    simp [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
  refine Module.length_eq_one_iff.mpr
    (isSimpleModule_self_iff_isUnit.mpr ⟨inferInstance, fun x hx ↦ ?_⟩)
  obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx
  exact IsUnit.of_mul_eq_one y hy

/-- Every irreducible component of the spectrum of a domain has generic point `(0)`. -/
theorem vanishingIdeal_irreducibleComponent_of_isDomain (B : Type*) [CommRing B] [IsDomain B]
    (C : irreducibleComponents (PrimeSpectrum B)) :
    vanishingIdeal (C : Set (PrimeSpectrum B)) = ⊥ := by
  have hmin : vanishingIdeal (C : Set (PrimeSpectrum B)) ∈ minimalPrimes B := by
    rw [← vanishingIdeal_irreducibleComponents]
    exact ⟨C.1, C.2, rfl⟩
  rw [IsDomain.minimalPrimes_eq_singleton_bot] at hmin
  exact hmin

/-- `ℤ × 0` is a maximal ideal of `ℤ × 𝔽₂` (the point `Spec 𝔽₂`). -/
theorem isMaximal_prod_top_bot : (Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal (ZMod 2))).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h ↦ one_ne_zero (Ideal.mem_bot.mp ((Ideal.mem_prod _ _).mp h).2),
    fun J x hle hx hxJ ↦ ?_⟩
  have hx2 : x.2 = 1 := by
    have hne : x.2 ≠ 0 := fun h0 ↦
      hx ((Ideal.mem_prod _ _).mpr ⟨Submodule.mem_top, Ideal.mem_bot.mpr h0⟩)
    revert hne
    generalize x.2 = a
    revert a
    decide
  have h1 : 1 - x ∈ J :=
    hle ((Ideal.mem_prod _ _).mpr ⟨Submodule.mem_top, Ideal.mem_bot.mpr (by simp [hx2])⟩)
  simpa using J.add_mem hxJ h1

/-- `ℤ × 0` is a minimal prime of `ℤ × 𝔽₂`. -/
theorem prod_top_bot_mem_minimalPrimes :
    Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal (ZMod 2)) ∈ minimalPrimes (ℤ × ZMod 2) := by
  refine ⟨⟨Ideal.isPrime_ideal_prod_top', bot_le⟩, fun q hq hqp ↦ ?_⟩
  rcases (Ideal.ideal_prod_prime q).mp hq.1 with ⟨P, -, rfl⟩ | ⟨Q, -, rfl⟩
  · exfalso
    have h := hqp ((Ideal.mem_prod _ _).mpr ⟨P.zero_mem, Submodule.mem_top⟩ :
      ((0 : ℤ), (1 : ZMod 2)) ∈ Ideal.prod P ⊤)
    exact one_ne_zero (Ideal.mem_bot.mp ((Ideal.mem_prod _ _).mp h).2)
  · exact Ideal.prod_mono le_rfl bot_le

/-- The point `Spec 𝔽₂ = V(ℤ × 0)` is an irreducible component of `Spec (ℤ × 𝔽₂)`. -/
theorem zeroLocus_prod_top_bot_mem :
    zeroLocus ((Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal (ZMod 2)) : Ideal (ℤ × ZMod 2)) :
      Set (ℤ × ZMod 2)) ∈ irreducibleComponents (PrimeSpectrum (ℤ × ZMod 2)) := by
  rw [← zeroLocus_minimalPrimes]
  exact ⟨_, prod_top_bot_mem_minimalPrimes, rfl⟩

/-- `dim 𝔽₂ = 0 ≠ dim (ℤ × 𝔽₂)` (which is at least `dim ℤ = 1`). -/
theorem ringKrullDim_quotient_prod_top_bot_ne :
    ringKrullDim ((ℤ × ZMod 2) ⧸ Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal (ZMod 2))) ≠
      ringKrullDim (ℤ × ZMod 2) := by
  rw [ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp isMaximal_prod_top_bot)]
  have h1 : ringKrullDim ℤ ≤ ringKrullDim (ℤ × ZMod 2) :=
    ringKrullDim_le_of_surjective (RingHom.fst ℤ (ZMod 2)) Prod.fst_surjective
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField] at h1
  intro h
  rw [← h] at h1
  exact absurd h1 (by decide)

/-- Localisations at equal primes have equal self-lengths (transport along `p = q`). -/
theorem length_localization_atPrime_congr {B : Type*} [CommRing B] (p q : Ideal B) [p.IsPrime]
    [q.IsPrime] (h : p = q) :
    Module.length (Localization.AtPrime p) (Localization.AtPrime p) =
      Module.length (Localization.AtPrime q) (Localization.AtPrime q) := by
  subst h
  rfl

/-- The generic point of an irreducible component of `Spec B` is a minimal prime. -/
theorem vanishingIdeal_component_mem_minimalPrimes {B : Type*} [CommRing B]
    (C : irreducibleComponents (PrimeSpectrum B)) :
    vanishingIdeal (C : Set (PrimeSpectrum B)) ∈ minimalPrimes B := by
  rw [← vanishingIdeal_irreducibleComponents]
  exact ⟨C.1, C.2, rfl⟩

/-- For a local artinian ring `B` (one point), the multiplicity is the length `ℓ_B(B)`. -/
theorem componentMultiplicity_eq_length_of_isLocalRing (B : Type*) [CommRing B] [IsLocalRing B]
    [IsArtinianRing B] (C : irreducibleComponents (PrimeSpectrum B)) :
    componentMultiplicity B C = Module.length B B := by
  have hp : (vanishingIdeal (C : Set (PrimeSpectrum B))).IsPrime :=
    isIrreducible_iff_vanishingIdeal_isPrime.mp C.2.1
  unfold componentMultiplicity
  exact (length_localization_atPrime_congr _ _ (IsLocalRing.eq_maximalIdeal hp.isMaximal')).trans
    (length_localization_atPrime_maximalIdeal B)

/-- The point of `Spec (ℤ/4)` has multiplicity `ℓ(ℤ/4) = 2`. -/
theorem componentMultiplicity_int_quotient_four
    (C : irreducibleComponents (PrimeSpectrum (ℤ ⧸ Ideal.span {(4 : ℤ)}))) :
    componentMultiplicity (ℤ ⧸ Ideal.span {(4 : ℤ)}) C = 2 := by
  have := isLocalRing_int_quotient_four
  have := finite_int_quotient_four
  have : IsArtinianRing (ℤ ⧸ Ideal.span {(4 : ℤ)}) := isArtinian_of_finite
  have hp : (vanishingIdeal (C : Set (PrimeSpectrum (ℤ ⧸ Ideal.span {(4 : ℤ)})))).IsPrime :=
    isIrreducible_iff_vanishingIdeal_isPrime.mp C.2.1
  unfold componentMultiplicity
  exact (length_localization_atPrime_congr _ _ (IsLocalRing.eq_maximalIdeal hp.isMaximal')).trans
    ((length_localization_atPrime_maximalIdeal _).trans length_self_int_quotient_four)

/-- For a noetherian ring the multiplicity is finite: the local ring at a minimal prime is
artinian. -/
theorem componentMultiplicity_ne_top (B : Type*) [CommRing B] [IsNoetherianRing B]
    (C : irreducibleComponents (PrimeSpectrum B)) : componentMultiplicity B C ≠ ⊤ := by
  have hp : (vanishingIdeal (C : Set (PrimeSpectrum B))).IsPrime :=
    isIrreducible_iff_vanishingIdeal_isPrime.mp C.2.1
  have hmin := vanishingIdeal_component_mem_minimalPrimes C
  unfold componentMultiplicity
  have hdim : ringKrullDim (Localization.AtPrime (vanishingIdeal (C : Set (PrimeSpectrum B)))) =
      0 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (vanishingIdeal (C : Set (PrimeSpectrum B)))
      (Localization.AtPrime _), Ideal.height_eq_zero_iff.mpr hmin]
    all_goals rfl
  have : Ring.KrullDimLE 0 (Localization.AtPrime (vanishingIdeal (C : Set (PrimeSpectrum B)))) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  have : IsArtinianRing (Localization.AtPrime (vanishingIdeal (C : Set (PrimeSpectrum B)))) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  exact Module.length_ne_top

/-- For a domain the multiplicity of its one component is `1` (a reduced, irreducible scheme). -/
theorem componentMultiplicity_of_isDomain (B : Type*) [CommRing B] [IsDomain B]
    (C : irreducibleComponents (PrimeSpectrum B)) : componentMultiplicity B C = 1 := by
  have hp : (vanishingIdeal (C : Set (PrimeSpectrum B))).IsPrime :=
    isIrreducible_iff_vanishingIdeal_isPrime.mp C.2.1
  unfold componentMultiplicity
  exact (length_localization_atPrime_congr _ ⊥
    (vanishingIdeal_irreducibleComponent_of_isDomain B C)).trans (length_localization_atPrime_bot B)

/-- For a noetherian domain `B` the cycle is `1·[Spec B]`. -/
theorem topDimensionalCycle_of_isDomain (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (C : irreducibleComponents (PrimeSpectrum B)) : topDimensionalCycle B C = 1 := by
  have hdim : ringKrullDim (B ⧸ vanishingIdeal (C : Set (PrimeSpectrum B))) = ringKrullDim B := by
    rw [vanishingIdeal_irreducibleComponent_of_isDomain B C]
    exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot B)
  simp only [topDimensionalCycle, Finsupp.ofSupportFinite_coe]
  rw [if_pos hdim, componentMultiplicity_of_isDomain]
  all_goals rfl

/-- The cycle of `Spec ℤ` is `1·[Spec ℤ]`. -/
theorem topDimensionalCycle_int (C : irreducibleComponents (PrimeSpectrum ℤ)) :
    topDimensionalCycle ℤ C = 1 :=
  topDimensionalCycle_of_isDomain ℤ C

/-- The cycle of `Spec (ℤ/4)` is `2·[pt]`, coefficientwise. -/
theorem topDimensionalCycle_int_quotient_four
    (C : irreducibleComponents (PrimeSpectrum (ℤ ⧸ Ideal.span {(4 : ℤ)}))) :
    topDimensionalCycle (ℤ ⧸ Ideal.span {(4 : ℤ)}) C = 2 := by
  have := isLocalRing_int_quotient_four
  have := finite_int_quotient_four
  have : IsArtinianRing (ℤ ⧸ Ideal.span {(4 : ℤ)}) := isArtinian_of_finite
  have hp : (vanishingIdeal (C : Set (PrimeSpectrum (ℤ ⧸ Ideal.span {(4 : ℤ)})))).IsPrime :=
    isIrreducible_iff_vanishingIdeal_isPrime.mp C.2.1
  have hdim : ringKrullDim ((ℤ ⧸ Ideal.span {(4 : ℤ)}) ⧸
      vanishingIdeal (C : Set (PrimeSpectrum (ℤ ⧸ Ideal.span {(4 : ℤ)})))) =
      ringKrullDim (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
    rw [IsLocalRing.eq_maximalIdeal hp.isMaximal', ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)]
    exact (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance).symm
  simp only [topDimensionalCycle, Finsupp.ofSupportFinite_coe]
  rw [if_pos hdim, componentMultiplicity_int_quotient_four]
  all_goals rfl

/-- The cycle of `Spec (ℤ/4)` agrees with the finitely supported function with value `2`. -/
theorem topDimensionalCycle_int_quotient_four_eq :
    haveI : Finite (irreducibleComponents (PrimeSpectrum (ℤ ⧸ Ideal.span {(4 : ℤ)}))) :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
    topDimensionalCycle (ℤ ⧸ Ideal.span {(4 : ℤ)}) =
      Finsupp.ofSupportFinite (fun _ ↦ 2) (Set.toFinite _) :=
  Finsupp.ext fun C ↦ topDimensionalCycle_int_quotient_four C

/-- In the non-equidimensional `Spec (ℤ × 𝔽₂) = Spec ℤ ⊔ Spec 𝔽₂`, the point `Spec 𝔽₂` is a
component of dimension `0 < 1` and is not counted by the top-dimensional cycle. -/
theorem topDimensionalCycle_int_prod_zmod_two_point :
    topDimensionalCycle (ℤ × ZMod 2) ⟨_, zeroLocus_prod_top_bot_mem⟩ = 0 := by
  have hv : vanishingIdeal (zeroLocus ((Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal (ZMod 2)) :
      Ideal (ℤ × ZMod 2)) : Set (ℤ × ZMod 2))) = Ideal.prod ⊤ ⊥ :=
    (vanishingIdeal_zeroLocus_eq_radical _).trans Ideal.isPrime_ideal_prod_top'.radical
  simp only [topDimensionalCycle, Finsupp.ofSupportFinite_coe]
  rw [hv]
  exact if_neg ringKrullDim_quotient_prod_top_bot_ne

/-- The special fibre of `Spec ℤ` at `4` is `Spec (ℤ/4)`: one point of multiplicity `2`. -/
theorem specialFibreCycle_int_four :
    ∀ C, specialFibreCycle (4 : ℤ) ℤ C = 2 :=
  fun C ↦ topDimensionalCycle_int_quotient_four C

/-- The special fibre of `Spec ℤ` at the uniformiser `2` is the reduced point `Spec 𝔽₂`. -/
theorem specialFibreCycle_int_two :
    ∀ C, specialFibreCycle (2 : ℤ) ℤ C = 1 := by
  intro C
  have : (Ideal.span {algebraMap ℤ ℤ 2}).IsPrime :=
    (Ideal.span_singleton_prime (by simp)).mpr Int.prime_two
  exact topDimensionalCycle_of_isDomain _ C

/-- When `ϖ` is a unit the special fibre is empty and its cycle is `0`. -/
theorem specialFibreCycle_of_isUnit {𝒪 : Type*} [CommRing 𝒪] (ϖ : 𝒪) (R : Type*) [CommRing R]
    [Algebra 𝒪 R] [IsNoetherianRing R] (hϖ : IsUnit ϖ) : specialFibreCycle ϖ R = 0 := by
  have hsub : Subsingleton (R ⧸ Ideal.span {algebraMap 𝒪 R ϖ}) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr (hϖ.map _))
  ext C
  exfalso
  obtain ⟨x, -⟩ := C.2.1.nonempty
  refine x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  rw [Subsingleton.elim (1 : R ⧸ Ideal.span {algebraMap 𝒪 R ϖ}) 0]
  exact x.asIdeal.zero_mem

end PrimeSpectrum
