import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# The generic point of `Spec ℤ₍₂₎`

The localisation `ℤ₍₂₎` of the integers at the prime `2` is a discrete valuation ring with field
of fractions `ℚ`. Inverting `2` in it gives `ℚ`, so the torus of rank zero `Spec ℚ[ℤ⁰]` is an
open dense subscheme of `Spec ℤ₍₂₎`: its generic point. There is no morphism from `Spec ℤ₍₂₎` to
`Spec ℚ`, since `2` is invertible in `ℚ` and not in `ℤ₍₂₎`.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SpecIntAtTwo

/-- The prime ideal `(2)` of `ℤ`. -/
abbrev twoIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

instance twoIdeal_isPrime : twoIdeal.IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero).mpr ⟨two_ne_zero,
    fun h => by rcases Int.isUnit_iff.mp h with h | h <;> omega,
    fun _ _ h => (Int.even_mul.mp (even_iff_two_dvd.mpr h)).imp even_iff_two_dvd.mp
      even_iff_two_dvd.mp⟩

/-- The localisation `ℤ₍₂₎` of the integers at the prime `2`. -/
abbrev Z2 : Type := Localization.AtPrime twoIdeal

/-- The ring `ℤ₍₂₎[1/2]`. -/
abbrev Z2half : Type := Localization.Away (algebraMap ℤ Z2 2)

/-- A non-zero integer is a power of `2` times an odd integer. -/
theorem int_eq_two_pow_mul (k : ℤ) (hk : k ≠ 0) :
    ∃ (v : ℕ) (u : ℤ), k = 2 ^ v * u ∧ u ∈ twoIdeal.primeCompl := by
  obtain ⟨v, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hk)
  refine ⟨v, k.sign * m, ?_, ?_⟩
  · calc k = k.sign * (k.natAbs : ℤ) := (Int.sign_mul_natAbs k).symm
      _ = _ := by rw [h]; push_cast; ring
  · intro hd
    change k.sign * (m : ℤ) ∈ Ideal.span {(2 : ℤ)} at hd
    rw [Ideal.mem_span_singleton] at hd
    have h2 := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hk, one_mul, Int.natAbs_natCast] at h2
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2)

/-- The map from `ℤ` to `Z2half` is the composite of the maps from `ℤ` to `Z2` and from `Z2` to
`Z2half`. -/
theorem algebraMap_int_Z2half (x : ℤ) :
    algebraMap ℤ Z2half x = algebraMap Z2 Z2half (algebraMap ℤ Z2 x) := by
  simp only [eq_intCast, map_intCast]

/-- The ring `ℤ₍₂₎[1/2]` is a field of fractions of `ℤ`. -/
instance isFractionRing_Z2half : IsFractionRing ℤ Z2half := by
  have H := IsLocalization.localization_localization_isLocalization twoIdeal.primeCompl
    (Submonoid.powers (algebraMap ℤ Z2 2)) Z2half
  refine IsLocalization.of_le (IsLocalization.localizationLocalizationSubmodule
    twoIdeal.primeCompl (Submonoid.powers (algebraMap ℤ Z2 2))) (nonZeroDivisors ℤ) ?_ ?_
  · intro x hx
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rintro rfl
    obtain ⟨⟨y, hy⟩, ⟨z, hz⟩, h⟩ :=
      IsLocalization.mem_localizationLocalizationSubmodule.mp hx
    have hinj : Function.Injective (algebraMap ℤ Z2) :=
      IsLocalization.injective Z2 twoIdeal.primeCompl_le_nonZeroDivisors
    have hy0 : y ≠ 0 := by
      obtain ⟨k, rfl⟩ := hy
      exact pow_ne_zero _ fun h2 => two_ne_zero (hinj (h2.trans (map_zero _).symm))
    have hz0 : algebraMap ℤ Z2 z ≠ 0 := fun h2 =>
      hz ((hinj (h2.trans (map_zero _).symm)) ▸ twoIdeal.zero_mem)
    rw [map_zero] at h
    exact mul_ne_zero hy0 hz0 h.symm
  · intro r hr
    obtain ⟨v, u, rfl, hu⟩ := int_eq_two_pow_mul r (nonZeroDivisors.ne_zero hr)
    rw [map_mul, map_pow]
    refine (IsUnit.pow _ ?_).mul ?_
    · rw [algebraMap_int_Z2half]
      exact IsLocalization.Away.algebraMap_isUnit _
    · rw [algebraMap_int_Z2half]
      exact (IsLocalization.map_units Z2 (⟨u, hu⟩ : twoIdeal.primeCompl)).map _

/-- The Laurent polynomials in no variable are the rational numbers. -/
def ratEquiv : ℚ ≃+* AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ) :=
  RingEquiv.ofBijective (algebraMap ℚ _) ⟨(algebraMap ℚ _).injective, fun a => by
    refine ⟨a.coeff 0, ?_⟩
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun m => ?_
    rw [Subsingleton.elim m 0, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]⟩

/-- The ring `ℤ₍₂₎[1/2]` is the ring of Laurent polynomials in no variable over `ℚ`. -/
def halfEquiv : Z2half ≃+* AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ) :=
  (IsLocalization.algEquiv (nonZeroDivisors ℤ) Z2half ℚ).toRingEquiv.trans ratEquiv

/-- The number `2` is not invertible in `ℤ₍₂₎`. -/
theorem not_isUnit_two_Z2 : ¬ IsUnit (2 : Z2) := by
  intro h
  have h' : IsUnit (algebraMap ℤ Z2 2) := by rwa [map_ofNat]
  rw [IsLocalization.AtPrime.isUnit_to_map_iff Z2 twoIdeal] at h'
  exact h' (Ideal.subset_span rfl)

/-- The number `2` is a unit in the ring of global sections of `Spec ℚ`. -/
theorem isUnit_two_specRat : IsUnit (2 : Γ(Spec (.of ℚ), ⊤)) := by
  have := (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (Scheme.ΓSpecIso (.of ℚ)).inv.hom
  rwa [map_ofNat] at this

/-- The inclusion of the generic point into `Spec ℤ₍₂₎`, with source written as the torus of
rank zero over `ℚ`. -/
def genericHom : Spec (.of (AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ))) ⟶ Spec (.of Z2) :=
  Spec.map halfEquiv.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Z2 Z2half))

instance : IsOpenImmersion genericHom := by
  unfold genericHom; infer_instance

instance : IsDominant genericHom := by
  rw [isDominant_iff]
  exact genericHom.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)

/-- There is no morphism from `Spec ℤ₍₂₎` to `Spec ℚ`. -/
theorem isEmpty_hom_specRat : IsEmpty (Spec (.of Z2) ⟶ Spec (.of ℚ)) :=
  ⟨fun f => not_isUnit_two_Z2 (by
    have := (isUnit_two_specRat.map f.appTop.hom).map (Scheme.ΓSpecIso (.of Z2)).hom.hom
    rwa [map_ofNat, map_ofNat] at this)⟩

end AlgebraicGeometry.SpecIntAtTwo
