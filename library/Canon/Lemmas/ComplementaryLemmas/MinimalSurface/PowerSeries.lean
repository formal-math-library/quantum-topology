import Canon.Lemmas.RingTheory.RegularLocal.Localization
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Power series in two variables

The ring of power series in two variables over a field is a regular local ring of dimension two. Its
elements with constant coefficient one have roots of arbitrarily high degree, and so lie in every
factorial ring with the same fraction field.
-/

universe u

open MvPowerSeries

namespace ComplementaryLemmas.MinimalSurface

/-- An element of the fraction field of a factorial ring is in the ring if it has roots of arbitrarily
high degree. -/
theorem exists_algebraMap_eq_of_forall_pow {A K : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] {u : K}
    (h : ∀ n : ℕ, ∃ m > n, ∃ w : K, w ^ m = u) : ∃ a, algebraMap A K a = u := by
  obtain ⟨a, b, hab, rfl⟩ := IsFractionRing.exists_reduced_fraction A u
  by_cases hb : IsUnit (b : A)
  · obtain ⟨c, hc⟩ := hb
    refine ⟨a * ↑c⁻¹, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← hc, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
  exfalso
  have hb0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨p, hp, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hb hb0
  have hp := hp.prime
  obtain ⟨m, hm, w, hw⟩ := h (multiplicity p b)
  obtain ⟨c, d, hcd, rfl⟩ := IsFractionRing.exists_reduced_fraction A w
  have key : c ^ m * b = a * d ^ m := by
    apply IsFractionRing.injective A K
    rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_iff_eq] at hw
    simpa [mul_comm] using hw
  have hpa : ¬ p ∣ a := fun h => hp.not_isUnit (hab h hpb)
  have hpd : p ∣ (d : A) := hp.dvd_of_dvd_pow
    ((hp.dvd_or_dvd (key ▸ hpb.mul_left _ : p ∣ a * (d : A) ^ m)).resolve_left hpa)
  have hpc : ¬ p ∣ c := fun h => hp.not_isUnit (hcd h hpd)
  have : p ^ m ∣ (b : A) := (hp.pow_dvd_of_dvd_mul_left m (fun h => hpc (hp.dvd_of_dvd_pow h))
    (key ▸ (pow_dvd_pow_of_dvd hpd m).mul_left a))
  exact hm.not_ge ((FiniteMultiplicity.of_prime_left hp hb0).le_multiplicity_of_pow_dvd this)

variable (k : Type u) [Field k]

variable {k} in
/-- A power series without constant coefficient is in the ideal of the variables. -/
theorem mem_span_range_X {f : MvPowerSeries (Fin 2) k} (h : constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (X : Fin 2 → MvPowerSeries (Fin 2) k)) := by
  let g : MvPowerSeries (Fin 2) k := fun n => if n 0 = 0 then coeff (.single 1 1 + n) f else 0
  have hX (i : Fin 2) : X i ∈ Ideal.span (Set.range (X : Fin 2 → MvPowerSeries (Fin 2) k)) :=
    Ideal.subset_span ⟨i, rfl⟩
  suffices H : X 0 ∣ f - X 1 * g by
    rw [← sub_add_cancel f (X 1 * g)]
    exact add_mem (Ideal.mem_of_dvd _ H (hX 0)) (Ideal.mul_mem_right _ _ (hX 1))
  refine X_dvd_iff.2 fun m hm => ?_
  by_cases h1 : m 1 = 0
  · obtain rfl : m = 0 := by
      ext i
      fin_cases i
      exacts [hm, h1]
    simp [h]
  · obtain ⟨n, rfl⟩ : ∃ n, m = .single 1 1 + n :=
      ⟨m - .single 1 1, (add_tsub_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h1))).symm⟩
    rw [map_sub, X_def, coeff_add_monomial_mul, one_mul, sub_eq_zero]
    have h0 : n 0 = 0 := by simpa using hm
    exact (if_pos (c := n 0 = 0) h0).symm

variable {k} in
/-- A power series with constant coefficient one has roots of every degree prime to the
characteristic. -/
theorem exists_pow_eq {f : MvPowerSeries (Fin 2) k} (h : constantCoeff f = 1) {m : ℕ}
    (hm : (m : k) ≠ 0) : ∃ w, w ^ m = f := by
  have hu : IsUnit (m : MvPowerSeries (Fin 2) k) := by
    rw [← map_natCast (C (σ := Fin 2) (R := k))]
    exact (IsUnit.mk0 _ hm).map _
  have hu := hu.map (Ideal.Quotient.mk (Ideal.span (Set.range X)))
  obtain ⟨w, hw, -⟩ := HenselianRing.is_henselian (I := Ideal.span (Set.range X))
    (Polynomial.X ^ m - Polynomial.C f) (Polynomial.monic_X_pow_sub_C f (by aesop)) 1
    (mem_span_range_X (by simp [h])) (by simpa [Polynomial.derivative_X_pow] using hu)
  exact ⟨w, by simpa [sub_eq_zero] using hw⟩

/-- The ring of power series in two variables over a field has dimension at least two. -/
theorem two_le_ringKrullDim : 2 ≤ ringKrullDim (MvPowerSeries (Fin 2) k) := by
  rw [ringKrullDim_eq_of_ringEquiv (finSuccEquiv k 1).toRingEquiv]
  refine le_trans ?_ ringKrullDim_succ_le_ringKrullDim_powerseries
  rw [ringKrullDim_eq_of_ringEquiv (finSuccEquiv k 0).toRingEquiv]
  refine le_trans ?_ (add_le_add_left ringKrullDim_succ_le_ringKrullDim_powerseries 1)
  rw [ringKrullDim_eq_of_ringEquiv (isEmptyEquiv (Fin 0) k).toRingEquiv,
    ringKrullDim_eq_zero_of_field]
  rfl

/-- The variables generate the maximal ideal. -/
theorem maximalIdeal_eq : IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) =
    Ideal.span (Set.range X) := by
  have h0 (f : MvPowerSeries (Fin 2) k) : f ∈ IsLocalRing.maximalIdeal _ ↔ constantCoeff f = 0 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      not_not]
  refine le_antisymm (fun f hf => mem_span_range_X ((h0 f).1 hf)) (Ideal.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact (h0 _).2 (constantCoeff_X i)

/-- The maximal ideal has two generators. -/
theorem spanFinrank_maximalIdeal_le :
    (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k)).spanFinrank ≤ 2 := by
  have h : Set.range (X : Fin 2 → MvPowerSeries (Fin 2) k) = {X 0, X 1} := by
    ext f
    simp [Fin.exists_fin_two, eq_comm]
  rw [maximalIdeal_eq, h]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
    ((Set.ncard_insert_le _ _).trans (by simp))

instance isRegularLocalRing : IsRegularLocalRing (MvPowerSeries (Fin 2) k) :=
  .of_spanFinrank_maximalIdeal_le _
    (le_trans (by exact_mod_cast spanFinrank_maximalIdeal_le k) (two_le_ringKrullDim k))

/-- The ring of power series in two variables over a field has dimension two. -/
theorem ringKrullDim_powerSeries : ringKrullDim (MvPowerSeries (Fin 2) k) = 2 :=
  le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans
    (by exact_mod_cast spanFinrank_maximalIdeal_le k)) (two_le_ringKrullDim k)

end ComplementaryLemmas.MinimalSurface
