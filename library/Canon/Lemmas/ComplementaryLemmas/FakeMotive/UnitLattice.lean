/-
The integers as the rational numbers that are integral at all primes.
-/
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.WittVector.Isocrystal

/-!
# The lattice of the unit isocrystal
-/

set_option backward.isDefEq.respectTransparency.types false

open IsDedekindDomain TensorProduct WittVector
open scoped Isocrystal

noncomputable section

namespace ComplementaryLemmas.FakeMotive

/-- A rational number that is integral at all primes other than `p` and lies in the Witt vectors is
an integer. -/
theorem exists_intCast_eq {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    {P : HeightOneSpectrum ℤ} (hP : P.asIdeal = Ideal.span {(p : ℤ)}) {a : ℚ}
    (ha : ∀ v ≠ P, ∃ y ∈ v.adicCompletionIntegers ℚ, (a.den : v.adicCompletion ℚ) * y = a.num)
    {w : WittVector p k} (hw : a.den * w = a.num) : ∃ n : ℤ, (n : ℚ) = a := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := ℤ) ℚ a fun v => ?_
  have h1 : v.valuation ℚ (algebraMap ℤ ℚ a.den) * v.valuation ℚ a =
      v.valuation ℚ (algebraMap ℤ ℚ a.num) := by
    rw [← map_mul, eq_intCast, eq_intCast, Int.cast_natCast, Rat.den_mul_eq_num]
  by_cases h : v = P
  · subst h
    have h2 : ¬p ∣ a.den := fun h => by
      have h3 := congrArg WittVector.constantCoeff hw
      rw [map_mul, map_natCast, map_intCast, (CharP.cast_eq_zero_iff k p _).2 h, zero_mul, eq_comm,
        CharP.intCast_eq_zero_iff k p, Int.natCast_dvd] at h3
      exact hp.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes a.reduced h3 h)
    have h3 : v.valuation ℚ (algebraMap ℤ ℚ a.den) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff, hP,
        Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
      exact h2
    rw [h3, one_mul] at h1
    exact h1.trans_le (v.valuation_le_one _)
  · obtain ⟨y, hy, h2⟩ := ha v h
    have h3 (r : ℤ) : Valued.v (r : v.adicCompletion ℚ) = v.valuation ℚ (algebraMap ℤ ℚ r) := by
      rw [← eq_intCast (algebraMap ℤ (v.adicCompletion ℚ))]
      exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation v r
    have h4 := congrArg Valued.v h2
    rw [map_mul, ← Int.cast_natCast, h3, h3, ← h1] at h4
    rwa [← mul_left_cancel₀ ((Valuation.ne_zero_iff _).2 ?_) h4]
    rw [eq_intCast]
    exact_mod_cast a.den_ne_zero

section Isocrystal

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]

/-- The vector `1` of the standard isocrystal. -/
def unitVector (m : ℤ) : StandardOneDimIsocrystal p k m :=
  (1 : K(p, k))

/-- The standard lattice of the unit isocrystal. -/
def unitLattice : Submodule (algebraMap (WittVector p k) K(p, k)).range.toSubsemiring
    (StandardOneDimIsocrystal p k 0) :=
  Submodule.span _ {unitVector p k 0}

variable {p k}

theorem mem_unitLattice {x : StandardOneDimIsocrystal p k 0} :
    x ∈ unitLattice p k ↔ ∃ w, algebraMap (WittVector p k) K(p, k) w = x := by
  refine Submodule.mem_span_singleton.trans ⟨?_, ?_⟩
  · rintro ⟨⟨_, w, rfl⟩, rfl⟩
    exact ⟨w, (mul_one _).symm⟩
  · rintro ⟨w, h⟩
    exact ⟨⟨_, w, rfl⟩, (mul_one (algebraMap (WittVector p k) K(p, k) w)).trans h⟩

theorem span_unitLattice : Submodule.span K(p, k)
    (unitLattice p k : Set (StandardOneDimIsocrystal p k 0)) = ⊤ :=
  top_le_iff.1 fun x _ => by
    have h : unitVector p k 0 ∈ unitLattice p k := Submodule.mem_span_singleton_self _
    have h1 := Submodule.smul_mem _ (show K(p, k) from x) (Submodule.subset_span (R := K(p, k)) h)
    rwa [show (show K(p, k) from x) • unitVector p k 0 = x from mul_one (show K(p, k) from x)] at h1

variable [IsDomain k] [CharP k p] [PerfectRing k p]

theorem frobenius_mem_unitLattice {x : StandardOneDimIsocrystal p k 0} :
    Φ(p, k) x ∈ unitLattice p k ↔ x ∈ unitLattice p k := by
  have h (w : WittVector p k) : φ(p, k) (algebraMap _ K(p, k) w) =
      algebraMap _ K(p, k) (frobeniusEquiv p k w) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ w
  rw [mem_unitLattice, mem_unitLattice, StandardOneDimIsocrystal.frobenius_apply, zpow_zero,
    one_smul]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := (frobeniusEquiv p k).surjective w
    exact ⟨w, (FractionRing.frobenius p k).injective ((h w).trans hw)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, (h w).symm⟩

end Isocrystal

/-- A form of a line over a bigger field. -/
theorem isBaseChange_toSpanSingleton (F L K Ω : Type*) [Field F] [Field L] [Algebra F L] [Field K]
    [Field Ω] [Algebra L Ω] [Algebra K Ω] :
    IsBaseChange Ω (LinearMap.toSpanSingleton K (Ω ⊗[L] (L ⊗[F] F)) (1 ⊗ₜ (1 ⊗ₜ 1))) :=
  .of_equiv (AlgebraTensorModule.rid K Ω Ω ≪≫ₗ (AlgebraTensorModule.congr (.refl Ω Ω)
    (AlgebraTensorModule.rid F L L) ≪≫ₗ AlgebraTensorModule.rid L Ω Ω).symm) fun _ => rfl

/-- A rational number that acts on a form of the line through `y` equals `y`. -/
theorem den_mul_eq_num {L K Ω : Type*} [Field L] [Algebra ℚ L] [Field K] [Field Ω] [Algebra L Ω]
    [Algebra K Ω] {q : ℚ} {y : K}
    (h : LinearMap.toSpanSingleton K (Ω ⊗[L] (L ⊗[ℚ] ℚ)) (1 ⊗ₜ (1 ⊗ₜ 1)) y =
      (q • LinearMap.id : L ⊗[ℚ] ℚ →ₗ[L] L ⊗[ℚ] ℚ).baseChange Ω
        (LinearMap.toSpanSingleton K (Ω ⊗[L] (L ⊗[ℚ] ℚ)) (1 ⊗ₜ (1 ⊗ₜ 1)) 1)) :
    q.den * y = q.num := by
  have h1 := congrArg ((AlgebraTensorModule.rid L Ω Ω).toLinearMap ∘ₗ
    (AlgebraTensorModule.rid ℚ L L).toLinearMap.baseChange Ω) h
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, one_smul] at h1
  rw [smul_tmul', LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, smul_tmul', AlgebraTensorModule.rid_tmul,
    AlgebraTensorModule.rid_tmul, AlgebraTensorModule.rid_tmul, AlgebraTensorModule.rid_tmul,
    one_smul, one_smul, one_smul, Algebra.smul_def, mul_one, Algebra.smul_def, mul_one,
    Algebra.smul_def, mul_one, eq_ratCast, map_ratCast] at h1
  have : CharZero L := algebraRat.charZero L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  refine (algebraMap K Ω).injective ?_
  rw [map_mul, map_natCast, map_intCast, h1]
  exact_mod_cast Rat.den_mul_eq_num q

end ComplementaryLemmas.FakeMotive
