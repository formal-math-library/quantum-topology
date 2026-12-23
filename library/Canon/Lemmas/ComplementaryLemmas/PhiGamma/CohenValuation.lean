import Canon.Lemmas.ComplementaryLemmas.PhiGamma.WeakTopology
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The Cohen ring of the cyclotomic tower is a discrete valuation ring

The `p`-adic completion `A` of `ℤ_p⟦X⟧[1/X]` is a discrete valuation ring with uniformiser `p`.  It
contains `ℤ_p⟦X⟧`, and its weak topology is Hausdorff.
-/

namespace ComplementaryLemmas.PhiGamma.CohenRing

open PowerSeries Topology

variable {p : ℕ} [Fact p.Prime]

/-- A power series which is a multiple of `p ^ n` in the Cohen ring has coefficients divisible by
`p ^ n`. -/
theorem pow_dvd_coeff {n : ℕ} {f : ℤ_[p]⟦X⟧} (h : (p : CohenRing p) ^ n ∣ ofPowerSeries p f)
    (m : ℕ) : (p : ℤ_[p]) ^ n ∣ coeff m f := by
  obtain ⟨y, hy⟩ := h
  have h₁ := evalₐ_algebraMap_add (p : LaurentSeries ℤ_[p]) (le_refl n) 0 y
  have h₂ := evalₐ_algebraMap_add (p : LaurentSeries ℤ_[p]) (le_refl n)
    (algebraMap ℤ_[p]⟦X⟧ (LaurentSeries ℤ_[p]) f) 0
  have h₃ : Ideal.Quotient.mk (Ideal.span {(p : LaurentSeries ℤ_[p])} ^ n)
      (algebraMap ℤ_[p]⟦X⟧ (LaurentSeries ℤ_[p]) f) = 0 := by
    refine h₂.symm.trans (Eq.trans (congrArg _ ?_) (h₁.trans (map_zero _)))
    rw [mul_zero, add_zero, map_zero, zero_add, map_natCast]
    exact hy
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h₃
  obtain ⟨l, hl⟩ := h₃
  refine ⟨l.coeff m, ?_⟩
  have hc := congrArg (fun l : LaurentSeries ℤ_[p] => l.coeff m) hl
  rw [← Nat.cast_pow, ← nsmul_eq_mul] at hc ⊢
  exact (HahnSeries.ofPowerSeries_apply_coeff f m).symm.trans (hc.trans (HahnSeries.coeff_smul ..))

theorem pow_dvd_ofPowerSeries {n : ℕ} {f : ℤ_[p]⟦X⟧} (h : ∀ m, (p : ℤ_[p]) ^ n ∣ coeff m f) :
    (p : CohenRing p) ^ n ∣ ofPowerSeries p f := by
  choose c hc using h
  refine ⟨ofPowerSeries p (mk c), ?_⟩
  rw [← map_natCast (ofPowerSeries p), ← map_pow, ← map_mul, ← map_natCast (C (R := ℤ_[p])),
    ← map_pow]
  congr 1
  ext m
  rw [coeff_C_mul, coeff_mk, hc]

/-- The power series are a subring of the Cohen ring. -/
theorem ofPowerSeries_injective : Function.Injective (ofPowerSeries p) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext m
  have : IsHausdorff (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  refine eq_of_forall_sub_mem (b := (p : ℤ_[p])) fun n => ?_
  rw [map_zero, sub_zero]
  exact pow_dvd_coeff (hf ▸ dvd_zero _) m

/-- An element which is not a multiple of `p` is a unit. -/
theorem isUnit_or_dvd (x : CohenRing p) : IsUnit x ∨ (p : CohenRing p) ∣ x := by
  obtain ⟨k, f, y, h⟩ := exists_X_pow_mul_eq p 1 x
  rw [pow_one] at h
  by_cases hf : ∃ n, IsUnit (coeff n f)
  · obtain ⟨u, hu⟩ := isUnit_ofPowerSeries hf
    refine .inl (isUnit_of_mul_isUnit_right (x := ofPowerSeries p X ^ k) ?_)
    have h₁ : ofPowerSeries p X ^ k * x = u * (1 + p * (↑u⁻¹ * y)) := by
      rw [h, ← hu, mul_add, mul_one, mul_left_comm, ← mul_assoc (u : CohenRing p), Units.mul_inv,
        one_mul]
    rw [h₁]
    exact u.isUnit.mul (isUnit_one_add _)
  · right
    have hp := pow_dvd_ofPowerSeries (n := 1) (f := f) fun n => by
      have h := not_exists.1 hf n
      rwa [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd, ← pow_one (p : ℤ_[p])] at h
    rw [pow_one] at hp
    exact (((isUnit_ofPowerSeries_X p).pow k).dvd_mul_left).1 (h ▸ hp.add (dvd_mul_right _ _))

theorem pow_prime_ne_zero (n : ℕ) : (p : CohenRing p) ^ n ≠ 0 := by
  rw [← map_natCast (ofPowerSeries p), ← map_natCast (C (R := ℤ_[p])), ← map_pow, ← map_pow,
    ne_eq, map_eq_zero_iff _ ofPowerSeries_injective, map_eq_zero_iff _ C_injective]
  exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- Every element other than zero is a unit times a power of `p`. -/
theorem exists_eq_pow_mul {x : CohenRing p} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : (CohenRing p)ˣ), (p : CohenRing p) ^ n * u = x := by
  classical
  have h : ∃ n, ¬ (p : CohenRing p) ^ n ∣ x := by
    by_contra! h
    exact hx (eq_of_forall_sub_mem (b := (p : CohenRing p)) fun n => by rw [sub_zero]; exact h n)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
    Nat.find_spec h (by rw [h0, pow_zero]; exact one_dvd x)
  obtain ⟨y, rfl⟩ := not_not.1 (Nat.find_min h (m := n) (by omega))
  obtain ⟨u, rfl⟩ | ⟨z, rfl⟩ := isUnit_or_dvd y
  · exact ⟨n, u, rfl⟩
  · exact absurd ⟨z, by rw [hn, pow_succ, mul_assoc]⟩ (Nat.find_spec h)

instance : Nontrivial (CohenRing p) :=
  ofPowerSeries_injective.nontrivial

instance : IsDomain (CohenRing p) := by
  have : NoZeroDivisors (CohenRing p) := ⟨fun {x y} h => by
    by_contra! hxy
    obtain ⟨m, u, rfl⟩ := exists_eq_pow_mul hxy.1
    obtain ⟨n, v, rfl⟩ := exists_eq_pow_mul hxy.2
    rw [mul_mul_mul_comm, ← pow_add] at h
    exact pow_prime_ne_zero (m + n) ((u.isUnit.mul v.isUnit).mul_left_eq_zero.1 h)⟩
  exact NoZeroDivisors.to_isDomain _

theorem prime_not_isUnit : ¬ IsUnit (p : CohenRing p) := fun h => by
  have h₁ := pow_dvd_coeff (n := 1) (f := 1) (by rw [pow_one]; exact h.dvd) 0
  rw [pow_one, coeff_zero_one] at h₁
  exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one h₁)

theorem irreducible_prime : Irreducible (p : CohenRing p) where
  not_isUnit := prime_not_isUnit
  isUnit_or_isUnit {x y} h := by
    by_contra! hxy
    obtain ⟨z, rfl⟩ := (isUnit_or_dvd x).resolve_left hxy.1
    rw [mul_assoc] at h
    have hp := pow_prime_ne_zero (p := p) 1
    rw [pow_one] at hp
    exact hxy.2 (isUnit_of_mul_isUnit_right (x := z) (mul_left_cancel₀ hp
      (h.symm.trans (mul_one _).symm) ▸ isUnit_one))

/-- The Cohen ring is a discrete valuation ring with uniformiser `p`. -/
instance : IsDiscreteValuationRing (CohenRing p) :=
  .ofHasUnitMulPowIrreducibleFactorization ⟨p, irreducible_prime, fun hx =>
    let ⟨n, u, h⟩ := exists_eq_pow_mul hx
    ⟨n, u, h⟩⟩

/-- The weak topology is Hausdorff. -/
instance : T2Space (CohenRing p) := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => ?_
  by_contra! h
  have hx' (i : ℕ × ℕ) : x ∈ weakSubgroup p i :=
    h _ ((ringSubgroupsBasis p).hasBasis_nhds_zero.mem_of_mem trivial)
  refine hx (eq_of_forall_sub_mem (b := (p : CohenRing p)) fun n => ?_)
  obtain ⟨k, f, y, hf⟩ := exists_X_pow_mul_eq p n x
  have hp := pow_dvd_ofPowerSeries (n := n) (f := f) fun m => by
    obtain ⟨g, w, hg⟩ := hx' (n, m + 1)
    have hd := pow_dvd_coeff (n := n) (f := f - X ^ (k + (m + 1)) * g)
      ⟨ofPowerSeries p X ^ k * w - y, by
        have h₁ := congrArg (ofPowerSeries p X ^ k * ·) hg
        simp only [hf, mul_add, map_mul, map_pow] at h₁
        simp only [map_sub, map_mul, map_pow, pow_add] at h₁ ⊢
        linear_combination h₁⟩ m
    rwa [map_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero] at hd
  rw [sub_zero]
  exact (((isUnit_ofPowerSeries_X p).pow k).dvd_mul_left).1 (hf ▸ hp.add (dvd_mul_right _ _))

end ComplementaryLemmas.PhiGamma.CohenRing
