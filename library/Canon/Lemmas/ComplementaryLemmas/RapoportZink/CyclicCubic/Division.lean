import Canon.Lemmas.ComplementaryLemmas.RapoportZink.CyclicCubic.Reduction
import Mathlib.Algebra.Central.Defs
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A central division algebra of degree three over the `2`-adic numbers

Over `O = ℤ_2` every nonzero element of `CyclicOrder O` is a power of `Π` times a unit. So the order
becomes a division algebra over the field of fractions, with that field as its centre, and it is a
maximal order there.
-/

open Polynomial IsLocalRing

noncomputable section

namespace ComplementaryLemmas.CyclicCubic

namespace CyclicOrder

/-- The adjugate of `x`. -/
def conj {O : Type*} [CommRing O] (x : CyclicOrder O) : CyclicOrder O :=
  ⟨rotate x.a * rotate (rotate x.a) - 2 * (rotate x.b * rotate (rotate x.c)),
    2 * (x.c * rotate (rotate x.c)) - x.b * rotate (rotate x.a),
    x.b * rotate x.b - x.c * rotate x.a⟩

/-- The product of an element with its adjugate is its reduced norm. -/
theorem mul_conj {O : Type*} [CommRing O] (x : CyclicOrder O) : x * conj x =
    ofCubic (x.a * (rotate x.a * rotate (rotate x.a)) + 2 * (x.b * rotate x.b *
      rotate (rotate x.b) + 2 * (x.c * rotate x.c * rotate (rotate x.c)) -
        x.a * rotate x.b * rotate (rotate x.c) - rotate x.a * rotate (rotate x.b) * x.c -
          rotate (rotate x.a) * x.b * rotate x.c)) := by
  refine CyclicOrder.ext ?_ ?_ ?_ <;>
    simp only [conj, mul_a, mul_b, mul_c, ofCubic_a, ofCubic_b, ofCubic_c, map_sub, map_mul,
      map_ofNat, rotate_rotate_rotate] <;> ring

theorem isUnit_of_reduction_ne_zero {x : CyclicOrder ℤ_[2]} (h : reduction x.a ≠ 0) : IsUnit x := by
  have key {x : CyclicOrder ℤ_[2]} (h : reduction x.a ≠ 0) : ∃ y, x * y = 1 := by
    have h' := mul_conj x
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 (CyclicCubic.isUnit_of_reduction_ne_zero
      (x := (x * conj x).a) (by
        rw [h', ofCubic_a, map_add, reduction_two_mul, add_zero, map_mul, map_mul]
        rw [reduction_rotate (rotate x.a), reduction_rotate]
        exact mul_ne_zero h (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ (pow_ne_zero _ h)))))
    refine ⟨conj x * ofCubic v, ?_⟩
    rw [h', ofCubic_a] at hv
    rw [← mul_assoc, h', ← map_mul, hv, map_one]
  obtain ⟨y, hy⟩ := key h
  obtain ⟨z, hz⟩ := key (x := y) fun h0 => by
    have := congrArg (fun w : CyclicOrder ℤ_[2] => reduction w.a) hy
    simp only [mul_a, one_a, map_add, reduction_two_mul, add_zero, map_one] at this
    rw [map_mul, h0, mul_zero] at this
    exact zero_ne_one this
  exact isUnit_iff_exists.2 ⟨y, hy, left_inv_eq_right_inv hy hz ▸ hz⟩

theorem uniformizer_dvd {x : CyclicOrder ℤ_[2]} (h : reduction x.a = 0) :
    uniformizer ℤ_[2] ∣ x := by
  obtain ⟨y, hy⟩ := dvd_of_reduction_eq_zero h
  refine ⟨⟨rotate (rotate x.b), rotate (rotate x.c), rotate (rotate y)⟩,
    CyclicOrder.ext ?_ ?_ ?_⟩ <;>
    simp only [mul_a, mul_b, mul_c, uniformizer_a, uniformizer_b, uniformizer_c,
      rotate_rotate_rotate, hy] <;> ring

theorem exists_not_dvd {x : CyclicOrder ℤ_[2]} (hx : x ≠ 0) : ∃ n, ¬ uniformizer ℤ_[2] ^ n ∣ x := by
  by_contra! h
  refine hx ((Submodule.mem_bot ℤ_[2]).1 ?_)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := CyclicOrder ℤ_[2]) (maximalIdeal ℤ_[2])
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top, Submodule.mem_iInf]
  intro n
  obtain ⟨y, hy⟩ := h (3 * n)
  have h2 : uniformizer ℤ_[2] ^ (3 * n) * y = ((2 : ℤ_[2]) ^ n) • y := by
    rw [pow_mul, uniformizer_pow_three, Algebra.smul_def, map_pow, map_ofNat]
  rw [hy, h2]
  refine Submodule.smul_mem_smul (Ideal.pow_mem_pow ?_ n) trivial
  rw [PadicInt.maximalIdeal_eq_span_p, Nat.cast_ofNat]
  exact Ideal.mem_span_singleton_self 2

/-- Every nonzero element is a power of `Π` times a unit. -/
theorem exists_eq_uniformizer_pow_mul {x : CyclicOrder ℤ_[2]} (hx : x ≠ 0) :
    ∃ n u, IsUnit u ∧ x = uniformizer ℤ_[2] ^ n * u := by
  obtain ⟨n, hn⟩ := exists_not_dvd hx
  clear hx
  induction n generalizing x with
  | zero => exact absurd (pow_zero (uniformizer ℤ_[2]) ▸ one_dvd x) hn
  | succ n ih =>
    by_cases h : reduction x.a = 0
    · obtain ⟨y, rfl⟩ := uniformizer_dvd h
      obtain ⟨m, u, hu, rfl⟩ := ih (x := y) fun hy => hn (pow_succ' (uniformizer ℤ_[2]) n ▸
        mul_dvd_mul_left _ hy)
      exact ⟨m + 1, u, hu, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨0, x, isUnit_of_reduction_ne_zero h, by rw [pow_zero, one_mul]⟩

end CyclicOrder

/-- The sum of the conjugates of an element of `O[θ]` lies in `O`. -/
theorem exists_add_rotate {O : Type*} [CommRing O] [Nontrivial O] (z : CubicRing O) :
    ∃ r : O, z + rotate z + rotate (rotate z) = algebraMap O _ r := by
  obtain ⟨p, q, r, rfl⟩ := exists_eq_quadratic z
  refine ⟨5 * p - q + 3 * r, ?_⟩
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, rotate_theta, AlgHom.commutes]
  linear_combination (algebraMap O (CubicRing O) p * (theta O ^ 5 - theta O ^ 4 - 5 * theta O ^ 3 +
    4 * theta O ^ 2 + 6 * theta O - 3) + algebraMap O (CubicRing O) q * (theta O - 1)) *
      theta_eq (O := O)

section Center

variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O]

theorem eq_zero_of_mul_rotate {x : CubicRing O} (h : x * rotate (theta O) = theta O * x) :
    x = 0 := by
  rw [rotate_theta] at h
  have h7 : (7 : O) • x = 0 := by
    rw [Algebra.smul_def, map_ofNat]
    linear_combination (2 * theta O ^ 2 - theta O - 6) * h -
      (2 * theta O - 5) * x * theta_eq (O := O)
  exact (smul_eq_zero.1 h7).resolve_left (by norm_num)

/-- If an element of the order commutes with `θ` and `Π`, then three times it lies in `O`. -/
theorem CyclicOrder.exists_smul_eq_algebraMap {x : CyclicOrder O}
    (h : x * ofCubic (theta O) = ofCubic (theta O) * x)
    (h' : x * uniformizer O = uniformizer O * x) :
    ∃ r : O, (3 : O) • x = algebraMap O _ r := by
  have ha := congrArg CyclicOrder.b h'
  have hb := congrArg CyclicOrder.b h
  have hc := congrArg (rotate ∘ CyclicOrder.c) h
  simp only [mul_b, mul_c, ofCubic_a, ofCubic_b, ofCubic_c, uniformizer_a, uniformizer_b,
    uniformizer_c, map_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
    Function.comp_apply, map_mul, rotate_rotate_rotate] at ha hb hc
  obtain ⟨r, hr⟩ := exists_add_rotate x.a
  have hc' : x.c = 0 := by
    rw [← rotate_rotate_rotate x.c, eq_zero_of_mul_rotate (x := rotate x.c) (by
      rw [mul_comm, ← hc, mul_comm]), map_zero, map_zero]
  refine ⟨r, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  refine CyclicOrder.ext ?_ ?_ ?_
  · rw [smul_a, smul_a, one_a, ← Algebra.algebraMap_eq_smul_one, ← hr, ← ha, ← ha, Algebra.smul_def,
      map_ofNat]
    ring
  · rw [smul_b, smul_b, one_b, eq_zero_of_mul_rotate hb, smul_zero, smul_zero]
  · rw [smul_c, smul_c, one_c, hc', smul_zero, smul_zero]

end Center

section Division

open TensorProduct nonZeroDivisors Algebra.TensorProduct

variable {K : Type*} [Field K] [Algebra ℤ_[2] K] [IsFractionRing ℤ_[2] K]

theorem exists_smul_eq_includeRight (d : K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]) :
    ∃ (s : ℤ_[2]) (x : CyclicOrder ℤ_[2]), s ≠ 0 ∧ s • d = includeRight (R := ℤ_[2]) x := by
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj ℤ_[2]⁰
    (TensorProduct.mk ℤ_[2] K (CyclicOrder ℤ_[2]) 1) d
  exact ⟨s, x, nonZeroDivisors.ne_zero s.2, hs⟩

theorem exists_eq_smul_includeRight (d : K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]) :
    ∃ (c : K) (x : CyclicOrder ℤ_[2]), c ≠ 0 ∧ d = c • includeRight (R := ℤ_[2]) x := by
  obtain ⟨s, x, hs, h⟩ := exists_smul_eq_includeRight d
  have hs' : algebraMap ℤ_[2] K s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] K)).2 hs
  exact ⟨_, x, inv_ne_zero hs', by rw [eq_inv_smul_iff₀ hs', algebraMap_smul, h]⟩

variable (K) in
theorem isUnit_includeRight_uniformizer : IsUnit (includeRight (R := ℤ_[2])
    (CyclicOrder.uniformizer ℤ_[2]) : K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]) := by
  have : CharZero K := IsFractionRing.charZero_of_isFractionRing ℤ_[2]
  rw [← isUnit_pow_iff three_ne_zero, ← map_pow, CyclicOrder.uniformizer_pow_three, map_ofNat,
    ← map_ofNat (algebraMap K (K ⊗[ℤ_[2]] CyclicOrder ℤ_[2])) 2]
  exact (isUnit_iff_ne_zero.2 two_ne_zero).map _

/-- Over the fraction field the order becomes a division algebra. -/
theorem isUnit_of_ne_zero {d : K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]} (hd : d ≠ 0) : IsUnit d := by
  obtain ⟨c, x, hc, rfl⟩ := exists_eq_smul_includeRight d
  have hx : x ≠ 0 := fun hx => hd (by rw [hx, map_zero, smul_zero])
  obtain ⟨n, u, hu, rfl⟩ := CyclicOrder.exists_eq_uniformizer_pow_mul hx
  rw [Algebra.smul_def, map_mul, map_pow]
  exact ((isUnit_iff_ne_zero.2 hc).map _).mul
    (((isUnit_includeRight_uniformizer K).pow n).mul (hu.map _))

instance : Nontrivial (K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]) :=
  have : Nontrivial (CyclicOrder ℤ_[2]) := ⟨0, 1, fun h => zero_ne_one (congrArg CyclicOrder.a h)⟩
  (includeRight_injective (A := K) (IsFractionRing.injective ℤ_[2] K)).nontrivial

/-- The centre of the division algebra is the fraction field. -/
instance : Algebra.IsCentral K (K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]) where
  out d hd := by
    obtain ⟨c, x, hc, rfl⟩ := exists_eq_smul_includeRight d
    have h (y : CyclicOrder ℤ_[2]) : x * y = y * x :=
      includeRight_injective (A := K) (IsFractionRing.injective ℤ_[2] K) (by
        have h := Subalgebra.mem_center_iff.1 hd (includeRight y)
        rw [mul_smul_comm, smul_mul_assoc] at h
        rw [map_mul, map_mul]
        exact (smul_right_injective _ hc h).symm)
    obtain ⟨r, hr⟩ := CyclicOrder.exists_smul_eq_algebraMap (h _) (h _)
    have : CharZero K := IsFractionRing.charZero_of_isFractionRing ℤ_[2]
    refine Subalgebra.smul_mem _ ?_ c
    have h3 : (3 : K) • includeRight (R := ℤ_[2]) (A := K) x =
        algebraMap K _ (algebraMap ℤ_[2] K r) := by
      rw [← IsScalarTower.algebraMap_apply ℤ_[2] K,
        ← AlgHom.commutes (includeRight (R := ℤ_[2]) (A := K)),
        ← hr, map_smul, ← map_ofNat (algebraMap ℤ_[2] K) 3, algebraMap_smul]
    rw [(eq_inv_smul_iff₀ (OfNat.ofNat_ne_zero (R := K) 3)).2 h3]
    exact Subalgebra.smul_mem _ (Subalgebra.algebraMap_mem _ _) _

theorem algebraMap_inv_two_notMem {O' : Subalgebra ℤ_[2] (K ⊗[ℤ_[2]] CyclicOrder ℤ_[2])}
    (h : (Subalgebra.toSubmodule O').FG) : algebraMap K _ 2⁻¹ ∉ O' := by
  intro h2
  have : CharZero K := IsFractionRing.charZero_of_isFractionRing ℤ_[2]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff
    (algebraMap K (K ⊗[ℤ_[2]] CyclicOrder ℤ_[2])).injective).1 (IsIntegral.of_mem_of_fg O' h _ h2))
  have h1 : 2 * y = 1 := IsFractionRing.injective ℤ_[2] K (by
    rw [map_mul, hy, map_ofNat, map_one, mul_inv_cancel₀ two_ne_zero])
  exact (PadicInt.irreducible_p (p := 2)).not_isUnit (by
    rw [Nat.cast_ofNat]
    exact .of_mul_eq_one _ h1)

/-- An element of an order lies in the given one if its product with `Π` does. -/
theorem mem_range_of_uniformizer_mul_mem {O' : Subalgebra ℤ_[2] (K ⊗[ℤ_[2]] CyclicOrder ℤ_[2])}
    (hO : (includeRight : CyclicOrder ℤ_[2] →ₐ[ℤ_[2]] K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]).range ≤ O')
    (h : (Subalgebra.toSubmodule O').FG) {d : K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]} (hd : d ∈ O')
    (hd' : includeRight (CyclicOrder.uniformizer ℤ_[2]) * d ∈
      (includeRight : CyclicOrder ℤ_[2] →ₐ[ℤ_[2]] K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]).range) :
    d ∈ (includeRight : CyclicOrder ℤ_[2] →ₐ[ℤ_[2]] K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]).range := by
  obtain ⟨x, hx⟩ := hd'
  by_cases hr : reduction x.a = 0
  · obtain ⟨y, rfl⟩ := CyclicOrder.uniformizer_dvd hr
    refine ⟨y, (isUnit_includeRight_uniformizer K).mul_right_injective ?_⟩
    exact (map_mul _ _ _).symm.trans hx
  · obtain ⟨y, hy⟩ := (CyclicOrder.isUnit_of_reduction_ne_zero hr).exists_right_inv
    have hw : includeRight (CyclicOrder.uniformizer ℤ_[2]) * (d * includeRight y) = 1 := by
      rw [← mul_assoc, ← hx]
      exact (map_mul (includeRight (R := ℤ_[2]) (A := K)) _ _).symm.trans (by rw [hy, map_one])
    have h3 := pow_mul_pow_eq_one 3 hw
    have : CharZero K := IsFractionRing.charZero_of_isFractionRing ℤ_[2]
    rw [← map_pow, CyclicOrder.uniformizer_pow_three, map_ofNat,
      ← map_ofNat (algebraMap K (K ⊗[ℤ_[2]] CyclicOrder ℤ_[2])) 2, ← Algebra.smul_def,
      ← eq_inv_smul_iff₀ two_ne_zero, ← Algebra.algebraMap_eq_smul_one] at h3
    exact absurd (h3 ▸ pow_mem (mul_mem hd (hO ⟨y, rfl⟩)) 3) (algebraMap_inv_two_notMem h)

/-- The order is a maximal order of the division algebra. -/
theorem eq_range_of_le {O' : Subalgebra ℤ_[2] (K ⊗[ℤ_[2]] CyclicOrder ℤ_[2])}
    (hO : (includeRight : CyclicOrder ℤ_[2] →ₐ[ℤ_[2]] K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]).range ≤ O')
    (h : (Subalgebra.toSubmodule O').FG) :
    O' = (includeRight : CyclicOrder ℤ_[2] →ₐ[ℤ_[2]] K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]).range := by
  refine le_antisymm (fun d hd => ?_) hO
  have key (n : ℕ) {d : K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]} (hd : d ∈ O')
      (hd' : includeRight (CyclicOrder.uniformizer ℤ_[2]) ^ n * d ∈
        (includeRight : CyclicOrder ℤ_[2] →ₐ[ℤ_[2]] K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]).range) :
      d ∈ (includeRight : CyclicOrder ℤ_[2] →ₐ[ℤ_[2]] K ⊗[ℤ_[2]] CyclicOrder ℤ_[2]).range := by
    induction n generalizing d with
    | zero => rwa [pow_zero, one_mul] at hd'
    | succ n ih =>
      rw [pow_succ, mul_assoc] at hd'
      exact mem_range_of_uniformizer_mul_mem hO h hd (ih (mul_mem (hO ⟨_, rfl⟩) hd) hd')
  obtain ⟨s, x, hs, hx⟩ := exists_smul_eq_includeRight d
  refine key (3 * s.valuation) hd ⟨(PadicInt.unitCoeff hs)⁻¹.val • x, ?_⟩
  have h2 : (PadicInt.unitCoeff hs)⁻¹.val * s = 2 ^ s.valuation := by
    rw [Units.inv_mul_eq_iff_eq_mul]
    exact_mod_cast PadicInt.unitCoeff_spec hs
  rw [pow_mul, ← map_pow, CyclicOrder.uniformizer_pow_three, map_ofNat]
  refine (map_smul (includeRight (R := ℤ_[2]) (A := K)) _ x).trans ?_
  rw [← hx, smul_smul, h2, Algebra.smul_def, map_pow, map_ofNat]

end Division

end ComplementaryLemmas.CyclicCubic
