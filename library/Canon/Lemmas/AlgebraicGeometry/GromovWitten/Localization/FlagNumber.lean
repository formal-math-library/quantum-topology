/-
The numbers of the vertices of torus localisation.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Dimension
import Mathlib.Data.Fintype.BigOperators

/-!
# The numbers of the vertices of torus localisation

The factor of a vertex of a localisation graph is a sum of triple Hodge integrals.  Here is the same
sum over the numbers of the recursions of Witten, Kontsevich and Mumford.  It is symmetric in the
flags, and homogeneous of degree the number of flags in the weights and the flag parameters together.

## Main definitions

* `GromovWitten.flagNumber`: the sum, as a function of the flag parameters.

## Main results

* `GromovWitten.flagNumber_comp_equiv`: symmetry.
* `GromovWitten.flagNumber_smul`: homogeneity.
-/

noncomputable section

open Finset

namespace GromovWitten

/-! ### The three dual Hodge polynomials -/

section Ring

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The integral against three dual Hodge polynomials is a sum over triples of Chern classes. -/
theorem hodgeNumber_prod_dualHodgePolynomial_eq_sum (g : ℕ) (d : Multiset ℕ) (w : Fin 3 → R) :
    hodgeNumber g d (∏ i, dualHodgePolynomial g (w i)) =
      ∑ i ∈ range (g + 1), ∑ j ∈ range (g + 1), ∑ k ∈ range (g + 1),
        (-1) ^ (i + j + k) * (w 0 ^ (g - i) * w 1 ^ (g - j) * w 2 ^ (g - k)) *
          hodgeNumber g d (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) := by
  rw [Fin.prod_univ_three]
  simp only [dualHodgePolynomial, sum_mul, mul_sum, hodgeNumber_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine (sum_congr rfl fun i _ => sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [← hodgeNumber_C_mul]
  congr 1
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- The number of a product of three Chern classes off the dimension. -/
theorem hodgeNumber_X_mul_X_mul_X_eq_zero (g : ℕ) (d : Multiset ℕ) {i j k : ℕ}
    (h : d.sum + (i + j + k) + 3 ≠ 3 * g + d.card) :
    hodgeNumber g d (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k : MvPolynomial ℕ R) =
      0 :=
  hodgeNumber_eq_zero g d (((MvPolynomial.isWeightedHomogeneous_X R id i).mul
    (MvPolynomial.isWeightedHomogeneous_X R id j)).mul
      (MvPolynomial.isWeightedHomogeneous_X R id k)) h

/-- Above the dimension the integral against three dual Hodge polynomials vanishes. -/
theorem hodgeNumber_prod_dualHodgePolynomial_eq_zero (g : ℕ) (d : Multiset ℕ) (w : Fin 3 → R)
    (h : 3 * g + d.card < d.sum + 3) :
    hodgeNumber g d (∏ i, dualHodgePolynomial g (w i)) = 0 := by
  rw [hodgeNumber_prod_dualHodgePolynomial_eq_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  rw [hodgeNumber_X_mul_X_mul_X_eq_zero g d (by omega), mul_zero]

/-- **The integral against three dual Hodge polynomials is homogeneous** in the weights, of
degree `∑ d + 3 - n`. -/
theorem hodgeNumber_prod_dualHodgePolynomial_mul (g : ℕ) (d : Multiset ℕ) (w : Fin 3 → R)
    (c : R) :
    c ^ d.card * hodgeNumber g d (∏ i, dualHodgePolynomial g (c * w i)) =
      c ^ (d.sum + 3) * hodgeNumber g d (∏ i, dualHodgePolynomial g (w i)) := by
  simp only [hodgeNumber_prod_dualHodgePolynomial_eq_sum, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [mem_range] at hi hj hk
  by_cases hdim : d.sum + (i + j + k) + 3 = 3 * g + d.card
  · have e : d.sum + 3 = (g - i) + (g - j) + (g - k) + d.card := by omega
    simp only [e, mul_pow, pow_add]
    ring
  · rw [hodgeNumber_X_mul_X_mul_X_eq_zero g d hdim]
    simp

end Ring

/-! ### The vertex -/

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **The number of a vertex** of genus `g` at a fixed point with weights `w`, as a function of the
parameters `z` of its flags: `(w₀ w₁ w₂)^(m-1)` times the number for `∏ᵢ Λ^∨(wᵢ) / ∏ⱼ (z_j - ψ_j)`.  A
point that is no component gives `z` at the end of one line and `w₀ w₁ w₂ / (z + z')` where two lines
meet. -/
def flagNumber (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) : K :=
  if g = 0 ∧ m = 1 then ∏ j, z j
  else if g = 0 ∧ m = 2 then (∏ i, w i) * (∏ j, (z j)⁻¹) / ∑ j, (z j)⁻¹
  else (∏ i, w i) ^ ((m : ℤ) - 1) *
    ∑ k : Fin m → Fin (3 * g + m + 1), (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
      hodgeNumber g (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial g (w i))

/-- A point at the end of one line. -/
theorem flagNumber_zero_one (w : Fin 3 → K) (z : Fin 1 → K) : flagNumber 0 w z = z 0 := by
  simp [flagNumber]

/-- The node of two covers. -/
theorem flagNumber_zero_two (w : Fin 3 → K) {z : Fin 2 → K} (hz : ∀ j, z j ≠ 0) :
    flagNumber 0 w z = (w 0 * w 1 * w 2) / (z 0 + z 1) := by
  have h0 := hz 0
  have h1 := hz 1
  simp only [flagNumber, Fin.prod_univ_three, Fin.prod_univ_two, Fin.sum_univ_two]
  simp
  field_simp
  ring

/-- Off the two conventions the number is a sum over the exponents of the cotangent classes. -/
theorem flagNumber_eq_sum (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K)
    (h : g = 0 → m ≠ 1 ∧ m ≠ 2) :
    flagNumber g w z = (∏ i, w i) ^ ((m : ℤ) - 1) *
      ∑ k : Fin m → Fin (3 * g + m + 1), (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
        hodgeNumber g (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial g (w i)) := by
  rw [flagNumber, if_neg fun hh => (h hh.1).1 hh.2, if_neg fun hh => (h hh.1).2 hh.2]

/-- **The numbering of the flags does not matter.** -/
theorem flagNumber_comp_equiv (g : ℕ) (w : Fin 3 → K) {m m' : ℕ} (e : Fin m ≃ Fin m')
    (z : Fin m' → K) : flagNumber g w (fun j => z (e j)) = flagNumber g w z := by
  obtain rfl : m = m' := by simpa using Fintype.card_congr e
  simp only [flagNumber, e.prod_comp z, e.prod_comp fun j => (z j)⁻¹, e.sum_comp fun j => (z j)⁻¹]
  congr 3
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun k => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · exact Fintype.prod_equiv e _ _ fun j => by simp
  · refine congrArg (fun s => hodgeNumber g s _) ?_
    conv_rhs => rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
    simp [Function.comp_def]

/-- **The number is homogeneous of degree the number of flags** in the weights and the flag
parameters together. -/
theorem flagNumber_smul (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) {c : K} (hc : c ≠ 0) :
    flagNumber g (fun i => c * w i) (fun j => c * z j) = c ^ m * flagNumber g w z := by
  have hw : (∏ i, c * w i) = c ^ 3 * ∏ i, w i := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  by_cases h1 : g = 0 ∧ m = 1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [flagNumber_zero_one, flagNumber_zero_one, pow_one]
  by_cases h2 : g = 0 ∧ m = 2
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [flagNumber, hw, Fin.prod_univ_two, Fin.sum_univ_two]
    simp
    field_simp
  · rw [flagNumber_eq_sum _ _ _ fun hg => ⟨fun hm => h1 ⟨hg, hm⟩, fun hm => h2 ⟨hg, hm⟩⟩,
      flagNumber_eq_sum _ _ _ fun hg => ⟨fun hm => h1 ⟨hg, hm⟩, fun hm => h2 ⟨hg, hm⟩⟩, hw, mul_zpow,
      mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e := hodgeNumber_prod_dualHodgePolynomial_mul g (univ.val.map fun j => (k j : ℕ)) w c
    rw [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin] at e
    have ez : (∏ j, (c * z j)⁻¹ ^ ((k j : ℕ) + 1)) =
        (c ^ ((univ.val.map fun j => (k j : ℕ)).sum + m))⁻¹ *
          ∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1) := by
      simp only [mul_inv, mul_pow, prod_mul_distrib, inv_pow]
      rw [prod_inv_distrib, prod_pow_eq_pow_sum, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      rfl
    have ec : (c ^ 3) ^ ((m : ℤ) - 1) = c ^ (3 * m) / c ^ 3 := by
      rw [zpow_sub₀ (pow_ne_zero _ hc), zpow_natCast, zpow_one, ← pow_mul]
    rw [ez, ec, eq_div_of_mul_eq (pow_ne_zero _ hc) ((mul_comm _ _).trans e)]
    generalize (univ.val.map fun j => (k j : ℕ)).sum = s
    field_simp
    ring

end GromovWitten
