import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Sector
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.Finsupp.Weight

/-!
# The weights of a lattice of rank one

The oscillators and the momenta diagonalise the mode `L₀`: a monomial of level `l` on the summand
`j` has weight `j² / 4N + l`.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

/-- The level of a monomial: the oscillator `α₋ₙ` counts `n`. -/
def level : (ℕ →₀ ℕ) →+ ℕ := Finsupp.weight fun i => i + 1

theorem finite_level_le (n : ℕ) : {s | level s ≤ n}.Finite := by
  refine ((Finset.range n).finsupp fun _ => Finset.range (n + 1)).finite_toSet.subset fun s hs => ?_
  refine Finset.mem_coe.2 (Finset.mem_finsupp_iff.2 ⟨fun i hi => ?_, fun i _ => ?_⟩)
  · have h := Finsupp.le_weight_of_ne_zero' (fun i => i + 1) (Finsupp.mem_support_iff.1 hi)
    exact Finset.mem_range.2 (Nat.lt_of_succ_le (h.trans hs))
  · exact Finset.mem_range_succ_iff.2 ((Finsupp.le_weight _ i.succ_ne_zero s).trans hs)

variable (N : ℕ)

/-- The weight of a monomial. -/
def weight (j : ℤ) (s : ℕ →₀ ℕ) : ℚ := j ^ 2 / (4 * N) + level s

variable [NeZero N]

theorem weight_two_mul (i : ℤ) (s : ℕ →₀ ℕ) :
    weight N (2 * N * i) s = (N * i.natAbs ^ 2 + level s : ℕ) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hi : (i.natAbs : ℚ) ^ 2 = i ^ 2 := by
    rw [← Int.cast_natCast i.natAbs, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [weight]
  push_cast
  rw [hi]
  field_simp
  ring

theorem ncoeff_conformal_one_monomial (j : ℤ) (s : ℕ →₀ ℕ) :
    ncoeff (stateField N conformal) 1 (Finsupp.single j (monomial s 1)) =
      (weight N j s : ℂ) • Finsupp.single j (monomial s 1) := by
  induction hd : s.degree generalizing s with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff s).1 hd]
    have h := ncoeff_conformal_single N 1 j
    rw [if_neg one_ne_zero, if_pos rfl, Nat.cast_one] at h
    rw [monomial_zero', C_1, h, weight, map_zero, div_pow, root_sq]
    congr 1
    push_cast
    field_simp
    ring
  | succ d ih =>
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra! h
      rw [show s = 0 from Finsupp.ext h, map_zero] at hd
      omega
    have hs : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have h := ih (s - Finsupp.single i 1) (by
      have := congrArg Finsupp.degree hs
      rw [map_add, Finsupp.degree_single] at this
      omega)
    have hX : Finsupp.single j (monomial s (1 : ℂ)) = currentMode (root N) (-i - 1)
        (Finsupp.single j (monomial (s - Finsupp.single i 1) 1)) := by
      rw [currentMode_single, mode_neg, X, monomial_mul, hs, one_mul]
    have hl : level s = level (s - Finsupp.single i 1) + (i + 1) := by
      conv_lhs => rw [← hs]
      rw [map_add, level, Finsupp.weight_single, one_smul]
    rw [hX, ncoeff_conformal_currentMode, h, map_smul, ← Int.cast_smul_eq_zsmul ℂ,
      show 1 + (-(i : ℤ) - 1) - 1 = -i - 1 by ring, ← sub_smul, weight, weight, hl]
    congr 1
    push_cast
    ring

/-- The mode `L₀` in coordinates. -/
theorem coeff_ncoeff_conformal_one (v : FockSum) (j : ℤ) (s : ℕ →₀ ℕ) :
    coeff s (ncoeff (stateField N conformal) 1 v j) = weight N j s * coeff s (v j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, coeff_add, hv, hw, Finsupp.add_apply, coeff_add, mul_add]
  | single i f =>
    induction f using MvPolynomial.induction_on' with
    | monomial t a =>
      have h : Finsupp.single i (monomial t a) = a • Finsupp.single i (monomial t 1) := by
        rw [Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one]
      rw [h, map_smul, ncoeff_conformal_one_monomial, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, coeff_smul, coeff_smul, coeff_smul]
      rcases eq_or_ne i j with rfl | hij
      · rw [Finsupp.single_eq_same, coeff_monomial]
        split_ifs with hts
        · rw [hts, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring
        · simp
      · rw [Finsupp.single_eq_of_ne hij.symm, coeff_zero]
        simp
    | add p q hp hq =>
      rw [Finsupp.single_add, map_add, Finsupp.add_apply, coeff_add, hp, hq, Finsupp.add_apply,
        coeff_add, mul_add]

/-- The weights are bounded below by those of the momenta. -/
theorem coeff_eq_zero_of_ncoeff_conformal_one {v : FockSum} {μ : ℂ}
    (h : ncoeff (stateField N conformal) 1 v = μ • v) {j : ℤ} {s : ℕ →₀ ℕ}
    (hμ : (weight N j s : ℂ) ≠ μ) : coeff s (v j) = 0 := by
  have h1 := coeff_ncoeff_conformal_one N v j s
  rw [h, Finsupp.smul_apply, coeff_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hμ.symm)

/-- Only finitely many monomials have a given weight. -/
theorem finite_weight_eq (μ : ℂ) :
    {p : ℤ × (ℕ →₀ ℕ) | (weight N p.1 p.2 : ℂ) = μ}.Finite := by
  obtain ⟨B, hB⟩ := exists_nat_ge (4 * N * ‖μ‖)
  refine ((Set.finite_Icc (-B : ℤ) B).prod (finite_level_le B)).subset ?_
  rintro ⟨j, s⟩ rfl
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : (1 : ℤ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h0 : 0 ≤ weight N j s := by rw [weight]; positivity
  rw [Complex.norm_ratCast, abs_of_nonneg (Rat.cast_nonneg.2 h0)] at hB
  have h : 4 * N * weight N j s ≤ B := by exact_mod_cast hB
  have h2 : 4 * N * weight N j s = (j ^ 2 + 4 * N * level s : ℤ) := by
    rw [weight]
    push_cast
    field_simp
  rw [h2] at h
  have h3 : j ^ 2 + 4 * N * level s ≤ (B : ℤ) := by exact_mod_cast h
  have h4 : (0 : ℤ) ≤ level s := Int.natCast_nonneg _
  refine ⟨Set.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · nlinarith [sq_nonneg (j + 1), mul_nonneg (by omega : (0 : ℤ) ≤ 4 * N) h4]
  · nlinarith [sq_nonneg (j - 1), mul_nonneg (by omega : (0 : ℤ) ≤ 4 * N) h4]
  · have h5 : (level s : ℤ) ≤ B := by
      nlinarith [sq_nonneg j, mul_nonneg (by omega : (0 : ℤ) ≤ 4 * N - 1) h4]
    exact_mod_cast h5

/-- The mode `L₀` has finite-dimensional eigenspaces. -/
theorem finiteDimensional_eigenspace (μ : ℂ) : FiniteDimensional ℂ
    (Module.End.eigenspace (ncoeff (stateField N conformal) 1) μ) := by
  have := (finite_weight_eq N μ).to_subtype
  let f : Module.End.eigenspace (ncoeff (stateField N conformal) 1) μ →ₗ[ℂ]
      {p : ℤ × (ℕ →₀ ℕ) | (weight N p.1 p.2 : ℂ) = μ} → ℂ :=
    LinearMap.pi (fun p => lcoeff ℂ p.1.2 ∘ₗ Finsupp.lapply p.1.1) ∘ₗ Submodule.subtype _
  refine Module.Finite.of_injective f fun v w hvw => ?_
  refine Subtype.ext (Finsupp.ext fun j => MvPolynomial.ext _ _ fun s => ?_)
  by_cases hμ : (weight N j s : ℂ) = μ
  · exact congrFun hvw ⟨(j, s), hμ⟩
  · rw [coeff_eq_zero_of_ncoeff_conformal_one N (Module.End.mem_eigenspace_iff.1 v.2) hμ,
      coeff_eq_zero_of_ncoeff_conformal_one N (Module.End.mem_eigenspace_iff.1 w.2) hμ]

end ComplementaryLemmas.LatticeBoson
