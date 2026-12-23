/-
The principal specialisation of a Macdonald function as a product over the boxes.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData
import Canon.Lemmas.SkeinStructure.Deformation.Projection
import Canon.Lemmas.SkeinStructure.EllipticHall.RankEvaluation
import Canon.Lemmas.SkeinStructure.Macdonald.Functions

/-!
# The value of a Macdonald function at `1, t, t², …`

With `a` in place of `t^N` the principal specialisation of `P_μ(q, t)` is the product over the
boxes `(i, j)` of `(t^i - q^j a) / (1 - q^arm t^(leg + 1))`.

## Main results

* `EllipticHall.FixedPoint.principalSpecialization_macdonald`: that formula.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open SymmetricFunction DAHA.TypeA SkeinStructure SkeinStructure.Deformation

variable {K : Type*} [Field K]

/-- The arms of the boxes add up to the sum of their column indices. -/
theorem sum_arm_eq_sum_col (μ : YoungDiagram) :
    ∑ b ∈ μ.cells, (μ.rowLen b.1 - b.2 - 1) = ∑ b ∈ μ.cells, b.2 := by
  rw [YoungDiagram.sum_cells _ le_rfl, YoungDiagram.sum_cells _ le_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_range_reflect (fun k => k) (μ.rowLen i)]
  exact Finset.sum_congr rfl fun k _ => by simp only; omega

/-- `boxValue / boxNorm` with the powers of `q⁻¹` moved to the other factor. -/
theorem boxQuotient_eq (q v : Kˣ) (μ : YoungDiagram) :
    Polynomial.C (boxNorm q v μ)⁻¹ * boxValue q v μ =
      Polynomial.C (∏ b ∈ μ.cells,
          (1 - (q : K) ^ (μ.rowLen b.1 - b.2 - 1) * ((v : K) ^ 2) ^ (μ.colLen b.2 - b.1)))⁻¹ *
        ∏ b ∈ μ.cells,
          (Polynomial.C (((v : K) ^ 2) ^ b.1) - Polynomial.C ((q : K) ^ b.2) * Polynomial.X) := by
  have hq := q.ne_zero
  set s := ∑ b ∈ μ.cells, b.2 with hs
  have hN : (q : K) ^ s * boxNorm q v μ = ∏ b ∈ μ.cells,
      (1 - (q : K) ^ (μ.rowLen b.1 - b.2 - 1) * ((v : K) ^ 2) ^ (μ.colLen b.2 - b.1)) := by
    rw [hs, ← sum_arm_eq_sum_col, ← Finset.prod_pow_eq_pow_sum, boxNorm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b hb => ?_
    have h : b.2 < μ.rowLen b.1 :=
      YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hb)
    rw [show ((μ.rowLen b.1 : ℤ) - b.2 - 1) = ((μ.rowLen b.1 - b.2 - 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, mul_sub,
      mul_inv_cancel₀ (pow_ne_zero _ hq)]
  have hV : Polynomial.C ((q : K) ^ s) * boxValue q v μ = ∏ b ∈ μ.cells,
      (Polynomial.C (((v : K) ^ 2) ^ b.1) - Polynomial.C ((q : K) ^ b.2) * Polynomial.X) := by
    rw [hs, ← Finset.prod_pow_eq_pow_sum, map_prod, boxValue, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [mul_sub, ← map_mul, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), one_mul]
  rw [← hN, ← hV, mul_inv, map_mul, mul_mul_mul_comm, ← map_mul,
    inv_mul_cancel₀ (pow_ne_zero _ hq), map_one, one_mul]

/-- **The principal specialisation of a Macdonald function**: at `q = r²`, `t = v²` for
independent parameters it is `∏ (t^i - q^j a) / ∏ (1 - q^arm t^(leg + 1))` over the boxes
`(i, j)`. -/
theorem principalSpecialization_macdonald [CharZero K] {r v : Kˣ}
    (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram} {P : MvPolynomial ℕ K}
    (hP : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ P) :
    principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) P =
      Polynomial.C (∏ b ∈ μ.cells,
          (1 - ((r : K) ^ 2) ^ (μ.rowLen b.1 - b.2 - 1) *
            ((v : K) ^ 2) ^ (μ.colLen b.2 - b.1)))⁻¹ *
        ∏ b ∈ μ.cells, (Polynomial.C (((v : K) ^ 2) ^ b.1) -
          Polynomial.C (((r : K) ^ 2) ^ b.2) * Polynomial.X) := by
  obtain ⟨D, -, hval⟩ := exists_integral_macdonaldData hgen
  have hv : ∀ k : ℕ, 0 < k → ((v : K) ^ 2) ^ k ≠ 1 := fun k hk => (Macdonald.pow_ne_one_of_independent hgen k hk).2
  rw [← Units.val_pow_eq_pow_val r 2, ← boxQuotient_eq, ← hval]
  refine eq_of_eval_rank_eq hgen (μ.colLen 0) fun n hn => ?_
  have hn' : μ.colLen 0 ≤ n + 1 := by omega
  rw [principalSpecialization_eval_rank v hv (projection K n) (fun m => by simp [projection])
    (isWeightedHomogeneous_of_isMacdonaldFunction hP),
    (Macdonald.isMacdonaldPolynomial_projection hgen hP hn').unique hgen (D.isMacdonald μ n hn'),
    D.evalRho_poly hn', ← mul_assoc]
  rw [show ((v : K) ^ (n * μ.cells.card)) * ((v ^ (-((n : ℤ) * μ.card)) : Kˣ) : K) = 1 by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add,
      show ((n * μ.cells.card : ℕ) : ℤ) + -((n : ℤ) * μ.card) = 0 by
        simp [YoungDiagram.card], zpow_zero, Units.val_one], one_mul]

end EllipticHall.FixedPoint

end
