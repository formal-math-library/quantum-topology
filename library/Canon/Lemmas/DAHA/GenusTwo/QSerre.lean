/-
The q-Serre relations of the genus two knot operators, and the values that determine them.
-/
import Canon.DAHA.GenusTwo.Operators
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The q-Serre relations of the genus two knot operators

For `y = x + x⁻¹` and a shift `σ` with `σ x = v x`, one has
`y² - (v + v⁻¹) y σy + (σy)² = -(v - v⁻¹)²`.  So the operator of `A_k` commutes with the
multiplication by `y k` and satisfies a three-term relation with the multiplications by the two
other `y`'s.  An operator on polynomials in the three `y`'s with these properties is determined
by four values.

* `GenusTwoDAHA.knotOperator_A_y_mul`, `GenusTwoDAHA.knotOperator_A_serre`: the relations.
* `GenusTwoDAHA.symmetricGenerators`: the homomorphism `Y k ↦ X k + (X k)⁻¹`.
* `GenusTwoDAHA.eq_of_serre`: the uniqueness.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K]

variable (K) in
/-- The homomorphism of polynomials to rational functions sending the `k`-th variable to
`X k + (X k)⁻¹`. -/
def symmetricGenerators : MvPolynomial (Fin 3) K →ₐ[K] RatFun K :=
  MvPolynomial.aeval fun k => X k + (X k)⁻¹

/-- A shift multiplies each variable by the power of the step. -/
theorem qShift_X (s : Kˣ) (e : Fin 3 → ℤ) (k : Fin 3) :
    qShift s e (X k) = algebraMap K (RatFun K) ((s : K) ^ e k) * X k := by
  rw [qShift, X, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [scaling, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFun K)]

/-- A shift that leaves the index `k` alone fixes `X k + (X k)⁻¹`. -/
theorem qShift_y_of_eq_zero (s : Kˣ) {e : Fin 3 → ℤ} {k : Fin 3} (h : e k = 0) :
    qShift s e (X k + (X k)⁻¹) = X k + (X k)⁻¹ := by
  rw [map_add, map_inv₀, qShift_X, h, zpow_zero, map_one, one_mul]

/-- A shift by `±1` moves `y = X k + (X k)⁻¹` by the q-Serre identity. -/
theorem qShift_y_serre (s : Kˣ) {e : Fin 3 → ℤ} {k : Fin 3} (h : e k = 1 ∨ e k = -1) :
    (X k + (X k)⁻¹) ^ 2
      - algebraMap K _ ((s : K) + (s : K)⁻¹) * (X k + (X k)⁻¹) * qShift s e (X k + (X k)⁻¹)
      + qShift s e (X k + (X k)⁻¹) ^ 2
      + algebraMap K _ (((s : K) - (s : K)⁻¹) ^ 2) = (0 : RatFun K) := by
  have hX := X_ne_zero (K := K) k
  have hs : algebraMap K (RatFun K) (s : K) ≠ 0 :=
    (map_ne_zero (algebraMap K (RatFun K))).2 s.ne_zero
  rw [map_add (qShift s e), map_inv₀ (qShift s e), qShift_X]
  rcases h with h | h <;> rw [h] <;>
    simp only [zpow_one, zpow_neg, map_inv₀, map_add, map_sub, map_pow] <;>
    field_simp <;> ring

/-- The exponent of a shift in the operator of `A_k` at the index `k`. -/
theorem shiftExponent_self (k : Fin 3) (a b : ℤ) :
    (Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) k = 0 := by
  fin_cases k <;> simp

/-- The exponents of a shift in the operator of `A_k` at the two other indices. -/
theorem shiftExponent_other (k : Fin 3) (a b : ℤ) :
    (Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) (k + 1) = a ∧
      (Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) (k + 2) = b := by
  fin_cases k <;> simp

/-- The operator of `A_k` as the sum of its four terms. -/
theorem knotOperator_A_apply (u w : Kˣ) (k : Fin 3) (f : RatFun K) :
    knotOperator u w (.A k) f = ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
      shiftCoefficient w k a b *
        qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) b) f := by
  simp [knotOperator]

/-- The operator of `A_k` commutes with the multiplication by `y k`. -/
theorem knotOperator_A_y_mul (u w : Kˣ) (k : Fin 3) (f : RatFun K) :
    knotOperator u w (.A k) ((X k + (X k)⁻¹) * f) =
      (X k + (X k)⁻¹) * knotOperator u w (.A k) f := by
  simp only [knotOperator_A_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, qShift_y_of_eq_zero _ (shiftExponent_self k a b)]
  ring

/-- The operator of `A_k` satisfies the q-Serre relation with the multiplication by each of the
two other `y`'s. -/
theorem knotOperator_A_serre (u w : Kˣ) (k i : Fin 3) (hi : i ≠ k) (f : RatFun K) :
    knotOperator u w (.A k) ((X i + (X i)⁻¹) * ((X i + (X i)⁻¹) * f)) =
      algebraMap K _ (((u ^ 2 : Kˣ) : K) + ((u ^ 2 : Kˣ) : K)⁻¹) * (X i + (X i)⁻¹) *
          knotOperator u w (.A k) ((X i + (X i)⁻¹) * f)
        - (X i + (X i)⁻¹) ^ 2 * knotOperator u w (.A k) f
        - algebraMap K _ ((((u ^ 2 : Kˣ) : K) - ((u ^ 2 : Kˣ) : K)⁻¹) ^ 2) *
          knotOperator u w (.A k) f := by
  simp only [knotOperator_A_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have he : (Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) i = 1 ∨
      (Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) i = -1 := by
    obtain rfl | rfl : i = k + 1 ∨ i = k + 2 := by revert hi; fin_cases k <;> fin_cases i <;> simp
    · rw [(shiftExponent_other k a b).1]; simpa using ha
    · rw [(shiftExponent_other k a b).2]; simpa using hb
  rw [map_mul, map_mul]
  linear_combination (shiftCoefficient w k a b *
    qShift (u ^ 2) (Pi.single (k + 1) a + Pi.single (k + 2) b) f) * qShift_y_serre (u ^ 2) he

/-- **Uniqueness from the q-Serre relations.**  Two linear maps from the polynomials in three
variables to a module that carry the `k`-th variable to one operator, satisfy the same three-term
recursion in each of the two others and agree on the four monomials of degree at most one in
those two are equal. -/
theorem eq_of_serre {W : Type*} [AddCommGroup W] [Module K W] (y : Fin 3 → Module.End K W)
    (c d : K) (k : Fin 3) (L L' : MvPolynomial (Fin 3) K →ₗ[K] W)
    (hk : ∀ p, L (MvPolynomial.X k * p) = y k (L p))
    (hk' : ∀ p, L' (MvPolynomial.X k * p) = y k (L' p))
    (hs : ∀ i ≠ k, ∀ p, L (MvPolynomial.X i * (MvPolynomial.X i * p)) =
      c • y i (L (MvPolynomial.X i * p)) - y i (y i (L p)) - d • L p)
    (hs' : ∀ i ≠ k, ∀ p, L' (MvPolynomial.X i * (MvPolynomial.X i * p)) =
      c • y i (L' (MvPolynomial.X i * p)) - y i (y i (L' p)) - d • L' p)
    (h0 : L 1 = L' 1) (h1 : ∀ i ≠ k, L (MvPolynomial.X i) = L' (MvPolynomial.X i))
    (h2 : L (MvPolynomial.X (k + 1) * MvPolynomial.X (k + 2)) =
      L' (MvPolynomial.X (k + 1) * MvPolynomial.X (k + 2))) :
    L = L' := by
  have hne : k + 1 ≠ k ∧ k + 2 ≠ k := by fin_cases k <;> simp
  -- agreement on all `Y (k+1) ^ m * Y (k+2) ^ n * Y k ^ l`
  have row : ∀ n : ℕ, ∀ m < 2, L (MvPolynomial.X (k + 1) ^ m * MvPolynomial.X (k + 2) ^ n) =
      L' (MvPolynomial.X (k + 1) ^ m * MvPolynomial.X (k + 2) ^ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hm
      match n with
      | 0 => interval_cases m <;> simp [h0, h1 _ hne.1]
      | 1 => interval_cases m <;> simp [h1 _ hne.2, h2]
      | n + 2 =>
        have e : (MvPolynomial.X (k + 1) ^ m * MvPolynomial.X (k + 2) ^ (n + 2) :
            MvPolynomial (Fin 3) K) = MvPolynomial.X (k + 2) * (MvPolynomial.X (k + 2) *
              (MvPolynomial.X (k + 1) ^ m * MvPolynomial.X (k + 2) ^ n)) := by ring
        have e1 : (MvPolynomial.X (k + 2) * (MvPolynomial.X (k + 1) ^ m *
            MvPolynomial.X (k + 2) ^ n) : MvPolynomial (Fin 3) K) =
              MvPolynomial.X (k + 1) ^ m * MvPolynomial.X (k + 2) ^ (n + 1) := by ring
        rw [e, hs _ hne.2, hs' _ hne.2, e1, ih (n + 1) (by omega) m hm, ih n (by omega) m hm]
  have plane : ∀ m n : ℕ, L (MvPolynomial.X (k + 1) ^ m * MvPolynomial.X (k + 2) ^ n) =
      L' (MvPolynomial.X (k + 1) ^ m * MvPolynomial.X (k + 2) ^ n) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n
      match m with
      | 0 => exact row n 0 (by omega)
      | 1 => exact row n 1 (by omega)
      | m + 2 =>
        have e : (MvPolynomial.X (k + 1) ^ (m + 2) * MvPolynomial.X (k + 2) ^ n :
            MvPolynomial (Fin 3) K) = MvPolynomial.X (k + 1) * (MvPolynomial.X (k + 1) *
              (MvPolynomial.X (k + 1) ^ m * MvPolynomial.X (k + 2) ^ n)) := by ring
        have e1 : (MvPolynomial.X (k + 1) * (MvPolynomial.X (k + 1) ^ m *
            MvPolynomial.X (k + 2) ^ n) : MvPolynomial (Fin 3) K) =
              MvPolynomial.X (k + 1) ^ (m + 1) * MvPolynomial.X (k + 2) ^ n := by ring
        rw [e, hs _ hne.1, hs' _ hne.1, e1, ih (m + 1) (by omega) n, ih m (by omega) n]
  have all : ∀ l m n : ℕ, L (MvPolynomial.X k ^ l * (MvPolynomial.X (k + 1) ^ m *
      MvPolynomial.X (k + 2) ^ n)) = L' (MvPolynomial.X k ^ l * (MvPolynomial.X (k + 1) ^ m *
      MvPolynomial.X (k + 2) ^ n)) := by
    intro l m n
    induction l with
    | zero => simpa using plane m n
    | succ l ih => rw [pow_succ', mul_assoc, hk, hk', ih]
  refine (MvPolynomial.basisMonomials (Fin 3) K).ext fun e => ?_
  have he : (MvPolynomial.basisMonomials (Fin 3) K) e =
      (MvPolynomial.X k ^ e k * (MvPolynomial.X (k + 1) ^ e (k + 1) *
        MvPolynomial.X (k + 2) ^ e (k + 2)) : MvPolynomial (Fin 3) K) := by
    simp only [MvPolynomial.coe_basisMonomials]
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
    fin_cases k <;> simp <;> ring
  rw [he]
  exact all _ _ _

end GenusTwoDAHA
