import Canon.AlgebraicTopology.KTheory.ChernCharacter
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.KTheory.ChernCharacter

open Polynomial

variable (G : Type) [CommMonoid G]

/-- The total exterior power `λ_t(ξ) = ∏_L (1 + L t)^{n_L}` of `ξ = ∑ n_L L ∈ ℕ[G]`. -/
def lambdaPoly (ξ : MonoidAlgebra ℕ G) : (MonoidAlgebra ℕ G)[X] :=
  ξ.coeff.prod fun g n => (1 + C (MonoidAlgebra.of ℕ G g) * X) ^ n

theorem lambdaPoly_add (ξ η : MonoidAlgebra ℕ G) :
    lambdaPoly G (ξ + η) = lambdaPoly G ξ * lambdaPoly G η :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem lambdaPoly_single (g : G) (n : ℕ) :
    lambdaPoly G (MonoidAlgebra.single g n) = (1 + C (MonoidAlgebra.of ℕ G g) * X) ^ n :=
  Finsupp.prod_single_index (pow_zero _)

theorem coeff_lambdaPoly_zero (ξ : MonoidAlgebra ℕ G) : (lambdaPoly G ξ).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, lambdaPoly, Finsupp.prod, eval_prod]
  simp

theorem coeff_lambdaPoly_single_one (g : G) (k : ℕ) :
    (lambdaPoly G (MonoidAlgebra.single g 1)).coeff k =
      if k = 0 then 1 else if k = 1 then MonoidAlgebra.single g 1 else 0 := by
  rw [lambdaPoly_single, pow_one, coeff_add, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k <;> simp [MonoidAlgebra.of_apply]

theorem coeff_lambdaPoly_one (ξ : MonoidAlgebra ℕ G) : (lambdaPoly G ξ).coeff 1 = ξ := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp [lambdaPoly, coeff_one]
  | add ξ η hξ hη =>
    rw [lambdaPoly_add, coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [coeff_lambdaPoly_zero, hξ, hη, add_comm]
  | single g n =>
    induction n with
    | zero => simp [MonoidAlgebra.single_zero, lambdaPoly, coeff_one]
    | succ n ih =>
      rw [MonoidAlgebra.single_add, lambdaPoly_add, coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [coeff_lambdaPoly_zero, ih, coeff_lambdaPoly_single_one, add_comm]

/-- The number `∑ n_L` of line bundles in the sum `ξ = ∑ n_L L ∈ ℕ[G]`. -/
def lineCount (ξ : MonoidAlgebra ℕ G) : ℕ :=
  ξ.coeff.sum fun _ n => n

theorem lineCount_add (ξ η : MonoidAlgebra ℕ G) :
    lineCount G (ξ + η) = lineCount G ξ + lineCount G η :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem lineCount_single (g : G) (n : ℕ) : lineCount G (MonoidAlgebra.single g n) = n :=
  Finsupp.sum_single_index rfl

theorem lineCount_one : lineCount G 1 = 1 := by
  rw [MonoidAlgebra.one_def, lineCount_single]

theorem lineCount_mul (ξ η : MonoidAlgebra ℕ G) :
    lineCount G (ξ * η) = lineCount G ξ * lineCount G η := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp [lineCount]
  | add ξ ξ' hξ hξ' => rw [add_mul, lineCount_add, lineCount_add, add_mul, hξ, hξ']
  | single g n =>
    induction η using MonoidAlgebra.induction_linear with
    | zero => simp [lineCount]
    | add η η' hη hη' => rw [mul_add, lineCount_add, lineCount_add, mul_add, hη, hη']
    | single h m => simp only [MonoidAlgebra.single_mul_single, lineCount_single]

/-- An invertible element of `ℕ[G]` is a single line bundle. -/
theorem lineCount_unit (L : (MonoidAlgebra ℕ G)ˣ) : lineCount G L.val = 1 := by
  have h : lineCount G L.val * lineCount G (L⁻¹).val = 1 :=
    (lineCount_mul G L.val (L⁻¹).val).symm.trans
      ((congrArg (lineCount G) L.mul_inv).trans (lineCount_one G))
  exact Nat.dvd_one.1 ⟨_, h.symm⟩

/-- The exterior powers of a sum of line bundles vanish above the number of summands. -/
theorem coeff_lambdaPoly_eq_zero (ξ : MonoidAlgebra ℕ G) :
    ∀ k, lineCount G ξ < k → (lambdaPoly G ξ).coeff k = 0 := by
  have hadd : ∀ ξ η : MonoidAlgebra ℕ G,
      (∀ k, lineCount G ξ < k → (lambdaPoly G ξ).coeff k = 0) →
      (∀ k, lineCount G η < k → (lambdaPoly G η).coeff k = 0) →
      ∀ k, lineCount G (ξ + η) < k → (lambdaPoly G (ξ + η)).coeff k = 0 := by
    intro ξ η hξ hη k hk
    rw [lineCount_add] at hk
    rw [lambdaPoly_add, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    rcases lt_or_ge (lineCount G ξ) p.1 with h | h
    · rw [hξ _ h, zero_mul]
    · have h' : lineCount G η < p.2 := by omega
      rw [hη _ h', mul_zero]
  have hzero : ∀ k, lineCount G 0 < k → (lambdaPoly G 0).coeff k = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [lambdaPoly, coeff_one, hk0]
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => exact hzero
  | add ξ η hξ hη => exact hadd ξ η hξ hη
  | single g n =>
    induction n with
    | zero =>
      rw [MonoidAlgebra.single_zero]
      exact hzero
    | succ n ih =>
      rw [MonoidAlgebra.single_add]
      refine hadd _ _ ih fun k hk => ?_
      rw [lineCount_single] at hk
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      rw [coeff_lambdaPoly_single_one, if_neg h0, if_neg h1]

/-- Exterior powers on sums of line bundles with line classes in `G`: `λᵏ ξ` is the
`tᵏ`-coefficient of `∏_L (1 + L t)^{n_L}`. -/
def exteriorPowersLineSums : _root_.KTheory.ExteriorPowers (MonoidAlgebra ℕ G) where
  lam k ξ := (lambdaPoly G ξ).coeff k
  lam_zero := coeff_lambdaPoly_zero G
  lam_one := coeff_lambdaPoly_one G
  lam_add k ξ η := by rw [lambdaPoly_add, coeff_mul]
  lam_line L k hk :=
    coeff_lambdaPoly_eq_zero G L.val k (by rw [lineCount_unit]; omega)

/-- The exterior powers on the representation semiring `ℕ[C₂]` of the cyclic group of order two
(sums of the trivial and the sign character), `λ_t(a + b σ) = (1 + t)^a (1 + σ t)^b`. -/
def exteriorPowersRepC2 :
    _root_.KTheory.ExteriorPowers (MonoidAlgebra ℕ (Multiplicative (ZMod 2))) :=
  exteriorPowersLineSums (Multiplicative (ZMod 2))

/-- Non-degeneracy: `λ²(2σ) = σ² = 1`, the determinant of two copies of the sign character. -/
theorem exteriorPowersRepC2_lam_two :
    exteriorPowersRepC2.lam 2
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 2) = 1 := by
  show (lambdaPoly _ _).coeff 2 = 1
  rw [show (2 : ℕ) = 1 + 1 from rfl, MonoidAlgebra.single_add, lambdaPoly_add, coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_lambdaPoly_single_one, MonoidAlgebra.single_mul_single]
  rfl

end HT.Witnesses.AlgebraicTopology.KTheory.ChernCharacter
