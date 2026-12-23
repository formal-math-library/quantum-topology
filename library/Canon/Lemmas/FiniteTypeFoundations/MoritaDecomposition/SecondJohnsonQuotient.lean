import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SeifertSecondDerivative
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TripleReading
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# A quotient of the second Johnson homomorphism

Let `F` be free on a symplectic basis `aᵢ`, `bᵢ`, with `ω = -J`, and let `Θ` be a bilinear form
on the classes, `S` its symmetrisation.  A displacement `D` of the generators in the term `2` of
the lower central series is read in `H ⊗ H ⊗ H ⊗ H` and paired with `ω₀₁ ω₂₃` and `S₀₂ S₁₃`.
For the displacement of a twist about a curve bounding a symplectic system `W` of genus `h`
this gives `h (2 h + 1) / 12 - tr ((P S)²) / 2`, which is the Casson invariant of the surgery
less a twenty-fourth of the core.

## Main definitions

* `FiniteTypeFoundations.moritaQuotient`: the functional.

## Main results

* `FiniteTypeFoundations.moritaQuotient_mul`: it is additive.
* `FiniteTypeFoundations.moritaQuotient_congr`: it only sees the classes modulo the term `3`.
* `FiniteTypeFoundations.moritaQuotient_twist`: its value on the displacement of a twist.
-/

open scoped commutatorElement Matrix
open Matrix Finset

noncomputable section

namespace FiniteTypeFoundations

variable {g h : ℕ}

/-- The matrix of the intersection pairing in a symplectic basis: `ω aᵢ bᵢ = 1`. -/
def omega (g : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ :=
  -Matrix.J (Fin g) ℚ

/-- `ω² = -1`. -/
theorem omega_mul_omega (g : ℕ) : omega g * omega g = -1 := by
  simp [omega, Matrix.J_squared]

/-- `ω` is skew. -/
theorem omega_transpose (g : ℕ) : (omega g)ᵀ = -omega g := by
  simp [omega, Matrix.J_transpose]

/-- The symmetrisation of the matrix of a form. -/
def symmetrization {n : Type*} (Θ : Matrix n n ℚ) : Matrix n n ℚ :=
  (1 / 2 : ℚ) • (Θ + Θᵀ)

/-- The symmetrisation is symmetric. -/
theorem symmetrization_transpose {n : Type*} (Θ : Matrix n n ℚ) :
    (symmetrization Θ)ᵀ = symmetrization Θ := by
  simp [symmetrization, add_comm]

/-- The coefficient of `p ⊗ q ⊗ r` in the degree three term of a word. -/
def coefficientThree (p q r : Fin g ⊕ Fin g) (w : FreeGroup (Fin g ⊕ Fin g)) : ℚ :=
  (tripleReading (Pi.single p 1) (Pi.single q 1) (Pi.single r 1) w).f

/-- The pairing of a displacement with `-ω₀₁ ω₂₃ / 24 - S₀₂ S₁₃ / 4`. -/
def moritaQuotient (Θ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ)
    (D : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g)) : ℚ :=
  -(1 / 24 : ℚ) * ∑ i, ∑ q, ∑ r, omega g q r * coefficientThree i q r (D i) -
    (1 / 4 : ℚ) * ∑ i, ∑ p, ∑ q, ∑ r,
      ((omega g)ᵀ * symmetrization Θ) i q * symmetrization Θ p r * coefficientThree p q r (D i)

/-- The functional is additive on displacements in the term `2`. -/
theorem moritaQuotient_mul (Θ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ)
    {D D' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g)}
    (hD : ∀ i, D i ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) :
    moritaQuotient Θ (fun i => D i * D' i) = moritaQuotient Θ D + moritaQuotient Θ D' := by
  simp only [moritaQuotient, coefficientThree, tripleReading_f_mul _ _ _ (hD _), mul_add,
    Finset.sum_add_distrib]
  ring

/-- The functional only sees a displacement modulo the term `3`. -/
theorem moritaQuotient_congr (Θ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ)
    {D D' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g)}
    (hD' : ∀ i, D' i ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2)
    (hDD' : ∀ i, (D' i)⁻¹ * D i ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3) :
    moritaQuotient Θ D = moritaQuotient Θ D' := by
  have key : ∀ p q r i, coefficientThree p q r (D i) = coefficientThree p q r (D' i) := by
    intro p q r i
    have e : D i = D' i * ((D' i)⁻¹ * D i) := by group
    unfold coefficientThree
    rw [e, tripleReading_f_mul _ _ _ (hD' i), tripleReading_f_eq_zero _ _ _ (hDD' i), add_zero]
  simp only [moritaQuotient, key]

/-- The bivector of a symplectic system of curves. -/
def systemBivector (W : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) ℚ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ :=
  W * omega h * Wᵀ

/-- The entries of the bivector. -/
theorem systemBivector_apply (W : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) ℚ) (p q) :
    systemBivector W p q =
      ∑ j, (W p (.inl j) * W q (.inr j) - W p (.inr j) * W q (.inl j)) := by
  simp [systemBivector, omega, Matrix.J, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply,
    sub_eq_add_neg, add_comm, Finset.sum_add_distrib]

/-- The bivector is skew. -/
theorem systemBivector_transpose (W : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) ℚ) :
    (systemBivector W)ᵀ = -systemBivector W := by
  simp [systemBivector, omega_transpose, Matrix.mul_assoc]

/-- The trace of `ω²`. -/
theorem trace_omega_mul_omega (h : ℕ) : (omega h * omega h).trace = -(2 * h : ℚ) := by
  rw [omega_mul_omega, Matrix.trace_neg, Matrix.trace_one]
  simp [Fintype.card_sum]
  ring

section Contraction

variable {n : Type*} [Fintype n]

/-- A sum over pairs is a trace. -/
theorem sum_mul_eq_trace (A B : Matrix n n ℚ) : ∑ i, ∑ j, A i j * B j i = (A * B).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- A sum over quadruples is a trace. -/
theorem sum_four_eq_trace (A B C D : Matrix n n ℚ) :
    ∑ i, ∑ j, ∑ k, ∑ l, A i j * B j k * C k l * D l i = (A * B * C * D).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Contraction

/-- The value on the displacement `⁅∏ ⁅uⱼ, vⱼ⁆, yᵢ⁆` of a twist: `W` holds the classes of the
`uⱼ`, `vⱼ` and `-P ω` the classes of the `yᵢ`, `P` the bivector. -/
theorem moritaQuotient_twist (Θ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ)
    (W : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) ℚ) (hW : Wᵀ * omega g * W = omega h)
    (u v : Fin h → FreeGroup (Fin g ⊕ Fin g)) (y : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g))
    (hu : ∀ p j, Multiplicative.toAdd (weightSum (Pi.single p (1 : ℚ)) (u j)) = W p (.inl j))
    (hv : ∀ p j, Multiplicative.toAdd (weightSum (Pi.single p (1 : ℚ)) (v j)) = W p (.inr j))
    (hy : ∀ p i, Multiplicative.toAdd (weightSum (Pi.single p (1 : ℚ)) (y i)) =
      (-(systemBivector W * omega g)) p i) :
    moritaQuotient Θ (fun i => ⁅(List.ofFn fun j => ⁅u j, v j⁆).prod, y i⁆) =
      (h * (2 * h + 1) : ℚ) / 12 -
        (systemBivector W * symmetrization Θ *
          (systemBivector W * symmetrization Θ)).trace / 2 := by
  set P := systemBivector W with hP
  set Pi' := -(P * omega g) with hPi
  set Sm := symmetrization Θ with hS
  set G := omega g with hG
  have hz : (List.ofFn fun j => ⁅u j, v j⁆).prod ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 := by
    refine list_prod_mem fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hf : ∀ p q r i, coefficientThree p q r ⁅(List.ofFn fun j => ⁅u j, v j⁆).prod, y i⁆ =
      P p q * Pi' r i - Pi' p i * P q r := by
    intro p q r i
    rw [coefficientThree, tripleReading_f_commutator _ _ _ hz, (tripleReading_de_prod _ _ _ u v).1,
      (tripleReading_de_prod _ _ _ u v).2, hy, hy, hP, systemBivector_apply, systemBivector_apply]
    simp only [hu, hv]
  have hPP : P * G * P = -P := by
    calc P * G * P = W * (omega h * (Wᵀ * G * W) * omega h) * Wᵀ := by
          simp [hP, systemBivector, Matrix.mul_assoc]
      _ = -P := by
          rw [hW, omega_mul_omega]
          simp [hP, systemBivector, Matrix.mul_assoc]
  have htr : (P * G).trace = -(2 * h : ℚ) := by
    rw [hP, systemBivector, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, hW]
    exact trace_omega_mul_omega h
  have hPT : ∀ a b, P a b = -P b a := fun a b => by
    have := congrFun (congrFun (systemBivector_transpose W) b) a
    simpa [Matrix.transpose_apply, hP] using this
  have first : ∑ i, ∑ q, ∑ r, G q r * (P i q * Pi' r i - Pi' i i * P q r) =
      -(2 * h : ℚ) * (2 * h + 1) := by
    have e1 : ∑ i, ∑ q, ∑ r, G q r * (P i q * Pi' r i) = (P * G * Pi').trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ i, ∑ q, ∑ r, G q r * (Pi' i i * P q r) = Pi'.trace * (-(G * P).trace) := by
      rw [← sum_mul_eq_trace, Matrix.trace, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag, ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
        rw [hPT q r]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, e1, e2]
    rw [Matrix.trace_mul_comm G P, hPi, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_neg,
      ← Matrix.mul_assoc, hPP, Matrix.neg_mul, Matrix.trace_neg, htr]
    ring
  have hEP : Pi' * G = P := by
    rw [hPi, Matrix.neg_mul, Matrix.mul_assoc, hG, omega_mul_omega]
    simp
  have second : ∑ i, ∑ p, ∑ q, ∑ r, (Gᵀ * Sm) i q * Sm p r * (P p q * Pi' r i - Pi' p i * P q r) =
      2 * (P * Sm * (P * Sm)).trace := by
    have hSm : Smᵀ = Sm := symmetrization_transpose Θ
    have hE : Pi' * Gᵀ = -P := by rw [hG, omega_transpose, Matrix.mul_neg, ← hG, hEP]
    have e1 : ∑ i, ∑ p, ∑ q, ∑ r, (Gᵀ * Sm) i q * Sm p r * (P p q * Pi' r i) =
        (P * Sm * (P * Sm)).trace := by
      have : ∑ i, ∑ p, ∑ q, ∑ r, (Gᵀ * Sm) i q * Sm p r * (P p q * Pi' r i) =
          ((Gᵀ * Sm) * Pᵀ * Sm * Pi').trace := by
        rw [← sum_four_eq_trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun r _ => by rw [Matrix.transpose_apply]; ring
      rw [this, Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [hE, systemBivector_transpose]
      simp [Matrix.mul_assoc, hP]
    have e2 : ∑ i, ∑ p, ∑ q, ∑ r, (Gᵀ * Sm) i q * Sm p r * (Pi' p i * P q r) =
        -(P * Sm * (P * Sm)).trace := by
      have : ∑ i, ∑ p, ∑ q, ∑ r, (Gᵀ * Sm) i q * Sm p r * (Pi' p i * P q r) =
          ((Gᵀ * Sm) * P * Smᵀ * Pi').trace := by
        rw [← sum_four_eq_trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by
          rw [Matrix.transpose_apply]; ring
      rw [this, hSm, Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [hE]
      simp [Matrix.mul_assoc]
    simp only [mul_sub, Finset.sum_sub_distrib, e1, e2]
    ring
  simp only [moritaQuotient, hf, ← hG, ← hS, first, second]
  ring

/-- The second derivative of the Alexander polynomial of a Seifert matrix `V` with `V - Vᵀ`
plus or minus the intersection form, through the symmetrised form: half of it is
`h / 4 - tr ((P S)²) / 2`. -/
theorem seifert_trace_eq (Θ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ)
    (W : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) ℚ)
    (V : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℚ) (hV : V = Wᵀ * Θ * W)
    (σ : ℚ) (hσ : σ ^ 2 = 1) (hskew : V - Vᵀ = σ • omega h) :
    ((h : ℚ) * (h + 1) + 2 * h * (σ • (omega h * V)).trace + (σ • (omega h * V)).trace ^ 2 -
        (σ • (omega h * V) * σ • (omega h * V)).trace) / 2 =
      (h : ℚ) / 4 -
        (systemBivector W * symmetrization Θ *
          (systemBivector W * symmetrization Θ)).trace / 2 := by
  set Sv := symmetrization V with hSv
  have hW : symmetrization V = Wᵀ * symmetrization Θ * W := by
    simp [symmetrization, hV, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hV' : V = Sv + (σ / 2) • omega h := by
    have : Vᵀ = V - σ • omega h := by rw [← hskew]; abel
    rw [hSv, symmetrization, this]
    module
  have hM : σ • (omega h * V) = σ • (omega h * Sv) - (1 / 2 : ℚ) • 1 := by
    rw [hV', Matrix.mul_add, Matrix.mul_smul, omega_mul_omega, smul_add, smul_smul]
    rw [show σ * (σ / 2) = (1 / 2 : ℚ) by linear_combination (1 / 2 : ℚ) * hσ]
    module
  have htr1 : (omega h * Sv).trace = 0 := by
    have e := Matrix.trace_transpose (omega h * Sv)
    rw [Matrix.transpose_mul, omega_transpose, hSv, symmetrization_transpose, ← hSv,
      Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm] at e
    linarith
  have hT : (systemBivector W * symmetrization Θ * (systemBivector W * symmetrization Θ)).trace =
      (omega h * Sv * (omega h * Sv)).trace := by
    rw [hSv, hW, systemBivector]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm W]
    simp only [Matrix.mul_assoc]
  have hone : (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℚ).trace = 2 * h := by
    simp [Matrix.trace_one, Fintype.card_sum]; ring
  rw [hM, hT]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1, hone]
  linear_combination (-(omega h * Sv * (omega h * Sv)).trace / 2) * hσ

end FiniteTypeFoundations
