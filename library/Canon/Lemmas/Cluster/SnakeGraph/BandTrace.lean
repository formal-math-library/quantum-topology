/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.BandSum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The sum of a band as the trace of a word of triangular matrices

Let the weights `ξ` of the darts be monomials, with square roots `ζ` of the cross ratios of the
sides. Rescaling the two entries of the state at every dart by the two other sides of its triangle
turns a step of the strip into a multiple of an elementary triangular matrix times the diagonal
matrix of `ζ`. So the sum of a band without coefficients is, up to the product of the crossed
sides, the trace of a word in these matrices, and hence a sum over signs at the crossings.

## Main definitions

* `Cluster.Farey.turnMatrix`, `Cluster.Farey.turnMatrices`: the matrices of the turns.

## Main results

* `Cluster.Farey.bandSum_eq_mul_trace`: the sum of a band as a trace.
* `Cluster.Farey.trace_prod_reverse_ofFn`: the trace of a product as a sum over cyclic sequences.
-/

open Matrix

noncomputable section

namespace Cluster.Farey

variable {D A R : Type*} [CommGroup A] [CommRing R] (φ : A →* R)

/-- The matrix of a turn into a side with square root `z` of the cross ratio: first the turn, by
which one of the two states may change, then the diagonal matrix of `z`. -/
def turnMatrix (z : A) (b : Bool) : Matrix (Fin 2) (Fin 2) R :=
  bif b then !![φ z⁻¹, φ z⁻¹; 0, φ z] else !![φ z⁻¹, 0; φ z, φ z]

/-- The matrices of the turns of a list, in their order. -/
def turnMatrices (rot glue : D → D) (ζ : D → A) : D → List Bool → List (Matrix (Fin 2) (Fin 2) R)
  | _, [] => []
  | e, b :: l => turnMatrix φ (ζ (stripNext rot glue e b)) b ::
      turnMatrices rot glue ζ (stripNext rot glue e b) l

variable {φ} {rot glue : D → D} {ξ ζ : D → A}

/-- The state rescaled by the other two sides of the triangle of its dart. -/
def rescaled (rot : D → D) (φ : A →* R) (ξ : D → A) (e : D) (s : R × R) : Fin 2 → R :=
  ![φ (ξ (rot (rot e))) * s.1, φ (ξ (rot e)) * s.2]

/-- A square can be moved to the other side. -/
theorem eq_mul_inv_mul_inv {z p q : A} (h : z ^ 2 * p = q) : p = q * z⁻¹ * z⁻¹ := by
  rw [← h, sq, mul_comm (z * z) p, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_right]

/-- One step of a strip in the rescaled states. -/
theorem exists_turnMatrix_step (hrot : ∀ d, rot (rot (rot d)) = d)
    (hglue : ∀ d, ξ (glue d) = ξ d)
    (hζ : ∀ d, ζ (glue d) ^ 2 * (ξ (rot (rot d)) * ξ (rot (rot (glue d)))) =
      ξ (rot d) * ξ (rot (glue d))) (e : D) (b : Bool) :
    ∃ ν : A, ν ^ 2 * (ξ (rot (rot e)) * ξ (rot e)) =
        ξ (rot (rot (stripNext rot glue e b))) * ξ (rot (stripNext rot glue e b)) *
          (ξ e * ξ (stripNext rot glue e b)) ∧
      ∀ s : R × R, rescaled rot φ ξ (stripNext rot glue e b)
          (stripStep rot glue (fun d => φ (ξ d)) (fun _ => 1) e b s) =
        φ ν • (turnMatrix φ (ζ (stripNext rot glue e b)) b *ᵥ rescaled rot φ ξ e s) := by
  cases b with
  | false =>
    rw [show stripNext rot glue e false = glue (rot e) from rfl]
    have h := hζ (rot e)
    rw [hrot] at h
    set z := ζ (glue (rot e))
    set a := ξ (rot e)
    set c := ξ (rot (rot e))
    set a' := ξ (rot (glue (rot e)))
    set c' := ξ (rot (rot (glue (rot e))))
    set ν := a' * z⁻¹ with hν
    have h₁ : c' * ξ e = ν * z⁻¹ * c := by
      rw [hν, mul_comm c', eq_mul_inv_mul_inv h]; ac_rfl
    have h₂ : a' = ν * z := by rw [hν, inv_mul_cancel_right]
    refine ⟨ν, ?_, fun s => ?_⟩
    · calc ν ^ 2 * (c * a) = (ν * z) * (ν * z⁻¹ * c) * a := by
            rw [sq, show ν * z * (ν * z⁻¹ * c) = ν * ν * c * (z * z⁻¹) by ac_rfl, mul_inv_cancel]
            simp [mul_assoc]
        _ = a' * (c' * ξ e) * a := by rw [← h₁, ← h₂]
        _ = _ := by rw [show ξ (glue (rot e)) = a from hglue _]; ac_rfl
    · have k₁ := congrArg φ h₁
      have k₂ := congrArg φ h₂
      simp only [map_mul] at k₁ k₂
      ext i
      fin_cases i
      · simp [rescaled, turnMatrix, stripStep]
        linear_combination s.1 * k₁
      · simp [rescaled, turnMatrix, stripStep]
        linear_combination (φ c * s.1 + φ a * s.2) * k₂
  | true =>
    rw [show stripNext rot glue e true = glue (rot (rot e)) from rfl]
    have h := hζ (rot (rot e))
    rw [hrot, hrot] at h
    set z := ζ (glue (rot (rot e)))
    set a := ξ (rot e)
    set c := ξ (rot (rot e))
    set a' := ξ (rot (glue (rot (rot e))))
    set c' := ξ (rot (rot (glue (rot (rot e)))))
    set ν := c' * z with hν
    have h₁ : c' = ν * z⁻¹ := by rw [hν, mul_inv_cancel_right]
    have h₂ : a' * ξ e = ν * z * a := by
      rw [mul_comm a', ← h, hν, sq]; ac_rfl
    refine ⟨ν, ?_, fun s => ?_⟩
    · calc ν ^ 2 * (c * a) = (ν * z⁻¹) * (ν * z * a) * c := by
            rw [sq, show ν * z⁻¹ * (ν * z * a) = ν * ν * a * (z⁻¹ * z) by ac_rfl, inv_mul_cancel]
            simp [mul_assoc, mul_comm, mul_left_comm]
        _ = c' * (a' * ξ e) * c := by rw [← h₂, ← h₁]
        _ = _ := by rw [show ξ (glue (rot (rot e))) = c from hglue _]; ac_rfl
    · have k₁ := congrArg φ h₁
      have k₂ := congrArg φ h₂
      simp only [map_mul] at k₁ k₂
      ext i
      fin_cases i
      · simp [rescaled, turnMatrix, stripStep]
        linear_combination (φ c * s.1 + φ a * s.2) * k₁
      · simp [rescaled, turnMatrix, stripStep]
        linear_combination s.2 * k₂

/-- The steps of a list in the rescaled states. -/
theorem exists_turnMatrices (hrot : ∀ d, rot (rot (rot d)) = d)
    (hglue : ∀ d, ξ (glue d) = ξ d)
    (hζ : ∀ d, ζ (glue d) ^ 2 * (ξ (rot (rot d)) * ξ (rot (rot (glue d)))) =
      ξ (rot d) * ξ (rot (glue d))) (e : D) (l : List Bool) :
    ∃ μ : A, μ ^ 2 * (ξ (rot (rot e)) * ξ (rot e)) * ξ e =
        ξ (rot (rot (stripEnd rot glue e l))) * ξ (rot (stripEnd rot glue e l)) *
          ξ (stripEnd rot glue e l) * (((stripDarts rot glue e l).take l.length).map ξ).prod ^ 2 ∧
      ∀ s : R × R, rescaled rot φ ξ (stripEnd rot glue e l)
          (stripState rot glue (fun d => φ (ξ d)) (fun _ => 1) e l s) =
        φ μ • ((turnMatrices φ rot glue ζ e l).reverse.prod *ᵥ rescaled rot φ ξ e s) := by
  induction l generalizing e with
  | nil =>
    exact ⟨1, by simp [stripEnd, stripDarts],
      fun s => by simp [stripEnd, stripState, turnMatrices]⟩
  | cons b l ih =>
    obtain ⟨ν, hν, hstep⟩ := exists_turnMatrix_step (φ := φ) hrot hglue hζ e b
    obtain ⟨μ, hμ, hrec⟩ := ih (stripNext rot glue e b)
    refine ⟨μ * ν, ?_, fun s => ?_⟩
    · rw [stripEnd, stripDarts, List.length_cons, List.take_succ_cons, List.map_cons,
        List.prod_cons, mul_pow]
      calc μ ^ 2 * ν ^ 2 * (ξ (rot (rot e)) * ξ (rot e)) * ξ e
          = μ ^ 2 * (ν ^ 2 * (ξ (rot (rot e)) * ξ (rot e))) * ξ e := by ac_rfl
        _ = μ ^ 2 * (ξ (rot (rot (stripNext rot glue e b))) * ξ (rot (stripNext rot glue e b))) *
            ξ (stripNext rot glue e b) * (ξ e * ξ e) := by rw [hν]; ac_rfl
        _ = _ := by rw [hμ, mul_pow, ← sq (ξ e)]; ac_rfl
    · rw [stripEnd, stripState, hrec, hstep, turnMatrices, List.reverse_cons, List.prod_append,
        List.prod_singleton, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, map_mul]

/-- **The sum of a band without coefficients is the product of the crossed sides times the trace
of the word of its turns.** -/
theorem bandSum_eq_mul_trace (hA : Function.Injective fun a : A => a ^ 2)
    (hrot : ∀ d, rot (rot (rot d)) = d) (hglue : ∀ d, ξ (glue d) = ξ d)
    (hζ : ∀ d, ζ (glue d) ^ 2 * (ξ (rot (rot d)) * ξ (rot (rot (glue d)))) =
      ξ (rot d) * ξ (rot (glue d))) (e : D) (l : List Bool) (he : stripEnd rot glue e l = e) :
    bandSum rot glue (fun d => φ (ξ d)) (fun _ => 1) e l =
      φ (((stripDarts rot glue e l).take l.length).map ξ).prod *
        (turnMatrices φ rot glue ζ e l).reverse.prod.trace := by
  obtain ⟨μ, hμ, hW⟩ := exists_turnMatrices (φ := φ) hrot hglue hζ e l
  rw [he] at hμ hW
  obtain rfl : μ = (((stripDarts rot glue e l).take l.length).map ξ).prod := by
    refine hA (mul_left_cancel (a := ξ (rot (rot e)) * ξ (rot e) * ξ e) ?_)
    calc ξ (rot (rot e)) * ξ (rot e) * ξ e * μ ^ 2
        = μ ^ 2 * (ξ (rot (rot e)) * ξ (rot e)) * ξ e := by ac_rfl
      _ = _ := hμ
  have hunit : ∀ (a : A) (r : R), φ a⁻¹ * (φ a * r) = r := fun a r => by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  generalize φ (((stripDarts rot glue e l).take l.length).map ξ).prod = P at hW ⊢
  generalize (turnMatrices φ rot glue ζ e l).reverse.prod = W at hW ⊢
  have h0 := congrFun (hW (1, 0)) 0
  have h1 := congrFun (hW (0, 1)) 1
  simp [rescaled, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [bandSum, Matrix.trace_fin_two, mul_add]
  linear_combination φ (ξ (rot (rot e)))⁻¹ * h0 + φ (ξ (rot e))⁻¹ * h1 -
    (stripState rot glue (fun d => φ (ξ d)) (fun _ => 1) e l (1, 0)).1 *
      hunit (ξ (rot (rot e))) 1 -
    (stripState rot glue (fun d => φ (ξ d)) (fun _ => 1) e l (0, 1)).2 * hunit (ξ (rot e)) 1 +
    P * W 0 0 * hunit (ξ (rot (rot e))) 1 + P * W 1 1 * hunit (ξ (rot e)) 1

/-- The trace of a product is the sum over the cyclic sequences of indices. -/
theorem trace_prod_reverse_ofFn {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} (M : Fin (n + 1) → Matrix ι ι R),
      (List.ofFn M).reverse.prod.trace = ∑ σ : Fin (n + 1) → ι, ∏ k, M k (σ k) (σ (k - 1)) := by
  intro n M
  have key : ∀ {m : ℕ} (M : Fin m → Matrix ι ι R) (i j : ι), (List.ofFn M).reverse.prod i j =
      ∑ σ : Fin (m + 1) → ι,
        if σ 0 = j ∧ σ (Fin.last m) = i then ∏ k, M k (σ k.succ) (σ k.castSucc) else 0 := by
    intro m
    induction m with
    | zero =>
      intro M i j
      rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
      simp [Matrix.one_apply, eq_comm, ite_and]
    | succ m ih =>
      intro M i j
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
        Matrix.mul_apply, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm (γ := ι)]
      simp only [ih, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ,
        Fin.prod_univ_succ, Fin.castSucc_zero, ← Fin.succ_castSucc, ite_and,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs with h <;> simp [mul_comm]
  simp only [Matrix.trace, Matrix.diag, key]
  rw [Finset.sum_comm, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, ite_and,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.prod_congr rfl fun k _ => congrArg (M k (τ k)) ?_
  induction k using Fin.cases with
  | zero =>
    simpa using congrArg τ (Fin.ext (by simp) : Fin.last n = 0 - 1)
  | succ k =>
    simpa using congrArg τ (Fin.ext (by simp [Fin.coe_sub_one]) : k.castSucc = k.succ - 1)

end Cluster.Farey

end
