import Canon.BorderedFloer.TypeDStructure
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The iterated maps of a type D structure

The maps `δ_k` of a type D structure arise from `δ¹` one step at a time, and the structure is
bounded exactly when one of them vanishes.

* `BorderedFloer.TypeDStructure.iterate_succ`: `δ_{k+1}` is `δ_k` followed by `δ¹` on the
  generator that is reached.
* `BorderedFloer.TypeDStructure.isBounded_iff_exists_iterate_eq_zero`: boundedness.
-/

open scoped TensorProduct

namespace BorderedFloer.TypeDStructure

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

/-- The coefficients along a path that is prolonged by one step. -/
theorem coefficients_snoc (N : TypeDStructure D) {k : ℕ} (w : Fin (k + 1) → N.Gen) (y : N.Gen) :
    (fun j : Fin (k + 1) => N.δ (Fin.snoc (α := fun _ => N.Gen) w y j.castSucc)
        (Fin.snoc (α := fun _ => N.Gen) w y j.succ)) =
      Fin.append (fun j : Fin k => N.δ (w j.castSucc) (w j.succ)) fun _ : Fin 1 =>
        N.δ (w (Fin.last k)) y := by
  rw [Fin.append_right_eq_snoc]
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simp [← Fin.castSucc_succ]

/-- The map `δ_{k+1}` is `δ_k` followed by `δ¹` on the generator that is reached. -/
theorem iterate_succ (N : TypeDStructure D) (k : ℕ) (x y : N.Gen) :
    N.iterate (k + 1) x y = ∑ z, TensorPower.mulEquiv (R := ZMod 2) (M := A) (n := k) (m := 1)
      (N.iterate k x z ⊗ₜ PiTensorProduct.tprod (ZMod 2) fun _ => N.δ z y) := by
  have hsnoc (F : (Fin (k + 2) → N.Gen) → ⨂[ZMod 2] _ : Fin (k + 1), A) :
      ∑ w, F w = ∑ w : Fin (k + 1) → N.Gen, ∑ b, F (Fin.snoc (α := fun _ => N.Gen) w b) :=
    ((Fin.snocEquiv fun _ => N.Gen).sum_comp F).symm.trans (Fintype.sum_prod_type_right _)
  have hmul (a : Fin k → A) (b : Fin 1 → A) :
      TensorPower.mulEquiv (R := ZMod 2) (M := A) (n := k) (m := 1)
        (PiTensorProduct.tprod (ZMod 2) a ⊗ₜ PiTensorProduct.tprod (ZMod 2) b) =
        PiTensorProduct.tprod (ZMod 2) (Fin.append a b) := TensorPower.tprod_mul_tprod (ZMod 2) a b
  have hfirst (w : Fin (k + 1) → N.Gen) (b : N.Gen) :
      Fin.snoc (α := fun _ => N.Gen) w b 0 = w 0 := by simp
  have hlast (w : Fin (k + 1) → N.Gen) (b : N.Gen) :
      Fin.snoc (α := fun _ => N.Gen) w b (Fin.last (k + 1)) = b := by simp
  unfold iterate
  simp only [hsnoc, TensorProduct.sum_tmul, map_sum, hfirst, hlast]
  rw [Finset.sum_comm (s := (Finset.univ : Finset N.Gen))]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w 0 = x
  · simp only [h, true_and, TensorProduct.ite_tmul, apply_ite TensorPower.mulEquiv, map_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, coefficients_snoc, hmul]
  · simp [h]

/-- A type D structure is bounded exactly when one of the maps `δ_k` vanishes. -/
theorem isBounded_iff_exists_iterate_eq_zero (N : TypeDStructure D) :
    N.IsBounded ↔ ∃ n, ∀ x y, N.iterate n x y = 0 := by
  constructor
  · intro h
    choose n hn using h
    exact ⟨Finset.univ.sup n, fun x y => hn x _ (Finset.le_sup (Finset.mem_univ x)) y⟩
  · rintro ⟨n, hn⟩ x
    refine ⟨n, fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => exact hn x
    | succ k _ ih =>
      intro y
      rw [iterate_succ]
      exact Finset.sum_eq_zero fun z _ => by rw [ih, TensorProduct.zero_tmul, map_zero]

end BorderedFloer.TypeDStructure
