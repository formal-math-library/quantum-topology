/-
The iterated structure maps of a type D structure.
-/
import Canon.BorderedFloer.TypeDStructure
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The maps `δ_k` of a type D structure

The maps `δ_k` of a type D structure are given by a sum over paths. They are the maps of the usual
recursion: `δ_0` is the identity, and `δ_{k+1}` is `δ_k` followed by `δ¹`.

* `BorderedFloer.TypeDStructure.eq_iterate_iff`: **the recursion.**
-/

open TensorProduct

namespace BorderedFloer.TypeDStructure

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} (N : TypeDStructure D)

/-- The map `δ_0` is the identity. -/
theorem iterate_zero_eq (x y : N.Gen) : N.iterate 0 x y =
    if x = y then PiTensorProduct.tprod (ZMod 2) Fin.elim0 else 0 := by
  rw [iterate, Fintype.sum_eq_single fun _ => x]
  · exact if_congr (by simp) (congrArg _ (Subsingleton.elim _ _)) rfl
  · exact fun w hw => if_neg fun h => hw (funext fun i => by rw [Fin.fin_one_eq_zero i, ← h.1])

/-- The map `δ_{k+1}` is `δ_k` followed by `δ¹`. -/
theorem iterate_succ_eq (k : ℕ) (x z : N.Gen) : N.iterate (k + 1) x z = ∑ y,
    TensorPower.mulEquiv
      (N.iterate k x y ⊗ₜ PiTensorProduct.tprod (ZMod 2) fun _ : Fin 1 => N.δ y z) := by
  have h (w : Fin (k + 1) → N.Gen) : (PiTensorProduct.tprod (ZMod 2) fun j : Fin (k + 1) =>
      N.δ (Fin.snoc (α := fun _ => N.Gen) w z j.castSucc)
        (Fin.snoc (α := fun _ => N.Gen) w z j.succ)) =
      TensorPower.mulEquiv ((PiTensorProduct.tprod (ZMod 2) fun j : Fin k =>
        N.δ (w j.castSucc) (w j.succ)) ⊗ₜ
          PiTensorProduct.tprod (ZMod 2) fun _ : Fin 1 => N.δ (w (Fin.last k)) z) := by
    refine .trans (congrArg _ (funext fun j => ?_)) (TensorPower.tprod_mul_tprod (ZMod 2) _ _).symm
    rw [Fin.append_right_eq_snoc]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have h₀ (w : Fin (k + 1) → N.Gen) (y : N.Gen) :
      Fin.snoc (α := fun _ => N.Gen) w y 0 = w 0 := Fin.snoc_castSucc (i := 0) ..
  rw [iterate, ← (Fin.snocEquiv fun _ => N.Gen).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single z]
  · simp only [iterate, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, and_true, h₀, h,
      TensorProduct.sum_tmul, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_eq_single (w (Fin.last k)) fun y hy => ?_]
    · split_ifs <;> simp_all
    · rw [if_neg fun h => hy h.2.symm, TensorProduct.zero_tmul, map_zero]
  · exact fun y hy => Finset.sum_eq_zero fun w _ => if_neg fun h => hy (by simpa using h.2)

/-- **The maps `δ_k`** are those with `δ_0` the identity and `δ_{k+1}` the map `δ_k` followed by
`δ¹`. -/
theorem eq_iterate_iff {T : ∀ k : ℕ, N.Gen → N.Gen → ⨂[ZMod 2] _ : Fin k, A} :
    T = N.iterate ↔
      (∀ x y, T 0 x y = if x = y then PiTensorProduct.tprod (ZMod 2) Fin.elim0 else 0) ∧
        ∀ k x z, T (k + 1) x z = ∑ y, TensorPower.mulEquiv
          (T k x y ⊗ₜ PiTensorProduct.tprod (ZMod 2) fun _ : Fin 1 => N.δ y z) := by
  refine ⟨fun h => h ▸ ⟨N.iterate_zero_eq, N.iterate_succ_eq⟩, fun ⟨h₀, h₁⟩ => funext fun k => ?_⟩
  induction k with
  | zero => exact funext₂ fun x y => (h₀ x y).trans (N.iterate_zero_eq x y).symm
  | succ k ih => exact funext₂ fun x z => by rw [h₁, ih, iterate_succ_eq]

end BorderedFloer.TypeDStructure
