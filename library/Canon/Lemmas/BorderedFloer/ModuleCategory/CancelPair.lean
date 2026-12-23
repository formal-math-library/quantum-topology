/-
Cancelling a pair of generators of a type D structure.
-/
import Canon.BorderedFloer.TypeDStructure
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Cancelling a pair of generators

Let `p` and `q` be cycles of the algebra, `p` from the idempotent `t` to `s` and `q` back, with
`p * q = 0`.  Take three generators with the coefficients `p` from the first to the second, `q` from
the second to the third and the idempotent `t` from the first to the third.  The first and the third
cancel, and the second remains with the coefficient `q * p` in itself.

## Main definitions

* `BorderedFloer.TypeDStructure.IsCyclePair.triangle`: the structure with three generators.
* `BorderedFloer.TypeDStructure.IsCyclePair.loop`: the structure with one generator.

## Main results

* `BorderedFloer.TypeDStructure.IsCyclePair.loop_isHomotopyEquivalent_triangle`
-/

namespace BorderedFloer.TypeDStructure

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]

/-- Two cycles from the idempotent `t` to `s` and back, with the first product zero. -/
structure IsCyclePair (D : GroundedDGA A I) (s t : I) (p q : A) : Prop where
  /-- The first cycle starts at `t`. -/
  ι_mul_left : D.ι t * p = p
  /-- It ends at `s`. -/
  left_mul_ι : p * D.ι s = p
  /-- The second cycle starts at `s`. -/
  ι_mul_right : D.ι s * q = q
  /-- It ends at `t`. -/
  right_mul_ι : q * D.ι t = q
  /-- The first is a cycle. -/
  d_left : D.d p = 0
  /-- The second is a cycle. -/
  d_right : D.d q = 0
  /-- The first followed by the second is zero. -/
  mul_eq_zero : p * q = 0

namespace IsCyclePair

variable {D : GroundedDGA A I} {s t : I} {p q : A} (h : IsCyclePair D s t p q)
include h

/-- One generator with the coefficient `q * p` in itself. -/
def loop : TypeDStructure D where
  Gen := Fin 1
  idem _ := s
  δ := !![q * p]
  idem_mul_δ_mul_idem x y := by
    fin_cases x; fin_cases y
    simp [mul_assoc, h.left_mul_ι, ← mul_assoc (D.ι s) q, h.ι_mul_right]
  relation := by
    ext x y
    fin_cases x; fin_cases y
    simp [D.d_mul, h.d_left, h.d_right, mul_assoc, ← mul_assoc p q, h.mul_eq_zero]

/-- Its coefficient. -/
theorem loop_δ : h.loop.δ (0 : Fin 1) (0 : Fin 1) = q * p := rfl

/-- Three generators with `p` and `q` one after the other and the idempotent from the first to the
third. -/
def triangle : TypeDStructure D where
  Gen := Fin 3
  idem := ![t, s, t]
  δ := !![0, p, D.ι t; 0, 0, q; 0, 0, 0]
  idem_mul_δ_mul_idem x y := by
    fin_cases x <;> fin_cases y <;>
      simp [h.ι_mul_left, h.left_mul_ι, h.ι_mul_right, h.right_mul_ι, D.ι_mul_ι]
  relation := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [h.mul_eq_zero, h.d_left, h.d_right, D.d_ι]

/-- **The first and the third generator cancel.** -/
theorem loop_isHomotopyEquivalent_triangle : h.loop.IsHomotopyEquivalent h.triangle := by
  have hs : D.ι s * D.ι s = D.ι s := by rw [D.ι_mul_ι, if_pos rfl]
  have ht : D.ι t * D.ι t = D.ι t := by rw [D.ι_mul_ι, if_pos rfl]
  let L : Matrix (Fin 1) (Fin 1) A := !![q * p]
  let T : Matrix (Fin 3) (Fin 3) A := !![0, p, D.ι t; 0, 0, q; 0, 0, 0]
  let f : Matrix (Fin 1) (Fin 3) A := !![q, D.ι s, 0]
  let g : Matrix (Fin 3) (Fin 1) A := !![0; D.ι s; p]
  let k : Matrix (Fin 3) (Fin 3) A := !![0, 0, 0; 0, 0, 0; D.ι t, 0, 0]
  have e₁ : L * f + f * T + f.map D.d = 0 := by
    ext x y
    fin_cases x; fin_cases y <;> simp [L, T, f, mul_assoc, h.mul_eq_zero, h.d_right, D.d_ι,
      h.left_mul_ι, h.right_mul_ι, h.ι_mul_right, ZModModule.add_self]
  have e₂ : T * g + g * L + g.map D.d = 0 := by
    ext x y
    fin_cases y; fin_cases x <;> simp [L, T, g, h.d_left, D.d_ι, ← mul_assoc, h.mul_eq_zero,
      h.left_mul_ι, h.ι_mul_left, h.ι_mul_right, ZModModule.add_self]
  have e₃ : f * g - Matrix.diagonal (fun _ => D.ι s) = L * 0 + 0 * L +
      (0 : Matrix (Fin 1) (Fin 1) A).map D.d := by
    ext x y
    fin_cases x; fin_cases y
    simp [f, g, hs]
  have e₄ : g * f - Matrix.diagonal (fun x => D.ι ((![t, s, t] : Fin 3 → I) x)) =
      T * k + k * T + k.map D.d := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [T, f, g, k, hs, ht, D.d_ι, h.left_mul_ι, h.ι_mul_left,
      h.right_mul_ι, h.ι_mul_right, h.mul_eq_zero, ZModModule.neg_eq_self]
  refine ⟨f, g, ⟨fun x y => ?_, e₁⟩, ⟨fun x y => ?_, e₂⟩, ⟨0, fun x y => ?_, e₃⟩,
    ⟨k, fun x y => ?_, e₄⟩⟩
  · change D.ι s * f x y * D.ι ((![t, s, t] : Fin 3 → I) y) = f x y
    fin_cases x; fin_cases y <;> simp [f, hs, h.right_mul_ι, h.ι_mul_right]
  · change D.ι ((![t, s, t] : Fin 3 → I) x) * g x y * D.ι s = g x y
    fin_cases y; fin_cases x <;> simp [g, hs, h.left_mul_ι, h.ι_mul_left]
  · simp
  · change D.ι ((![t, s, t] : Fin 3 → I) x) * k x y * D.ι ((![t, s, t] : Fin 3 → I) y) = k x y
    fin_cases x <;> fin_cases y <;> simp [k, ht]

end IsCyclePair

end BorderedFloer.TypeDStructure
