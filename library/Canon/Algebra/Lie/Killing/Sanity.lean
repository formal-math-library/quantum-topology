import Canon.Algebra.Lie.Killing
import Canon.Algebra.Lie.TraceForm
import Canon.Lemmas.Lie.Sl2AdTrace
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Killing form

The Killing form is Mathlib's `killingForm`, the trace form of the adjoint representation; it is
symmetric and invariant, and non-degenerate on a simple Lie algebra over a field of characteristic
zero.  On `sl₂` it is `κ(x, y) = 4 tr(x y)`, with `κ(h, h) = 8` and `κ(e, f) = 4`.  It vanishes on
abelian Lie algebras, and on `gl₂` the identity matrix lies in its radical.
-/

namespace LieAlgebra.KillingSanity

section General

variable (k g : Type*) [CommRing k] [LieRing g] [LieAlgebra k g]

/-- The Killing form is Mathlib's `killingForm`. -/
theorem killing_eq_killingForm : killing k g = killingForm k g :=
  LinearMap.ext fun x => LinearMap.ext fun y => (killingForm_apply_apply k g x y).symm

/-- The Killing form is the trace form `(x, y) ↦ tr(ρ(x) ∘ ρ(y))` of the adjoint
representation. -/
theorem killing_eq_traceForm_adjoint : killing k g = LieModule.traceForm k g g :=
  killing_eq_killingForm k g

/-- The Killing form is symmetric. -/
theorem killing_comm (x y : g) : killing k g x y = killing k g y x := by
  rw [killing_eq_traceForm_adjoint]
  exact LieModule.traceForm_comm k g g x y

/-- The Killing form is invariant: `κ([x, y], z) = κ(x, [y, z])`. -/
theorem killing_lie_apply (x y z : g) : killing k g ⁅x, y⁆ z = killing k g x ⁅y, z⁆ := by
  rw [killing_eq_traceForm_adjoint]
  exact LieModule.traceForm_apply_lie_apply k g g x y z

/-- The Killing form is symmetric and invariant. -/
theorem killing_isSymm_and_lieInvariant :
    (killing k g).IsSymm ∧ (killing k g).lieInvariant g := by
  rw [killing_eq_traceForm_adjoint]
  exact ⟨⟨fun x y => LieModule.traceForm_comm k g g x y⟩, LieModule.traceForm_lieInvariant k g g⟩

/-- On an abelian Lie algebra every `ad x` is zero, so the Killing form vanishes. -/
theorem killing_eq_zero_of_isLieAbelian [IsLieAbelian g] : killing k g = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have hx : ad k g x = 0 := LinearMap.ext fun z => by
    rw [ad_apply, LinearMap.zero_apply]
    exact trivial_lie_zero g g x z
  show LinearMap.trace k g (ad k g x ∘ₗ ad k g y) = 0
  rw [hx, LinearMap.zero_comp, map_zero]

end General

section Simple

variable (k g : Type*) [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsSimple k g]

/-- On a simple finite-dimensional Lie algebra over a field of characteristic zero the Killing
form is non-degenerate. -/
theorem killing_nondegenerate : (killing k g).Nondegenerate := by
  rw [killing_eq_killingForm]
  exact IsKilling.killingForm_nondegenerate k g

/-- Non-degeneracy spelled out: if `κ(x, y) = 0` for every `y` then `x = 0`. -/
theorem eq_zero_of_killing_eq_zero (x : g) (h : ∀ y, killing k g x y = 0) : x = 0 :=
  (killing_nondegenerate k g).1 x h

end Simple

section SlTwo

open SpecialLinear

/-- On `sl₂` the Killing form is `κ(x, y) = 4 tr(x y)`. -/
theorem killing_sl_two_apply {R : Type*} [CommRing R] (x y : sl (Fin 2) R) :
    killing R (sl (Fin 2) R) x y = 4 * Matrix.trace (x.val * y.val) := by
  show LinearMap.trace R _ (ad R _ x ∘ₗ ad R _ y) = _
  rw [trace_ad_comp_ad_sl_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, sl_two_apply_one_one x, sl_two_apply_one_one y]
  ring

/-- For `h = E₁₁ − E₂₂` in `sl₂(ℚ)`: `κ(h, h) = 8`. -/
theorem killing_sl_two_h_h :
    killing ℚ (sl (Fin 2) ℚ) (singleSubSingle 0 1 1) (singleSubSingle 0 1 1) = 8 := by
  rw [killing_sl_two_apply]
  simp [val_singleSubSingle, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- For `e = E₁₂` and `f = E₂₁` in `sl₂(ℚ)`: `κ(e, f) = 4`, while `κ(e, e) = 0` and
`κ(h, e) = 0`. -/
theorem killing_sl_two_e_f :
    killing ℚ (sl (Fin 2) ℚ) (single 0 1 (by decide) 1) (single 1 0 (by decide) 1) = 4 ∧
      killing ℚ (sl (Fin 2) ℚ) (single 0 1 (by decide) 1) (single 0 1 (by decide) 1) = 0 ∧
      killing ℚ (sl (Fin 2) ℚ) (singleSubSingle 0 1 1) (single 0 1 (by decide) 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [killing_sl_two_apply] <;>
    simp [val_single, val_singleSubSingle, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The Killing form of `sl₂(ℚ)` is non-degenerate (not proved here), computed on `h`, `e`, `f`. -/
theorem eq_zero_of_killing_sl_two_eq_zero (x : sl (Fin 2) ℚ)
    (hx : ∀ y, killing ℚ (sl (Fin 2) ℚ) x y = 0) : x = 0 := by
  have h1 := hx (singleSubSingle 0 1 1)
  have h2 := hx (single 0 1 (by decide) 1)
  have h3 := hx (single 1 0 (by decide) 1)
  rw [killing_sl_two_apply] at h1 h2 h3
  have h11 := sl_two_apply_one_one x
  simp [val_single, val_singleSubSingle, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, h11] at h1 h2 h3
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11] <;> linarith

end SlTwo

section GlTwo

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On the Lie algebra `gl₂(ℚ)` of all `2 × 2` matrices, which is not simple, the identity matrix
pairs to zero with everything: the Killing form is degenerate. -/
theorem killing_matrix_one_left (y : Matrix (Fin 2) (Fin 2) ℚ) :
    killing ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1 y = 0 := by
  have h1 : ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1 = 0 :=
    LinearMap.ext fun z => by simp [LieRing.of_associative_ring_bracket]
  show LinearMap.trace ℚ _ (ad ℚ _ (1 : Matrix (Fin 2) (Fin 2) ℚ) ∘ₗ ad ℚ _ y) = 0
  rw [h1, LinearMap.zero_comp, map_zero]

theorem not_nondegenerate_killing_matrix :
    ¬ (killing ℚ (Matrix (Fin 2) (Fin 2) ℚ)).Nondegenerate := by
  intro h
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := h.1 1 killing_matrix_one_left
  exact one_ne_zero h1

end GlTwo

end LieAlgebra.KillingSanity
