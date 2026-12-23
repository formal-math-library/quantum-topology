import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Halves
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Module

/-!
# Combinations of two vectors of frames

Two vectors of a frame replaced by two combinations of them, the four coefficients with nonzero
determinant, give a frame of the same space.  So such a change is an automorphism of framed
bordisms.

## Main definitions

* `CobordismProgram.Walls.pairTurned a b c w`: the changed frame.
* `CobordismProgram.Walls.pairTurn n a b c`: the change of framed bordisms.

## Main results

* `CobordismProgram.Walls.isIso_pairTurn`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism
open CobordismLow.Opens (fieldBord fieldBordMap value)

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ} (a b : Fin n) (c : Matrix (Fin 2) (Fin 2) ℝ)

/-- **Two vectors replaced by combinations of them.** -/
def pairTurned (w : Fin n → Ambient n) : Fin n → Ambient n :=
  Function.update (Function.update w a (c 0 0 • w a + c 0 1 • w b)) b (c 1 0 • w a + c 1 1 • w b)

/-- The others stay. -/
theorem pairTurned_of_ne {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) (w : Fin n → Ambient n) :
    pairTurned a b c w i = w i := by
  rw [pairTurned, Function.update_of_ne hb, Function.update_of_ne ha]

/-- The second. -/
theorem pairTurned_right (w : Fin n → Ambient n) :
    pairTurned a b c w b = c 1 0 • w a + c 1 1 • w b :=
  Function.update_self _ _ _

variable {a b} (hab : a ≠ b)

include hab in
/-- The first. -/
theorem pairTurned_left (w : Fin n → Ambient n) :
    pairTurned a b c w a = c 0 0 • w a + c 0 1 • w b := by
  rw [pairTurned, Function.update_of_ne hab, Function.update_self]

include hab in
/-- Changes compose as matrices. -/
theorem pairTurned_pairTurned (c' : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → Ambient n) :
    pairTurned a b c' (pairTurned a b c w) = pairTurned a b (c' * c) w := by
  funext i
  rcases eq_or_ne i b with rfl | hb
  · simp only [pairTurned_right, pairTurned_left _ hab, Matrix.mul_apply, Fin.sum_univ_two]
    module
  rcases eq_or_ne i a with rfl | ha
  · simp only [pairTurned_left _ hab, pairTurned_right, Matrix.mul_apply, Fin.sum_univ_two]
    module
  · simp only [pairTurned_of_ne _ _ _ ha hb]

include hab in
/-- The identity matrix changes nothing. -/
theorem pairTurned_one (w : Fin n → Ambient n) : pairTurned a b 1 w = w := by
  funext i
  rcases eq_or_ne i b with rfl | hb
  · simp [pairTurned_right]
  rcases eq_or_ne i a with rfl | ha
  · simp [pairTurned_left _ hab]
  · exact pairTurned_of_ne _ _ _ ha hb w

variable {c}

include hab in
/-- **Changed frames are frames.** -/
theorem isAdmissible_pairTurned (hc : c.det ≠ 0) (W : Submodule ℝ (Ambient n))
    (w : Fin n → Ambient n) (h : (frameType n n).IsAdmissible W w) :
    (frameType n n).IsAdmissible W (pairTurned a b c w) := by
  have hW : ∀ (e : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin n → Ambient n) (U : Submodule ℝ (Ambient n)),
      (∀ i, v i ∈ U) → ∀ i, pairTurned a b e v i ∈ U := fun e v U hv i ↦ by
    rcases eq_or_ne i b with rfl | hb
    · exact pairTurned_right a i e v ▸ add_mem (U.smul_mem _ (hv a)) (U.smul_mem _ (hv i))
    rcases eq_or_ne i a with rfl | ha
    · exact pairTurned_left e hab v ▸ add_mem (U.smul_mem _ (hv i)) (U.smul_mem _ (hv b))
    · exact pairTurned_of_ne a b e ha hb v ▸ hv i
  refine ⟨linearIndependent_iff_card_le_finrank_span.2 ?_, hW c w W h.2⟩
  have := FiniteDimensional.span_of_finite ℝ (finite_range (pairTurned a b c w))
  refine (linearIndependent_iff_card_le_finrank_span.1 h.1).trans (Submodule.finrank_mono ?_)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have e : pairTurned a b c⁻¹ (pairTurned a b c w) = w := by
    rw [pairTurned_pairTurned _ hab, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hc),
      pairTurned_one hab]
  have hs := hW c⁻¹ (pairTurned a b c w) _ (fun j ↦ Submodule.subset_span (mem_range_self j)) i
  rwa [e] at hs

variable (a b c)

/-- The change depends continuously on the matrix and the frame. -/
theorem continuous_pairTurned :
    Continuous fun z : Matrix (Fin 2) (Fin 2) ℝ × (Fin n → Ambient n) ↦
      pairTurned a b z.1 z.2 := by
  have hm : ∀ i j, Continuous fun z : Matrix (Fin 2) (Fin 2) ℝ × (Fin n → Ambient n) ↦ z.1 i j :=
    fun i j ↦ continuous_fst.matrix_elem i j
  have hv : ∀ i, Continuous fun z : Matrix (Fin 2) (Fin 2) ℝ × (Fin n → Ambient n) ↦ z.2 i :=
    fun i ↦ (continuous_apply i).comp continuous_snd
  exact (continuous_snd.update a (((hm 0 0).smul (hv a)).add ((hm 0 1).smul (hv b)))).update b
    (((hm 1 0).smul (hv a)).add ((hm 1 1).smul (hv b)))

/-- The change as a map of values. -/
def pairTurnValue : C((frameType n n).Value, (frameType n n).Value) :=
  ⟨pairTurned a b c, (continuous_pairTurned a b).comp (continuous_const.prodMk continuous_id)⟩

variable {a b c} (hc : c.det ≠ 0)

/-- **The change of framed bordisms.** -/
def pairTurn : fieldBord (frameType n n) ⟶ fieldBord (frameType n n) :=
  fieldBordMap (pairTurnValue a b c) (isAdmissible_pairTurned hab hc)

/-- **The change is invertible.** -/
theorem isIso_pairTurn : IsIso (pairTurn hab hc) := by
  have hc' : c⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hc
  refine ⟨pairTurn hab hc', ?_, ?_⟩ <;>
    refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦
      ConcreteCategory.hom_ext _ _ fun ρ ↦ ?_) <;>
    refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  all_goals
    let w : Fin n → Ambient n :=
      value (ρ : StructuredFamily (fieldStructure (frameType n n)) _ _ L.unop) ⟨p, hp'⟩
  · change pairTurned a b c⁻¹ (pairTurned a b c w) = w
    rw [pairTurned_pairTurned _ hab, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hc),
      pairTurned_one hab]
  · change pairTurned a b c (pairTurned a b c⁻¹ w) = w
    rw [pairTurned_pairTurned _ hab, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hc),
      pairTurned_one hab]

end CobordismProgram.Walls
