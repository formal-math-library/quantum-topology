/-
The hyperplanes removed from the complexification, and the free action on what is left.
-/
import Canon.Lemmas.Checks.Coxeter.ComplexOrbitSpace
import Canon.Lemmas.Coxeter.Deligne.Cover
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The hyperplanes `H_r` and the free action on their complement

Paris' survey removes from `V_ℂ` the subspaces `ℂ ⊗ H_r`, where `H_r` is the *hyperplane* of `V`
that the reflection `r` fixes, and states that a finite Coxeter group acts freely on what is left.

## Main results

* `Checks.ReflectionHyperplanes.finrank_mirror`: the vectors fixed by a reflection form a
  hyperplane.
* `Checks.ReflectionHyperplanes.eq_one_of_complexAction_eq`: the action on the complement of the
  complexified hyperplanes is free.
-/

open scoped TensorProduct
open Checks.ComplexOrbitSpace

namespace Checks.ReflectionHyperplanes

variable {B : Type*} (M : CoxeterMatrix B)

/-- The vectors fixed by a reflection form a hyperplane. -/
theorem finrank_mirror [Fintype B] {r : M.Group} (hr : M.toCoxeterSystem.IsReflection r) :
    Module.finrank ℝ (mirror M r) + 1 = Fintype.card B := by
  classical
  obtain ⟨w, s, rfl⟩ := hr
  let f : Module.Dual ℝ (B → ℝ) :=
    LinearMap.proj s ∘ₗ M.toDualCoords ∘ₗ M.titsRepresentation w⁻¹
  have hf : f ≠ 0 := fun h => by
    simpa [f, M.toDualCoords_apply, Pi.single_apply, M.geometricCartanMatrix_self] using
      LinearMap.congr_fun h (M.titsRepresentation w (Pi.single s 1))
  have hs (y : B → ℝ) : M.titsRepresentation (M.simple s) y = y ↔ M.toDualCoords y s = 0 := by
    simp [funext_iff, M.titsRepresentation_simple_apply', M.toDualCoords_apply]
  have hker : mirror M (w * M.toCoxeterSystem.simple s * w⁻¹) = LinearMap.ker f := by
    ext x
    change _ ↔ M.toDualCoords (M.titsRepresentation w⁻¹ x) s = 0
    rw [← hs, mirror, LinearMap.mem_eqLocus, M.toCoxeterSystem_simple, map_mul, map_mul]
    constructor <;> intro h
    · simpa [← Module.End.mul_apply, ← map_mul, ← mul_assoc] using
        congrArg (M.titsRepresentation w⁻¹) h
    · rw [Module.End.mul_apply, Module.End.mul_apply, h, ← Module.End.mul_apply, ← map_mul]
      simp
  rw [hker, Module.Dual.finrank_ker_add_one_of_ne_zero hf, Module.finrank_fintype_fun_eq_card]

/-- A finite Coxeter group acts freely on the complement of the complexified hyperplanes. -/
theorem eq_one_of_complexAction_eq [Finite B] [Finite M.Group] {z : ℂ ⊗[ℝ] (B → ℝ)}
    (hz : z ∈ complement M) {w : M.Group} (hw : complexAction M.titsRepresentation w z = z) :
    w = 1 := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨p, rfl⟩ := (ofParts (B → ℝ)).surjective z
  rw [complexAction_ofParts, (ofParts (B → ℝ)).injective.eq_iff] at hw
  refine M.eq_one_of_pairAct_eq ((M.mem_complexArrangementComplement_iff p).1
    ((add_mem_complement_iff M p.1 p.2).1 hz)) ?_
  simp only [CoxeterMatrix.pairAct, ← M.dualCoordsEquiv_titsRepresentation]
  exact congrArg (Prod.map M.dualCoordsEquiv M.dualCoordsEquiv) hw

end Checks.ReflectionHyperplanes
