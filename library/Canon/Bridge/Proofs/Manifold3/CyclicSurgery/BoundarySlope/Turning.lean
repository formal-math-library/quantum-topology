/-
A path whose angle is off the angles of the loops of a set does not turn back into the set.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Turning back in a solid torus

An angle function on a space gives each path its change of angle, which only depends on the class
of the path with fixed ends.

## Main results

* `CyclicSurgery.angle_change_eq_of_homotopic`: homotopic paths change the angle alike.
-/

open Set
open scoped unitInterval Real

namespace CyclicSurgery

variable {Z : Type*} [TopologicalSpace Z] (θ : C(Z, Circle))

/-- Two paths with one class with fixed ends change a continuous angle by the same amount. -/
theorem angle_change_eq_of_homotopic {x y : Z} {η ζ : Path x y} (h : η.Homotopic ζ)
    (L L' : C(I, ℝ)) (hL : ∀ t, Circle.exp (L t) = θ (η t))
    (hL' : ∀ t, Circle.exp (L' t) = θ (ζ t)) : L 1 - L 0 = L' 1 - L' 0 := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (L 0) = Circle.exp (L' 0) by rw [hL, hL', η.source, ζ.source])
  let M : C(I, ℝ) := ⟨fun t => L' t + k * (2 * π), by fun_prop⟩
  have hM : ∀ t, Circle.exp (M t) = θ (ζ t) := fun t => by
    show Circle.exp (L' t + k * (2 * π)) = _
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hL']
  have cov := Circle.isCoveringMap_exp
  let γ : C(I, Circle) := θ.comp η.toContinuousMap
  let δ : C(I, Circle) := θ.comp ζ.toContinuousMap
  have hrel : γ.HomotopicRel δ {0, 1} := by
    obtain ⟨H⟩ := h
    exact ⟨H.compContinuousMap θ⟩
  have hγ : γ 0 = Circle.exp (L 0) := (hL 0).symm
  have hδ : δ 0 = Circle.exp (L 0) := by
    show θ (ζ 0) = _
    rw [hL 0, η.source, ζ.source]
  have e := cov.liftPath_apply_one_eq_of_homotopicRel hrel (L 0) hγ hδ
  have e1 : L = cov.liftPath γ (L 0) hγ :=
    (cov.eq_liftPath_iff' (Γ := L) hγ).2 ⟨funext hL, rfl⟩
  have e2 : M = cov.liftPath δ (L 0) hδ :=
    (cov.eq_liftPath_iff' (Γ := M) hδ).2 ⟨funext hM, by simp [M, hk]⟩
  rw [← e1, ← e2] at e
  have e' : L 1 = L' 1 + k * (2 * π) := e
  linarith

end CyclicSurgery
