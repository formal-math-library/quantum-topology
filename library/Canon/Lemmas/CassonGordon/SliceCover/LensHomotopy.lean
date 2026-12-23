/-
The rotation of the sphere of `ℂ²` defining a lens space is homotopic to the identity.
-/
import Canon.Lemmas.CassonGordon.SliceCover.LensQuotient

/-!
# The rotation of the sphere

The rotation of the sphere of `ℂ²` by `(ζ, ζ²)` is homotopic to the identity, through the
rotations by `(exp (i t), exp (2 i t))`.

## Main results

* `CassonGordon.lensRotation_homotopic_id`.
-/

open Metric Set Topology unitInterval Manifold3

noncomputable section

namespace CassonGordon

/-- The rotation by `(ζ, ζ²)` is homotopic to the identity. -/
theorem lensRotation_homotopic_id (N : ℕ) :
    (lensRotation N).Homotopic (ContinuousMap.id _) := by
  let θ : ℝ := 2 * Real.pi / N
  let a : I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Circle :=
    fun q => Circle.exp ((1 - (q.1 : ℝ)) * θ)
  have hsub : Continuous fun q : I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (WithLp.toLp 2 ![(a q : ℂ) * (q.2 : EuclideanSpace ℂ (Fin 2)) 0,
        (a q ^ (2 : ℤ) : Circle) * (q.2 : EuclideanSpace ℂ (Fin 2)) 1] :
          EuclideanSpace ℂ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [a] <;> fun_prop
  have heq : ∀ q, (WithLp.toLp 2 ![(a q : ℂ) * (q.2 : EuclideanSpace ℂ (Fin 2)) 0,
      (a q ^ (2 : ℤ) : Circle) * (q.2 : EuclideanSpace ℂ (Fin 2)) 1] :
        EuclideanSpace ℂ (Fin 2)) = ComplexSphere.rot (a q) (a q ^ (2 : ℤ)) q.2 := fun q => by
    ext i
    fin_cases i <;> rfl
  exact ⟨⟨⟨fun q => ComplexSphere.rot (a q) (a q ^ (2 : ℤ)) q.2,
    (hsub.congr heq).subtype_mk _⟩, fun x => by simp [a, θ, lensRotation],
    fun x => by simp [a]⟩⟩

end CassonGordon

end
