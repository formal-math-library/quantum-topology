/-
The sign of an empty holomorphic curve.
-/
import Canon.Lemmas.BareCurves.Value.SumSign
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# The sign of an empty curve

An empty curve is the disjoint union of itself with itself.  So its sign is a square.

## Main result

* `BareCurves.HasSignFor.one_of_isEmpty`: an empty curve has the sign one.
-/

open Manifold SkeinCount
open scoped ContDiff

namespace BareCurves

section Surfaces

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsEmpty S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] [IsEmpty T]

/-- The diffeomorphism of empty surfaces. -/
def emptyDiffeomorph : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T :=
  ⟨Equiv.equivOfIsEmpty _ _, fun p => isEmptyElim p, fun p => isEmptyElim p⟩

/-- This diffeomorphism is holomorphic. -/
theorem isBiholomorphism_emptyDiffeomorph :
    BorderedRiemannSurface.IsBiholomorphism (emptyDiffeomorph (S := S) (T := T)) :=
  ⟨⟨emptyDiffeomorph.continuous, fun e => isEmptyElim (e.symm 0)⟩,
    ⟨emptyDiffeomorph.symm.continuous, fun e => isEmptyElim (e.symm 0)⟩⟩

end Surfaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {ε : ℤˣ}

/-- **An empty curve** with a sign has the sign one. -/
theorem HasSignFor.one_of_isEmpty [IsEmpty S] (h : HasSignFor J i closes u ε) :
    HasSignFor J i closes u 1 := by
  have h1 := (h.sumElim h).comp (isBiholomorphism_emptyDiffeomorph (S := S) (T := S ⊕ S))
  rw [Int.units_mul_self] at h1
  exact (Subsingleton.elim (Sum.elim u u ∘ emptyDiffeomorph) u) ▸ h1

end BareCurves
