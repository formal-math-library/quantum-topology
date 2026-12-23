/-
Lemmas only: linearised equations with exactly one solution that vanishes at given points.
-/
import Canon.Lemmas.BareCurves.MapFamily.Basic

/-!
# Exact linearised equations

## Main definition

* `BareCurves.IsExactAt`: the linearised equation of a map has exactly one solution that vanishes at
  given points.

This file contains definitions for lemmas only.
-/

open Manifold SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {P Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The linearised equation of the map `w` with any right side has exactly one solution that is zero
on `A`, without changes of the parameters `P`. -/
def IsExactAt (T : X → Set E) (J' : P × Y → S → EndoField E X)
    (j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (A : Set S)
    (q : P × Y) (w : S → X) : Prop :=
  ∀ f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) S =>
      (⟨w b.1, f b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
    (∀ p v, f p (j q p v) = -structureAt (J' q p) (w p) (f p v)) →
      ∃! x : Y × (S → E), x.2 ∈ borderedFields T w ∧ (∀ p ∈ A, x.2 p = 0) ∧
        ∀ p v, mapVariation J' j q w (0, x.1) x.2 p v = f p v

end BareCurves
