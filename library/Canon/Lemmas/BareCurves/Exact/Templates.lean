/-
Lemmas only: templates for almost complex structures, with labels.
-/
import Canon.Lemmas.BareCurves.Exact.Basic

/-!
# Templates with labels

A family of perturbations that is given by labels gets more parameters by new templates with labels
of their own.

## Main definition

* `BareCurves.LabelledTemplates`
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **Templates with labels**: fields of endomorphisms in windows in `O`, and bounded labels. -/
structure LabelledTemplates (σ : T → SymplecticForm 𝓘(ℝ, E) X) (J : T → EndoField E X)
    (L O : Set X) where
  /-- The number of branches of the labels. -/
  branches : ℕ
  branches_pos : 0 < branches
  /-- The number of templates. -/
  number : ℕ
  /-- The templates. -/
  field : Fin number → EndoField E X
  /-- The windows. -/
  window : Fin number → Set X
  /-- The labels. -/
  labels : Labels σ J L branches (Fin number → ℝ)
  isWindowed : IsWindowed L O field window
  exists_bound : ∃ C, ∀ t u k p, ‖labels.label t u k p‖ ≤ C

end BareCurves
