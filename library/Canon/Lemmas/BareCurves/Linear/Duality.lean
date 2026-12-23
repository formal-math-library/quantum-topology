/-
Every antilinear form is the image of a function up to a form with small support.
-/
import Canon.Lemmas.BareCurves.Linear.FormRange
import Canon.Lemmas.BareCurves.Linear.Realisation

/-!
# The range of Cauchy-Riemann operators on functions

## Main results

* `BareCurves.exists_dbar_add_eq_of_points`: every form is the image of a function that vanishes at
  given points, up to a form with support in a given open set that meets all components.
* `BareCurves.exists_dbar_add_eq`: the case of no points.
-/

open Set
open scoped Manifold

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

/-- **Every form is the image of a function** that vanishes at given points, up to a form with
support in a given open set that meets all components. -/
theorem exists_dbar_add_eq_of_points (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {P : Set S} (hP : P.Finite)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n) :
    ∃ w ∈ realFunctions S n, (∀ p ∈ P, w p = 0) ∧ ∃ h ∈ antilinearForms S n, tsupport h ⊆ O ∧
      ∀ p, dbar w p + A.1 p (w p) + h p = f p := by
  refine exists_dbar_add_eq_of_finite (realisation S n)
    (fun A => ⟨realises_operator A, isFredholm_operator A⟩) (fun _ hA => continuous_operator hA)
    (fun f ε hε => ?_) A hO hne hP hf
  obtain ⟨-, g, -, hg⟩ := exists_form_cutoff f hε
  exact ⟨g, hg⟩

/-- **Every form is the image of a function** up to a form with support in a given open set that
meets all components. -/
theorem exists_dbar_add_eq (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n) :
    ∃ w ∈ realFunctions S n, ∃ h ∈ antilinearForms S n, tsupport h ⊆ O ∧
      ∀ p, dbar w p + A.1 p (w p) + h p = f p := by
  obtain ⟨w, hw, -, h⟩ := exists_dbar_add_eq_of_points A hO hne finite_empty hf
  exact ⟨w, hw, h⟩

end BareCurves

end
