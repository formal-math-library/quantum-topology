/-
Proof that Cauchy-Riemann operators on the strip are Fredholm, with their index.
-/
import Canon.FloerAnalysis.CauchyRiemann.Statements
import Canon.Lemmas.FloerAnalysis.CR.ArgumentChange
import Canon.Lemmas.FloerAnalysis.CR.Assembly
import Canon.Lemmas.FloerAnalysis.CR.ConstantBound
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.CR.ModelFredholm
import Canon.Lemmas.FloerAnalysis.LP.StripComplete

/-!
# Cauchy-Riemann operators on the strip are Fredholm
-/

open scoped ENNReal
open MeasureTheory Set Filter

namespace FloerAnalysis

-- The statement finds the rings `ℂ` through `NormedField` and `ℝ` directly:
-- elaborate the type to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 3000] Real.normedCommRing

/-- Cauchy-Riemann operators on the strip with totally real boundary conditions are Fredholm, of
index `(a₁ - a₀ - ∑ θp + ∑ θm) / π`.

Route: the standard proof (Floer; Robbin-Salamon).  Step 1, change of frame to real boundary
values: `CR.exists_gauge_field`, `CR.exists_gaugeEquiv`.  Step 2, the diagonal models:
`CR.isFredholm_index_diagTerm_of_bound`, from the `L^p` estimate `LP.exists_eLpNorm_realStrip_le`,
the bound at translation invariant ends `CR.exists_norm_le_crOperator_const` and the count of modes
`CR.isFredholm_index_diagTerm_of_isClosed_range`.  Step 3, compact perturbation:
`CR.isFredholm_index_eq_of_sub_tendsto` on Morrey's embedding `CR.hasEquicontinuousReps`.
Departures: no spectral flow; the index is read off explicit diagonal models, and the argument
changes are unique by `CR.isArgumentChange_unique`. -/
theorem cauchyRiemann_isFredholm_index_proved {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₀ : IsTotallyRealPath F₀) (h₁ : IsTotallyRealPath F₁) {θp θm : Fin d → ℝ}
    (hθp : HasEndAngles F₀ F₁ atTop θp) (hθm : HasEndAngles F₀ F₁ atBot θm)
    (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ univ))
    (hA' : ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ C)
    (hA₀ : ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| → ‖A x‖ ≤ ε) :
    ∃ D : stripBoundarySpace F₀ F₁ p →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)),
      IsCauchyRiemannOperator A D ∧ D.IsFredholm ∧
        (∃ a₀, IsArgumentChange F₀ a₀) ∧ (∃ a₁, IsArgumentChange F₁ a₁) ∧
        ∀ a₀ a₁ : ℝ, IsArgumentChange F₀ a₀ → IsArgumentChange F₁ a₁ →
          (D.toLinearMap.index : ℝ) = (a₁ - a₀ - ∑ k, θp k + ∑ k, θm k) / Real.pi := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨b₀, b₁, D, hb₀, hb₁, hD, hF, hi⟩ := CR.exists_isFredholm_index_of_models hd
    (CR.hasEquicontinuousReps hp hp' _ _)
    (fun κ a b T hκ hends ha hb => CR.isFredholm_index_diagTerm_of_bound hp hp'
      (CR.hasEquicontinuousReps hp hp' _ _)
      (fun c hc => CR.exists_norm_le_crOperator_const hp hp' c hc)
      hκ hends ha hb)
    h₀ h₁ hθp hθm hA hA' hA₀
  refine ⟨D, hD, hF, ⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩, fun a₀ a₁ ha₀ ha₁ => ?_⟩
  rw [CR.isArgumentChange_unique ha₀ hb₀, CR.isArgumentChange_unique ha₁ hb₁]
  exact hi

end FloerAnalysis
