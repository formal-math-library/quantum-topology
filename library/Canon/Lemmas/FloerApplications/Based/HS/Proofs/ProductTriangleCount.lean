/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount

/-!
# The coefficients of one family along a triangle, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter Metric Function Complex HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl in
/-- **The coefficients of one family.**  In a chart family along a triangle a family over the
triangle has coefficients of the equation, with ends that the chart family alone decides. -/
theorem isPuncturedCoeff_family
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {T : ℝ} {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T F)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    {ρ R M : ℝ} {γ : ℝ → ℝ × ℝ} {Z : Set (ℝ × ℝ)}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V W ρ R)
    (hE : IsEndReduction Φ ρ R T M γ Z) :
    Punctured.IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (M + 1)
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F) := by
  refine hE.isPuncturedCoeff h (J := fun _ : EuclideanSpace ℝ (Fin 0) => F) isOpen_univ
    (fun x₀ => (contDiffOn_coefficients_family hF.1 x₀).comp contDiff_snd.contDiffOn
      fun q hq => hq.2)
    (fun c _ z hz q w => (hF.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    (fun _ _ => hF.2.2.1) (fun _ _ => hF.2.2.2.1) (fun _ _ => hF.2.2.2.2) ?_
  exact fun Tk hTk c _ z hz q hq => Δ.exists_straightening hij hjl (hF.2.1 z hz).1.2 hTk hq

end MultiAnalyticData

end FarFloer.Based

end
