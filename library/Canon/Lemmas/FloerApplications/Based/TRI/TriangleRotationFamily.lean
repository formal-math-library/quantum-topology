/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiskSpace
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily

/-!
# Rotated families over the triangle, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

section Multi

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y v : SymmetricProductSpace D.Surface D.d}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {F : P → TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T}

/-- **Coefficients of rotated families.**  In a chart family along a triangle with the tori
rotated once, a smooth family of families rotated once gives coefficients of the equation. -/
theorem MultiAnalyticData.exists_isPuncturedCoeff_rotateFamily (hij : i ≠ j) (hjl : j ≠ l)
    (h : IsTriangleChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) v x y Φ Ψ V W ρ R) (hU : IsOpen U)
    (hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun q : P × (ℂ × (Fin D.d → ℂ)) =>
        coefficients (fun _ => (F q.1).1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) :
    ∃ R', Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ R'
      (triangleLead Φ fun c => rotateFamily (F c).1)
      (triangleZero Φ fun c => rotateFamily (F c).1) := by
  obtain ⟨L₁, K₁, hK₁, hK₁s, hend₁⟩ := h.exists_compact_rotateFamily_paths
    (J := fun c => (F c).1) (U := U) (fun c _ => (F c).2.2.2.1) (fun c _ => (F c).2.2.2.2.1)
    (fun c _ => (F c).2.2.2.2.2)
  refine h.exists_isPuncturedCoeff_of_compact (J := fun c => rotateFamily (F c).1) hU
    (contDiffOn_coefficients_rotateFamily (J := fun c => (F c).1) hsm)
    (fun c _ z hz q w =>
      ((F c).2.2.1 _ (vertexShiftFun_mem_puncturedTriangle hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    hK₁ hK₁s hend₁ fun Tk hTk c _ z hz q hq => ?_
  refine Δ.exists_straightening hij hjl
    ((F c).2.2.1 _ (vertexShiftFun_mem_puncturedTriangle hz)).1.2 ?_ hq
  rcases hTk with rfl | rfl | rfl <;> simp

/-- **Coefficients of families rotated twice**, in a chart family along a triangle with the tori
rotated twice. -/
theorem MultiAnalyticData.exists_isPuncturedCoeff_rotateFamily_two (hij : i ≠ j) (hjl : j ≠ l)
    (h : IsTriangleChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) y v x Φ Ψ V W ρ R) (hU : IsOpen U)
    (hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun q : P × (ℂ × (Fin D.d → ℂ)) =>
        coefficients (fun _ => (F q.1).1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) :
    ∃ R', Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ R'
      (triangleLead Φ fun c => rotateFamily (rotateFamily (F c).1))
      (triangleZero Φ fun c => rotateFamily (rotateFamily (F c).1)) := by
  obtain ⟨L₁, K₁, hK₁, hK₁s, hend₁⟩ := h.exists_compact_rotateFamily_paths
    (J := fun c => (F c).1) (U := U) (fun c _ => (F c).2.2.2.1) (fun c _ => (F c).2.2.2.2.1)
    (fun c _ => (F c).2.2.2.2.2)
  obtain ⟨L₂, K₂, hK₂, hK₂s, hend₂⟩ :=
    exists_compact_rotateFamily (J := fun c => rotateFamily (F c).1) hK₁ hK₁s hend₁
  have hz2 : ∀ z ∈ puncturedTriangle, vertexShiftFun (vertexShiftFun z) ∈ puncturedTriangle :=
    fun z hz => vertexShiftFun_mem_puncturedTriangle (vertexShiftFun_mem_puncturedTriangle hz)
  refine h.exists_isPuncturedCoeff_of_compact
    (J := fun c => rotateFamily (rotateFamily (F c).1)) hU
    (contDiffOn_coefficients_rotateFamily (J := fun c => rotateFamily (F c).1)
      (contDiffOn_coefficients_rotateFamily (J := fun c => (F c).1) hsm))
    (fun c _ z hz q w => ((F c).2.2.1 _ (hz2 z hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    hK₂ hK₂s hend₂ fun Tk hTk c _ z hz q hq => ?_
  refine Δ.exists_straightening hij hjl ((F c).2.2.1 _ (hz2 z hz)).1.2 ?_ hq
  rcases hTk with rfl | rfl | rfl <;> simp

end Multi

end FarFloer.Based
