/-
The linearised equation at a regular disc has dense range.
-/
import Canon.Lemmas.Analysis.PointCapacity
import Canon.Lemmas.FloerAnalysis.GenericCurves.AdjointSolutions

/-!
# Dense range away from finitely many points

At a regular disc the values of the linearised equation at the smooth fields with compact support
that are tangent to the tori and vanish near finitely many given points are dense in the mean
square: points have capacity zero in the plane, so a field of linear forms that is orthogonal to
these values is a solution of the adjoint equation.

## Main result

* `FloerAnalysis.GenericCurves.exists_integral_linearExpr_sub_le`
-/

open Set MeasureTheory HeegaardFloer Metric
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}
  {ξ : TR.StripSections d p}

/-- **Dense range.** If the linearised equation is onto at a disc that is smooth up to the edges
with exponential ends, its values at the smooth sections with compact support that vanish near
finitely many points are dense in the mean square. -/
theorem exists_integral_linearExpr_sub_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hs : Function.Surjective (TR.linearisation Φ J ξ)) {Z : Set (ℝ × ℝ)} (hZ : Z.Finite)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) ∧
      (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, η q' = 0) ∧
      ∫ q in strip, ‖linearExpr Φ J (CR.rep ξ) η q - f q‖ ^ 2 ≤ ε := by
  obtain ⟨A, B, hA, hB, -, -, -, hD⟩ :=
    exists_linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ
  have hD' (η : ℝ × ℝ → Fin d → ℂ) : (fun q => fderiv ℝ η q (1, 0) + A q (fderiv ℝ η q (0, 1)) +
      B q (η q)) =ᵐ[volume.restrict strip] linearExpr Φ J (CR.rep ξ) η := by
    rw [← restrict_openStrip]
    exact (ae_restrict_iff' isOpen_openStrip.measurableSet).2 (.of_forall fun q hq =>
      (hD η q hq).symm)
  have hexp (δ : ℝ) (hδ : 0 < δ) : MemLp (fun q : ℝ × ℝ => Real.exp (-δ * |q.2|)) 2
      (volume.restrict strip) := by
    simpa only [one_mul] using TR.memLp_exp_decay two_ne_zero ENNReal.ofNat_ne_top 1 hδ
  let N : Submodule ℝ (ℝ × ℝ → Fin d → ℂ) :=
    { carrier := {η | ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        ∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d}
      zero_mem' := ⟨contDiff_const, .zero, fun t => ⟨fun k => rfl, fun k => rfl⟩⟩
      add_mem' := fun {η η'} h1 h2 => ⟨h1.1.add h2.1, h1.2.1.add h2.2.1, fun t =>
        ⟨fun k => by simp [(h1.2.2 t).1 k, (h2.2.2 t).1 k],
          fun k => by simp [(h1.2.2 t).2 k, (h2.2.2 t).2 k]⟩⟩
      smul_mem' := fun c η h1 => ⟨h1.1.const_smul c, h1.2.1.smul_left (f := fun _ => c), fun t =>
        ⟨fun k => by simp [(h1.2.2 t).1 k], fun k => by simp [(h1.2.2 t).2 k]⟩⟩ }
  have hN : ∀ η ∈ N, ContDiff ℝ ∞ η ∧ HasCompactSupport η := fun η hη => ⟨hη.1, hη.2.1⟩
  have hNβ : ∀ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β → ∀ η ∈ N, (fun q => β q • η q) ∈ N :=
    fun β hβ η hη => ⟨hβ.smul hη.1, hη.2.1.smul_left (f := β), fun t =>
      ⟨fun k => by simp [(hη.2.2 t).1 k], fun k => by simp [(hη.2.2 t).2 k]⟩⟩
  obtain ⟨η, ⟨hη, hηc, hηr⟩, hηZ, _, hle⟩ := exists_integral_firstOrder_sub_sq_le
    (P := fun _ => .id ℝ _) (isClosed_Icc.prod isClosed_univ) continuousOn_const
    (hA.1 ()).continuousOn (hB.1 ()).continuousOn hN hNβ (ψ := fun (_ : Fin 0) _ => 0)
    (fun i => i.elim0) hZ
    (fun w hw h0 _ => ae_eq_zero_of_forall_linearExpr hp hp' hJ h hab hsm hends hξ hs
      (fun δ hδ => memLp_one_iff_integrable.1 (hw.smul (hexp δ hδ))) fun η hη hηc hηr =>
        (integral_congr_ae ((hD' η).mono fun q hq => congrArg (w q) hq.symm)).trans
          (h0 η ⟨hη, hηc, hηr⟩))
    ((hf.memLp_of_hasCompactSupport hfc).restrict strip) hε
  refine ⟨η, hη, hηc, hηr, hηZ, le_of_eq_of_le (integral_congr_ae ?_) hle⟩
  filter_upwards [hD' η] with q hq
  rw [← hq, Fin.sum_univ_zero, add_zero]
  rfl

end FloerAnalysis.GenericCurves
