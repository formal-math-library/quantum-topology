import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Model
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleAttached

/-!
# Critical points present in a fold model

A point of the fold over the box at which the critical values have vanishing derivative is a
critical point of the family, and its data are those of the fold there.  So the family is not in a
class whose condition these data violate.

## Main results

* `CobordismLow.Sites.IsFoldModel.not_hasCriticalPointsIn`
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismLow.Sites.IsFoldModel

variable {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin 2 → ℕ} {m : ℕ} {ε : ℝ}
  {D : MovingGrid P k} {μ : ℝ × P → ℝ} {F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ}
  {o : Option (Fin m)} (h : IsFoldModel D μ ε F o) {tag : (Fin 2 → ℝ) × P → ℝ × ℝ}
  (ha : ContinuousOn tag {q | foldTimes ε μ q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

include h

/-- **A critical value over the box gives a critical point with the data of the fold.** So the
family is outside a class whose condition fails for these data. -/
theorem not_hasCriticalPointsIn {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q)
    (hs : o.isSome) (s : Canon.TopologicalSimplex a.len) {X : ℝ}
    (ht : ![X, μ (X, g s)] ∈ D.span (g s)) (hd : deriv (fun x ↦ μ (x, g s)) X = 0)
    (hdet : Sites.frameDet (F (![X, 0], g s)) ≠ 0)
    (hJ : ∀ J, IsFoldData ε (iteratedDeriv 2 (fun x ↦ μ (x, g s)) X)
      (iteratedDeriv 3 (fun x ↦ μ (x, g s)) X) (F (![X, 0], g s)) (tag (![X, 0], g s)) J → ¬ Q J) :
    ¬ HasCriticalPointsIn Q (h.labelled ha g) := by
  intro hin
  have hP := h.isPatchOf ha g
  have hq : ((![X, 0], s) : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) ∈
      {q | o.isSome ∧ foldTimes ε μ (q.1, g q.2) ∈ D.span (g q.2)} := by
    refine ⟨hs, ?_⟩
    simpa [foldTimes] using ht
  have hmem := (hP.mem_inter hq).2
  have hμ := h.smooth.pullback g.continuous
  have hns := (fold_critical_iff h.ne_zero hP (hμ.mono fun _ _ ↦ trivial)
    (fun q _ ↦ by simp [foldTimes]) hq).2 ⟨by simp, by simpa using hd⟩
  obtain ⟨c, hc, hzero⟩ := exists_frameChart_critical ⟨_, hmem⟩ ⟨hmem, hns⟩
  have hv := h.value_eq ha g hs hq.2 hmem
  refine (hP.fold_criticalData h.ne_zero (hμ.mono fun _ _ ↦ trivial)
    (fun _ _ ↦ ⟨by simp [foldTimes], by simp [foldTimes]⟩) hq rfl
    (fun j ↦ by rw [hv]) hdet hc hzero).2 hQ.not (fun J hJ' ↦ hJ J ?_) (hin _ c hc hzero)
  rw [hv] at hJ'
  simpa using hJ'

end CobordismLow.Sites.IsFoldModel
