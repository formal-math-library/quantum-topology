/-
First lemmas: ends with a simple kernel.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.EndDecay

/-!
# Ends with a simple kernel: first lemmas
-/

open Complex EmbeddedContact.Ends Filter Set Topology
open scoped ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FarFloer.Taubes

variable {A : ℝ → ℂ →L[ℝ] ℂ} {f g : ℝ → ℝ → ℂ} {a b : ℝ}

/-- The operator by the derivative in the plane. -/
theorem cylinderOperator_eq {s t : ℝ} (S : ℝ → ℝ → ℂ →L[ℝ] ℂ)
    (hf : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (s, t)) : cylinderOperator S f s t =
      fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s, t) (1, 0) +
        I * fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s, t) (0, 1) + S s t (f s t) := by
  have h1 := (hf.differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have h3 := h1.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have h4 : deriv (fun s' => f s' t) s = _ := h2.deriv
  have h5 : deriv (f s) t = _ := h3.deriv
  rw [cylinderOperator, h4, h5]

end FarFloer.Taubes
