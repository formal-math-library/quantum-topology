import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedCollars
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedFields
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedRegular
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedTranslations

/-!
# Moved families of configurations

A family of configurations moved along a family of moves is a family of configurations.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfigMove.isConfigFamily`
-/

open Canon Canon.Bordism HigherBord CobordismLow

noncomputable section

namespace CobordismSingularities.Structured.Excision.IsConfigMove

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]
  {v : Q → ConfigMember X m K} {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}
  (h : IsConfigMove v b foot ψ D) (hv : IsConfigFamily v)
include h hv

/-- **Moved members** satisfy the conditions on one member. -/
theorem isConfigMember (hk : k ≤ n) (hX : IsLinkData X) (q : Q) :
    IsConfigMember (movedMember v b foot ψ D q) where
  standIn _ _ he _ hu := h.standIn_movedMember hv he hu
  invariant _ _ he _ hu _ hy hfold := h.invariant_movedMember hv he hu hy hfold
  support _ _ he _ hu _ hp := h.support_movedMember hv he hu hp
  frame _ _ he _ hu hpos _ _ hj := by
    subst hj
    exact h.frame_movedMember hv hk he hu hpos
  walls _ _ he _ hu i _ hi := h.walls_movedMember hv hX hk he hu i hi

/-- **Moved families** of configurations are families of configurations. -/
theorem isConfigFamily
    [∀ j : Fin (k + 1), ContinuousSMul (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (X.Frame j)]
    [∀ j : Fin (k + 1), T2Space (X.Frame j)] (hk : k ≤ n) (hX : IsLinkData X)
    (hL : IsLinkFamily X) : IsConfigFamily (movedMember v b foot ψ D) where
  fieldFamily := h.isFieldMemberFamily hv
  member := h.isConfigMember hv hk hX
  walls := h.hasWalls hv hk hX
  translated := h.hasTranslations_movedMember hv hX hL hk
  collar := h.hasCollars hv hX hk

end CobordismSingularities.Structured.Excision.IsConfigMove
