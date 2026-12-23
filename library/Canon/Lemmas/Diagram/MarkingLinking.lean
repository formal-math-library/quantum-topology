/-
The linking numbers and writhes of the components of a code of a diagram.
-/
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.PresentsSelfWrithe

/-!
# Linking numbers of a code

* `Diagram.PD.IsMarking.linking_eq`: the linking number of two components of a code.
* `Diagram.PD.IsMarking.linking_symm_self`: the writhe of a component of a code.
-/

open scoped Manifold ContDiff
open Diagram

noncomputable section

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The linking number of two different components of a code placed on the vertical projection
of a link is the linking number of the two components of the link. -/
theorem IsMarking.linking_eq (h : P.IsMarking o D comp par)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.IsProjectionOf K)
    (e : P.Component ≃ Fin k) (he : ∀ d, e (P.componentOf d) = comp d) {a b : P.Component}
    (hab : a ≠ b) : P.linking o a b = K.linkingNumber (e a) (e b) := by
  classical
  rw [← h.sum_sign_over_eq hD (e.injective.ne hab), linking]
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  rw [← he, ← he, e.apply_eq_iff_eq, e.apply_eq_iff_eq, overComponent, underComponent]

/-- The writhe of the component of a code drawn by the curve `i` is the signed number of the
self-crossings of this curve, also when the component has no crossing. -/
theorem IsMarking.linking_symm_self (h : P.IsMarking o D comp par) (e : P.Component ≃ Fin k)
    (he : ∀ d, e (P.componentOf d) = comp d) (i : Fin k) :
    P.linking o (e.symm i) (e.symm i) = ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p := by
  classical
  rw [← h.sum_sign_self i]
  unfold linking overComponent underComponent
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  simp only [e.eq_symm_apply, he]
  by_cases hc : P.oddOver c = true
  · rw [if_pos hc, if_pos hc]
    exact and_comm
  · rw [if_neg hc, if_neg hc]

end Diagram.PD
