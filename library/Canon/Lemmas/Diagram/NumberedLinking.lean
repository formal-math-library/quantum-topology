/-
Linking numbers of the components of a numbered diagram.
-/
import Canon.Diagram.Linking
import Canon.Diagram.NumberedDiagram
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Linking numbers in a numbered diagram

## Main result

* `Diagram.PD.IsNumberedDiagramOfSphere.linking_eq`: the components of a numbered diagram are linked
  as the components of the link with their numbers.
-/

open scoped Manifold

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o : P.Orientation}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {e : P.Component ≃ Fin k}

/-- Two components of a numbered diagram of a link have the linking number of the components of the
link with their numbers. -/
theorem IsNumberedDiagramOfSphere.linking_eq (h : P.IsNumberedDiagramOfSphere o K e)
    {a b : P.Component} (hab : a ≠ b) : P.linking o a b = K.sphereLinkingNumber (e a) (e b) := by
  classical
  obtain ⟨L, D, comp, par, hK, ⟨L', hL', hp⟩, hm, he⟩ := h
  rw [hK.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_toSphere, hL'.linkingNumber_eq,
    ← hm.sum_sign_over_eq hp (e.injective.ne hab), linking]
  exact Finset.sum_congr (Finset.filter_congr fun c _ => by
    rw [← he, ← he, e.apply_eq_iff_eq, e.apply_eq_iff_eq, overComponent, underComponent])
    fun _ _ => rfl

end Diagram.PD
