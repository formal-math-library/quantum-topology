/-
Arcs on a component of a link.
-/
import Canon.Diagram.Pointed
import Canon.Lemmas.Diagram.MarkedArc
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.Sphere

/-!
# Arcs on a component of a link

Every component of a link carries an arc of every diagram of the link.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {i : Fin k}

/-- Every component of a link carries an arc of every diagram of the link. -/
theorem IsDiagramOfSphere.exists_isPointedDiagramOfSphere (h : P.IsDiagramOfSphere o K)
    (i : Fin k) : ∃ p, P.IsPointedDiagramOfSphere o p K i := by
  obtain ⟨L, hK, D, ⟨comp, par, hm⟩, L', hL, hproj⟩ := h
  have hK' : K.IsotopicB L'.toSphere := hK.trans hL.toSphere
  by_cases hi : ∃ t, D i t ∈ D.crossings
  · obtain ⟨t, ht⟩ := hi
    obtain ⟨d, hd⟩ := hm.exists_comp_eq ht
    exact ⟨P.edgeOf d, L', D, comp, par, hK', hproj, hm,
      fun d' hd' => (hm.comp_eq_of_edgeOf_eq hd').trans hd, fun l hl => absurd hl Sum.inl_ne_inr⟩
  · have hi' : ∀ t, D i t ∉ D.crossings := fun t ht => hi ⟨t, ht⟩
    have hpos : 0 < P.loops := by
      rw [hm.loops_eq]
      exact Nat.card_pos_iff.2 ⟨⟨⟨i, hi'⟩⟩, inferInstance⟩
    exact ⟨Sum.inr ⟨0, hpos⟩, L', D, comp, par, hK', hproj, hm,
      fun d hd => absurd hd Sum.inl_ne_inr, fun _ _ => hi'⟩

end PD

end Diagram
