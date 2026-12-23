/-
Relative fundamental classes of a connected manifold for two orientations.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.FundamentalClassUnique
import Canon.Lemmas.Export.LocalDegreeSign
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval

/-!
# The two fundamental classes of a connected manifold

A compact connected manifold with boundary has at most two orientations in local homology, which are
opposite, so its relative fundamental classes for any two orientations are equal or opposite.

## Main results

* `ComparisonTheorems.ThurstonNorm.eq_or_eq_neg_of_isRelativeFundamentalClass`: the dichotomy.
-/

open AlgebraicTopology Set Topology TopManifold

universe u

namespace ComparisonTheorems.ThurstonNorm

variable {M : Type u} [TopologicalSpace M]

/-- **Two relative fundamental classes** of a compact connected manifold are equal or opposite. -/
theorem eq_or_eq_neg_of_isRelativeFundamentalClass [CompactSpace M] [ConnectedSpace M] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M)
    {μ ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ}
    {z w : relativeHomology ℤ (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)}
    (hz : IsRelativeFundamentalClass μ z) (hw : IsRelativeFundamentalClass ν w) :
    w = z ∨ w = -z := by
  have := hM.t2Space
  rcases isEmpty_or_nonempty ↥(manifoldBoundary (n + 1) M)ᶜ with h0 | ⟨⟨x₀⟩⟩
  · exact Or.inl (eq_of_isRelativeFundamentalClass hM (μ := μ) (fun x => h0.elim x) hz)
  have : PreconnectedSpace ↥(manifoldBoundary (n + 1) M)ᶜ :=
    Subtype.preconnectedSpace (isPreconnected_compl_boundary hM)
  have hc (x : ↥(manifoldBoundary (n + 1) M)ᶜ) : ∃ e : OpenPartialHomeomorph
      ↥(manifoldBoundary (n + 1) M)ᶜ (EuclideanSpace ℝ (Fin (n + 1))), x ∈ e.source :=
    exists_chart_compl_boundary (isClosed_boundary_of_forall_exists_chart fun x =>
      hM.exists_halfSpace_chart x) x (hM.exists_halfSpace_chart x)
  have hcons (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
      IsLocallyConsistent ℤ (n + 1) fun x => (μ.toFun x).val := fun x => by
    obtain ⟨U, hU, hx, z, -, hz⟩ := μ.locally_consistent x
    exact ⟨U, hU, hx, z, hz⟩
  have hc' (x : ↥(manifoldBoundary (n + 1) M)ᶜ) := Export.exists_uliftChart (hc x)
  rcases Export.localOrientation_eq_or_eq_neg (hc x₀) (μ.toFun x₀) (ν.toFun x₀).span_eq_top
    with h | h
  · refine Or.inl (eq_of_isRelativeFundamentalClass hM (μ := μ) (fun x => ?_) hz)
    rw [hw x, (hcons ν).eq_of_eq hc' (hcons μ) h x]
  · refine Or.inr (neg_eq_iff_eq_neg.1
      (eq_of_isRelativeFundamentalClass hM (μ := μ) (fun x => ?_) hz))
    rw [map_neg, hw x, (hcons ν).eq_of_eq hc' (hcons μ).neg h x, map_neg, neg_neg]

end ComparisonTheorems.ThurstonNorm
