/-
The points of a ribbon graph without coupons in a bordism are the points of its figure.
-/
import Canon.CGP.DecoratedCobordism

/-!
# The points of a graph and its figure

The figure of a ribbon graph in a bordism between decorated surfaces
(`CGP.CobordismGraph.figure`) records the points of the ribbons inside the bordism, with their
vectors and colours, and the coupons.  When the figure has no coupons, the points of the graph
inside the bordism are exactly the points of the figure.
-/

open scoped Manifold ContDiff
open BordismB RibbonGraphB Set

namespace CGP.CobordismGraph

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- The points inside the bordism of a ribbon graph whose figure has no coupons are the points
of its figure. -/
theorem iUnion_chart_image_support (T : CobordismGraph (S := S) (S' := S') W)
    (h2 : T.figure.2 = ∅) :
    (⋃ h, T.chart h '' (T.diagram.support ∩ openCube)) = Sigma.fst '' T.figure.1 := by
  have hfig1 : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 = _
    rw [Prod.fst_iSup, Set.iSup_eq_iUnion]
  have hfig2 : T.figure.2 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).2 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).2 = _
    rw [Prod.snd_iSup, Set.iSup_eq_iUnion]
  ext x
  constructor
  · intro hx
    obtain ⟨h, q, ⟨hq, hcube⟩, rfl⟩ := mem_iUnion.1 hx
    rcases hq with hq | hq
    · obtain ⟨ρ, hρ⟩ := mem_iUnion.1 hq
      obtain ⟨s, hs, rfl⟩ := hρ
      have hmem : ∃ z ∈ T.figure.1, z.1 = T.chart h (T.diagram.strand ρ s) := by
        rw [hfig1]
        exact ⟨_, mem_iUnion.2 ⟨h, (T.diagram.strand ρ s,
          (1 * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) s,
          (1 : ℝ) • T.diagram.framing ρ s + (0 : ℝ) • deriv (T.diagram.strand ρ) s,
          T.diagram.colouring.ribbon ρ),
          ⟨⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube⟩, rfl⟩, rfl⟩
      obtain ⟨z, hz, hz1⟩ := hmem
      exact ⟨z, hz, hz1⟩
    · obtain ⟨c, -⟩ := mem_iUnion.1 hq
      have hmem : (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c),
          CategoryTheory.Arrow.mk (T.diagram.colouring.coupon c)) ∈ T.figure.2 := by
        rw [hfig2]
        exact mem_iUnion.2 ⟨h, _, ⟨c, rfl⟩, rfl⟩
      rw [h2] at hmem
      exact hmem.elim
  · rintro ⟨z, hz, rfl⟩
    rw [hfig1] at hz
    obtain ⟨h, z₀, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨h, _, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcube⟩, rfl⟩

end CGP.CobordismGraph
