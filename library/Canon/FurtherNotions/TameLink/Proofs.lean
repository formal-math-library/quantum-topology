/-
Tame links of a closed 3-manifold are its piecewise linear links: proof.
-/
import Canon.Lemmas.ComparisonTheorems.TameLink.Proofs.Edges
import Canon.Lemmas.ComparisonTheorems.TameLink.Proofs.Sphere
import Canon.Lemmas.ComparisonTheorems.TameLink.Proofs.Tubes
import Canon.FurtherNotions.TameLink.Statements

/-!
# Tame links and piecewise linear links: proof

The two directions for closed oriented 3-manifolds, `ComparisonTheorems.TameLink.exists_realizesLink` and
`ComparisonTheorems.TameLink.isTameLink_of_realizesLink`, and the case of the 3-sphere are put together.
-/

open Metric

universe u

namespace ComparisonTheorems.TameLink

/-- The tame links of a closed oriented 3-manifold are its piecewise linear links. -/
theorem isTameLink_iff_isPLLink_of_isClosedManifold {W : Type u} [TopologicalSpace W] [Nonempty W]
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W) (L : Set W) :
    QuantumHyperbolic.IsTameLink L ↔ IsPLLink L := by
  have := hW.compactSpace
  have := hW.t2Space
  constructor
  · intro h
    obtain ⟨T, P, hP⟩ := exists_realizesLink hW.exists_chart h
    exact ⟨T, P, hP.isEdge, fun e he v hv => (hP.card_vertex v).resolve_right
      (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨he, hv⟩)), hP.iUnion_eq⟩
  · rintro ⟨T, P, hP, hdeg, hL⟩
    refine isTameLink_of_realizesLink hW μ ⟨hP, fun v => or_iff_not_imp_right.2 fun h => ?_, hL⟩
    obtain ⟨e, he⟩ := Finset.card_ne_zero.1 h
    exact hdeg e (Finset.mem_filter.1 he).1 v (Finset.mem_filter.1 he).2

/-- The tame links of a closed connected oriented 3-manifold are its piecewise linear links, and
those of the 3-sphere are the subsets that are ambient isotopic to a polygonal link.

Route: that a piecewise linear curve has a solid torus about it is
`ComparisonTheorems.TameLink.isTameLink_of_realizesLink`; departure: in place of a regular neighbourhood
the curve is straightened in a smooth structure
(`SpineCalculus.exists_straight_isC1Triangulation`), where orientability gives it a tubular
neighbourhood (`QuantumHyperbolic.IsStraightLink.isTameLink`). That locally flat curves are tame is
`ComparisonTheorems.TameLink.exists_realizesLink`; departure: in place of the isotopies of Moise and Bing
a smooth structure in which the link is straight has a triangulation cut along the link
(`QuantumHyperbolic.IsTameLink.exists_isLinkEdges`). The 3-sphere is
`ComparisonTheorems.TameLink.isTameLink_iff_exists_isPolygonalLink`. -/
theorem isTameLink_iff_isPLLink_proved :
    (∀ {W : Type u} [TopologicalSpace W] [ConnectedSpace W], TopManifold.IsClosedManifold 3 W →
      ∀ (_μ : TopManifold.ROrientation ℤ 3 W) (L : Set W),
        QuantumHyperbolic.IsTameLink L ↔ IsPLLink L) ∧
    ∀ L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsPLLink L ↔ ∃ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3))),
        Knot.IsPolygonalLink P n ∧ Knot.AmbientIsotopic L (Knot.stereoInv '' P) := by
  refine ⟨isTameLink_iff_isPLLink_of_isClosedManifold, fun L => ?_⟩
  obtain ⟨ν⟩ := BorderedFloer.SolidTorus.nonempty_rOrientation_sphere
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  rw [← isTameLink_iff_isPLLink_of_isClosedManifold (TopManifold.isClosedManifold_sphere 3) ν,
    isTameLink_iff_exists_isPolygonalLink]

end ComparisonTheorems.TameLink
