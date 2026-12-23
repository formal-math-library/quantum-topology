/-
The colouring with values in `ℂ/2ℤ` that a cohomology class of the complement of a ribbon graph
induces on a surgery presentation.
-/
import Canon.CGP.SurgeryPresentation

/-!
# The colouring induced by a cohomology class

Let `T` be a coloured ribbon graph in an oriented 3-manifold `M`, let `ω` be a class of
`H¹(M ∖ T; ℂ/2ℤ)` and let `L` be a framed link of the 3-sphere which gives a surgery
presentation of `M`.  Every edge `e` of `L ∪ T`, a component of the link or an edge of the graph,
has a meridian `m_e`, oriented so that it bounds a disc whose intersection number with `e` is
`+1`, and the colouring induced by `ω` is the map `g_ω (e) = ω (m_e)` from the edges of `L ∪ T`
to `ℂ/2ℤ`.

## Main definitions

* `CGP.IsInducedColouring Tb φ Λ κ T w g`: `g` is the colouring `g_w` of the edges of the
  surgery presentation `Λ` of `T` by the link `L` with the tube `Tb`.
-/

universe u

open CategoryTheory Metric
open scoped Manifold ContDiff

namespace CGP

open AlgebraicTopology

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The map `g` is the `ℂ/2ℤ`-colouring `g_w` of `L ∪ T` induced by the class `w` of
`H¹(M ∖ T; ℂ/2ℤ)`, for a ribbon graph `T` in the oriented manifold `M` and a framed link `L` of
the 3-sphere giving a surgery presentation of `M`: the closed ribbon diagram `Λ`, the drawing of
`L ∪ T` with the annuli `κ i` over the components of `L`, is a surgery presentation of `T`
through the tube `Tb` of `L` and the surgery map `φ`, and `g e = w (m_e)` for every edge `e` of
`L ∪ T`, a component of the link or an edge of the graph, where `m_e` is a meridian of `e`
oriented so that it bounds a disc whose intersection number with the directed edge is `+1`.

The disc is a flat disc of the drawing, with centre `p` and spanned by `a` and `b`, which the
drawing meets in one point, a point of `e`; its boundary circle is read in the 3-sphere through
the inverse stereographic projection and carried to the complement of `T` in `M` by `φ`.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.11
Convention: a relation between class and map; the edges of `L ∪ T` are the ribbons of the drawing `Λ`; the meridians asked are the boundaries of all flat meridian discs of the drawing, carried to `M` by the surgery map; `w (m)` is the value of a cocycle of `w` on the loop `m`. -/
def IsInducedColouring (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons) (T : RibbonGraphB.InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  IsSurgeryPresentation Tb φ Λ κ T ∧
  ∀ (ρ : Fin Λ.graph.ribbons) (p a b : ℝ × ℝ × ℝ), Λ.IsMeridianDisc ρ p a b →
    ∀ μ : C(Circle, ↥(T.support)ᶜ),
      (∀ z : Circle, (μ z : M) = φ (sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w = g ρ

end CGP
