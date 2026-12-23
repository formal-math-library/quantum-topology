/-
Smooth families of ribbon diagrams without coupons are motions of space.
-/
import Canon.Lemmas.Checks.SkeinCategory.StackIsotopy
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.FreeEnds
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.RibbonMotion
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Square
import Canon.Lemmas.RibbonGraph.DeformationTangle
import Canon.Lemmas.RibbonGraph.Surface.Category

/-!
# Ribbon diagrams without coupons

A smooth family of ribbon diagrams can change how closely a ribbon touches a coupon, which no motion
of space does. Where there are no coupons, every smooth family comes from a motion of space.

## Main results

* `ComplementaryLemmas.spaceIsotopic_of_isDeformationStep`: this for diagrams over a Hausdorff surface.
* `ComplementaryLemmas.spaceIsotopic_toSurface_of_isDeformableTo`,
  `ComplementaryLemmas.eqvGen_isIsotopy_of_isDeformableTo`: this for diagrams over the square.
* `ComplementaryLemmas.isomorphic_of_isDeformationStep`,
  `ComplementaryLemmas.isomorphic_toSurface_of_isDeformableTo`,
  `ComplementaryLemmas.isomorphic_of_isDeformableTo`: so such diagrams are isomorphic.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open FurtherNotions FurtherNotions.RibbonGraphB.SurfaceDiagram FurtherNotions.SurfaceDeformation
open scoped ContDiff Topology Manifold

universe v u

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Diagrams without coupons that are joined by a smooth family are joined by motions of space. -/
theorem spaceIsotopic_of_isDeformationStep {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {U : Opens M}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F G : SurfaceDiagram U A B}
    (h : F.IsDeformationStep G) (h0 : F.graph.coupons = 0) : F.SpaceIsotopic G := by
  have hc (c : Fin F.graph.coupons) : False := (h0 ▸ c).elim0
  obtain ⟨F', G', γ, ν, κ, w, hF, hG, hs, hS, e0, e1, hw, hfree⟩ := exists_still_free_ends h
  have h := isomorphic_of_ribbon_motion hs (S := fun t => ofData _ (hS t)) (fun t => rfl)
    (fun c => (hc c).elim) (fun r hr e => ?_) 0 1
  · have e0 : F' = ofData _ (hS 0) := data_injective e0
    have e1 : G' = ofData _ (hS 1) := data_injective e1
    rw [← e0, ← e1] at h
    exact hF.trans _ _ _ (h.trans _ _ _ hG.symm)
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [Metric.ball_mem_nhds (level e) hw] with s hse t
    exact hfree r e ⟨hr, fun c => (hc c).elim⟩ t s (by rwa [Metric.mem_ball, Real.dist_eq] at hse)

/-- Diagrams without coupons that are joined by a smooth family are isomorphic. -/
theorem isomorphic_of_isDeformationStep {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {U : Opens M}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F G : SurfaceDiagram U A B}
    (h : F.IsDeformationStep G) (h0 : F.graph.coupons = 0) : F.Isomorphic G :=
  (spaceIsotopic_of_isDeformationStep h h0).isomorphic

/-- Diagrams over the square without coupons that can be deformed into each other are joined by
motions of space. -/
theorem spaceIsotopic_toSurface_of_isDeformableTo {A B : Boundary C} {F G : Diagram A B}
    (h : F.IsDeformableTo G) (h0 : F.graph.coupons = 0) :
    F.toSurface.SpaceIsotopic G.toSurface := by
  induction h with
  | rel F G r =>
    obtain r | r := r
    · have e : G.toSurface.figure = F.toSurface.figure :=
        G.figure_toSurface.trans ((congrArg _ r.symm).trans F.figure_toSurface.symm)
      exact Checks.SkeinCategory.spaceIsotopic_of_forgetParameters_eq (by rw [e])
    · exact spaceIsotopic_of_isDeformationStep (isDeformationStep_toSurface_iff.2 r) h0
  | refl F => exact Relation.EqvGen.refl _
  | symm F G h ih =>
    exact Relation.EqvGen.symm _ _ (ih ((Diagram.IsDeformableTo.coupons_eq_zero_iff h).2 h0))
  | trans F G H h _ ih ih' =>
    exact Relation.EqvGen.trans _ _ _ (ih h0)
      (ih' ((Diagram.IsDeformableTo.coupons_eq_zero_iff h).1 h0))

/-- Diagrams over the square without coupons that can be deformed into each other are isomorphic
over the open square of the plane. -/
theorem isomorphic_toSurface_of_isDeformableTo {A B : Boundary C} {F G : Diagram A B}
    (h : F.IsDeformableTo G) (h0 : F.graph.coupons = 0) :
    F.toSurface.Isomorphic G.toSurface :=
  (spaceIsotopic_toSurface_of_isDeformableTo h h0).isomorphic

/-- Between diagrams over the square without coupons that can be deformed into each other, finitely
many motions of space lead from the one to the other. -/
theorem eqvGen_isIsotopy_of_isDeformableTo {A B : Boundary C} {F G : Diagram A B}
    (h : F.IsDeformableTo G) (h0 : F.graph.coupons = 0) :
    Relation.EqvGen (fun E E' : Diagram A B => ∃ H, E.IsIsotopy H E') F G :=
  (Diagram.isomorphic_toSurface_iff_eqvGen F G).1 (spaceIsotopic_toSurface_of_isDeformableTo h h0)

/-- Diagrams over the square without coupons that can be deformed into each other are isomorphic
over the open square of the plane. By `ComplementaryLemmas.eqvGen_isIsotopy_of_isDeformableTo` motions of
space alone suffice. -/
theorem isomorphic_of_isDeformableTo {A B : Boundary C} {F G : Diagram A B}
    (h : F.IsDeformableTo G) (h0 : F.graph.coupons = 0) : F.toSurface.Isomorphic G.toSurface :=
  isomorphic_toSurface_of_isDeformableTo h h0

end ComplementaryLemmas
