/-
The values of a cohomology class on the edges of a ribbon graph, and compatible triples.
-/
import Canon.CGP.CompatibleTriple
import Canon.Lemmas.Checks.RibbonGraph.Meridian.FreelyHomotopic
import Canon.Lemmas.RibbonGraph.MeridianDisc

/-!
# The colouring of the edges of a ribbon graph by a cohomology class

Let `T` be a ribbon graph in an oriented 3-manifold `M` and `w` a class of `H¹(M ∖ T; G)`.  The
definition of a compatible triple in the source rests on a map `g_w` on the edges of `T`, the value
of `w` on *a* meridian of the edge; that this makes sense is left to the reader there.
`CGP.IsCompatible` asks its condition of every meridian of every edge instead.  Here the map is
constructed: all the meridians of an edge have the same value, and each edge has one.  So a triple
is compatible exactly when the colour of each edge `e` has the degree `g_w(e)`, and it is enough to
look at one meridian of each edge.

## Main results

* `Checks.CompatibleTriple.existsUnique_edgeValue`: the map `g_w` exists and is unique.
* `Checks.CompatibleTriple.isCompatible_iff_edgeValue`: compatibility through the map `g_w`.
* `Checks.CompatibleTriple.isCompatible_iff_exists_isMeridian`: one meridian of each edge is
  enough.
-/

open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory
open Checks.RibbonGraph (evalLoop_eq_of_isMeridian)
open scoped Manifold ContDiff

noncomputable section

namespace Checks.CompatibleTriple

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : Type} [AddCommGroup G]

/-- **The map `g_w` on the edges.**  For a ribbon graph `T` in an oriented 3-manifold and a class
`w` of `H¹(M ∖ T; G)` there is one and only one map from the edges of `T` to `G` that takes on every
edge the value of `w` on every meridian of this edge. -/
theorem existsUnique_edgeValue (T : InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) :
    ∃! g : {e : Set M // ∃ X, T.IsEdge e X} → G,
      ∀ (e : {e : Set M // ∃ X, T.IsEdge e X}) (μ : C(Circle, ↥(T.support)ᶜ)), T.IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = g e := by
  choose m hm using fun e : {e : Set M // ∃ X, T.IsEdge e X} =>
    e.2.elim fun _ h => h.exists_isMeridian
  refine ⟨fun e => singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop (m e)) w,
    fun e μ hμ => evalLoop_eq_of_isMeridian w hμ (hm e), fun g hg => ?_⟩
  funext e
  exact (hg e (m e) (hm e)).symm

variable {r : ℕ} [NeZero r]

/-- **Compatibility through the map `g_w`.**  Let `g` be the map on the edges of `T` given by the
values of the class on their meridians.  The triple is compatible exactly when every edge `e` of
colour `X` has `X` in the part of degree `g e` of the category of weight modules. -/
theorem isCompatible_iff_edgeValue (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (g : {e : Set M // ∃ X, T.IsEdge e X} → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : ∀ (e : {e : Set M // ∃ X, T.IsEdge e X}) (μ : C(Circle, ↥(T.support)ᶜ)),
      T.IsMeridian e μ → singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w = g e) :
    CGP.IsCompatible r T w ↔ ∀ (e : Set M) (X : WeightModuleB r) (he : T.IsEdge e X),
      WeightModuleB.hasDegree r (g ⟨e, X, he⟩) X := by
  constructor
  · intro h e X he
    obtain ⟨μ, hμ⟩ := he.exists_isMeridian
    exact hg ⟨e, X, he⟩ μ hμ ▸ h e X he μ hμ
  · intro h e X he μ hμ
    exact (hg ⟨e, X, he⟩ μ hμ).symm ▸ h e X he

/-- **One meridian of each edge is enough.**  The triple is compatible exactly when every edge has
a meridian on which the class takes the degree of the colour of the edge. -/
theorem isCompatible_iff_exists_isMeridian (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    CGP.IsCompatible r T w ↔ ∀ (e : Set M) (X : WeightModuleB r), T.IsEdge e X →
      ∃ μ : C(Circle, ↥(T.support)ᶜ), T.IsMeridian e μ ∧
        WeightModuleB.hasDegree r
          (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop μ) w) X := by
  constructor
  · intro h e X he
    obtain ⟨μ, hμ⟩ := he.exists_isMeridian
    exact ⟨μ, hμ, h e X he μ hμ⟩
  · intro h e X he μ hμ
    obtain ⟨μ', hμ', hX⟩ := h e X he
    exact (evalLoop_eq_of_isMeridian w hμ hμ').symm ▸ hX

end Checks.CompatibleTriple
