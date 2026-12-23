/-
The surface projection of a simple curve continues inside a component.
-/
import Canon.Lemmas.BorderedFloer.CurveLocalDegree
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.RiemannSurface.ComponentInterior

/-!
# Continuation inside a component

The interior points of a component of a bordered Riemann surface form a connected set.  So the
surface projection of a simple curve that is constant near no puncture at `-∞` of a component is
constant near no point of it, and otherwise it is constant on the whole component.

## Main result

* `BorderedFloer.Strips.IsSimpleCurve.eqOn_component_of_eventually_eq`: constant near a point of a
  component, so on the component.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.IsSimpleCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **Continuation.** If the surface projection is constant near a point of a component, it is
constant on the component. -/
theorem eqOn_component_of_eventually_eq
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {p q : X} {a : H.Surface}
    (hp : p ∈ connectedComponent q) (hev : ∀ᶠ r in 𝓝 p, u r = a) :
    EqOn u (fun _ => a) (connectedComponent q) := by
  set K := connectedComponent q ∩ (𝓡∂ 2).interior X
  set G := {r | ∀ᶠ r' in 𝓝 r, u r' = a}
  obtain ⟨U, hUo, hpU, hUC, -, hdense⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior hp
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hev
  obtain ⟨r₀, hr₀O, hr₀U, hr₀i⟩ := mem_closure_iff.1 (hdense hpU) O hOo hpO
  have hK : K ⊆ G := by
    refine (BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior
      q).subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨r₀, ⟨hUC hr₀U, hr₀i⟩, mem_of_superset (hOo.mem_nhds hr₀O) hO⟩ ?_
    rintro r ⟨hr, hrK⟩
    have hra : u r = a :=
      closure_minimal (fun z (hz : z ∈ G) => (hz.self_of_nhds : u z = a))
        (isClosed_singleton.preimage h.continuous.1) hr
    rcases h.local_cases hJ (fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hrK.2, hb⟩)
      with h1 | ⟨h1, -, -⟩
    · exact h1.mono fun z hz => hz.trans hra
    · obtain ⟨z, hz, hzG⟩ := mem_closure_iff_nhds.1 hr _ (eventually_nhdsWithin_iff.1 h1)
      by_cases hzr : z = r
      · exact hzr ▸ hzG
      · exact absurd (hzG.self_of_nhds.trans hra.symm) (hz hzr)
  intro r hr
  obtain ⟨U', hU'o, hrU', hU'C, -, hdense'⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior hr
  exact closure_minimal (fun z hz => (hK ⟨hU'C hz.1, hz.2⟩ : z ∈ G).self_of_nhds)
    (isClosed_singleton.preimage h.continuous.1) (hdense' hrU')

end BorderedFloer.Strips.IsSimpleCurve
