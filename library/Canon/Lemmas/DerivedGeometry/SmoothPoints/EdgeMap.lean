import Canon.DerivedGeometry.SingularityFunctional

/-!
# The map of dg algebras of an edge of dg points

## Main results

* `DerivedGeometry.Prestack.algebraEdge_edgeMap`, `DerivedGeometry.Prestack.eq_edgeMap`
* `DerivedGeometry.Prestack.carriesEvaluation_iff`, `DerivedGeometry.Prestack.agreeAlong_iff`: these
  are read on any map of dg algebras with that edge.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {g : Edge w w'}

/-- The edge of the map of dg algebras of an edge is the edge of algebras under it. -/
theorem algebraEdge_edgeMap (g : Edge w w') :
    (algebraEdge (edgeMap g)).edge = (dgPoints.algebra Y).app _ g.edge :=
  (existsUnique_algebraMap (g.map (dgPoints.algebra Y))).choose_spec.1

/-- It is the only map with that edge. -/
theorem eq_edgeMap {φ : (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w')).1}
    (h : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ g.edge) : φ = edgeMap g :=
  (existsUnique_algebraMap (g.map (dgPoints.algebra Y))).choose_spec.2 φ h

variable {K K' : Type u} [CommRing K] [CommRing K'] {γ : K →+* K'}
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}

/-- Evaluation is carried along an edge if the maps of dg algebras with that edge carry it. -/
theorem carriesEvaluation_iff : CarriesEvaluation g γ ev ev' ↔
    ∀ φ : (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ w')).1,
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ g.edge →
        ∀ x, γ (ev x) = ev' (zeroHomologyMap φ x) := by
  refine ⟨fun h φ hφ => ?_, fun h => h (edgeMap g) (algebraEdge_edgeMap g)⟩
  obtain rfl : φ = edgeMap g := eq_edgeMap hφ
  exact h

/-- Functionals agree along an edge if they do so on the classes related along the maps of dg
algebras of the smooth maps over it. -/
theorem agreeAlong_iff {B : ∀ c : SmoothChartAt Y w, DG.singularityFunctionals (c.eval ev)}
    {B' : ∀ c : SmoothChartAt Y w', DG.singularityFunctionals (c.eval ev')} :
    AgreeAlong g γ B B' ↔ ∀ (c : SmoothChartAt Y w) (c' : SmoothChartAt Y w')
      (e : Edge c.chart c'.chart) (d : Edge c.chart.1 w')
      (ψ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ c'.chart.1)).1),
      Nonempty (Edge.CompStruct c.edge g d) →
        Nonempty (Edge.CompStruct (e.map (smoothPoints Y).ι) c'.edge d) →
          (algebraEdge ψ).edge = (smoothPoints.algebra Y).app _ e.edge →
            ∀ ξ ξ', DG.IsRelatedClass ψ ξ ξ' → (B' c').1 ξ' = γ ((B c).1 ξ) := by
  refine ⟨fun h c c' e d ψ t t' he => ?_, fun h c c' e d t t' => h c c' e d
    (edgeMap (e.map (smoothPoints Y).ι)) t t' (algebraEdge_edgeMap (e.map (smoothPoints Y).ι))⟩
  obtain rfl : ψ = edgeMap (e.map (smoothPoints Y).ι) := eq_edgeMap he
  exact h c c' e d t t'

end DerivedGeometry.Prestack
