/-
Every oriented code is a diagram of a link.
-/
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Diagram.Realization.Main

/-!
# Every oriented code is a diagram of a link

A code is planar, so it is the link diagram of a polygonal link, and hence, with the directions
of that link, a diagram of a smooth link in `ℝ³`.  Any other directions of the code differ from
these along whole components, so they are the directions of the link with some components
reversed.  Hence every oriented code is a diagram of a link.

This module does not need the Reidemeister theorem; `Canon.Lemmas.Diagram.ExistsLink` adds the
comparison with the code turned over, which does.

## Main results

* `Diagram.PD.IsMarking.exists_out_eq`: two directions of a code agree along a whole component or
  differ along a whole component.
* `Diagram.PD.IsDiagramOf.exists_reorient`: a diagram of a link is, with any other directions, a
  diagram of the link with some components reversed.
* `Diagram.PD.exists_isDiagramOf`: every oriented code is a diagram of a link in `ℝ³`.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- Two directions of a code agree along a whole component or differ along a whole component. -/
theorem IsMarking.exists_out_eq {D : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (o' : P.Orientation) :
    ∃ ε : Fin k → Bool, ∀ d, o'.out d = (o.out d != ε (comp d)) := by
  classical
  have hker : StateCircles.circleSetoid P.edge P.opp ≤
      Setoid.ker fun d => (o'.out d != o.out d) :=
    StateCircles.circleSetoid_le
      (fun d => by
        show (o'.out d != o.out d) = (o'.out (P.edge d) != o.out (P.edge d))
        rw [o'.out_edge, o.out_edge]
        cases o'.out d <;> cases o.out d <;> rfl)
      (fun d => by
        show (o'.out d != o.out d) = (o'.out (P.opp d) != o.out (P.opp d))
        rw [o'.out_opp, o.out_opp]
        cases o'.out d <;> cases o.out d <;> rfl)
  let ε : Fin k → Bool := fun i =>
    if hi : ∃ d, comp d = i then (o'.out hi.choose != o.out hi.choose) else false
  refine ⟨ε, fun d => ?_⟩
  have hi : ∃ d', comp d' = comp d := ⟨d, rfl⟩
  have h1 : ε (comp d) = (o'.out hi.choose != o.out hi.choose) := dif_pos hi
  have h2 : (o'.out hi.choose != o.out hi.choose) = (o'.out d != o.out d) :=
    hker (hm.rel_of_comp_eq hi.choose_spec)
  rw [h1, h2]
  cases o'.out d <;> cases o.out d <;> rfl

/-- A diagram of a link in `ℝ³` is, with any other directions of its darts, a diagram of the link
with some components reversed. -/
theorem IsDiagramOf.exists_reorient (h : P.IsDiagramOf o L) (o' : P.Orientation) :
    ∃ ε : Fin k → Bool, P.IsDiagramOf o' (L.reorient ε) := by
  obtain ⟨D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨ε, ho⟩ := hm.exists_out_eq o'
  exact ⟨ε, D.reorient ε, ⟨comp, _, hm.reorient ε ho⟩, hD.reorient ε⟩

/-- **Every oriented code is a diagram of a link** in `ℝ³`. -/
theorem exists_isDiagramOf (P : PD) (o : P.Orientation) :
    ∃ (k : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      P.IsDiagramOf o L := by
  obtain ⟨k, m, v, hv⟩ := P.isPlanar.exists_isDiagramOfPolygons
  obtain ⟨o₀, L, hL, -⟩ := hv.exists_isDiagramOf one_pos one_pos
  obtain ⟨ε, hε⟩ := hL.exists_reorient o
  exact ⟨k, L.reorient ε, hε⟩

end PD

end Diagram
