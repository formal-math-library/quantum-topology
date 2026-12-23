/-
Every knot diagram is drawn by a small grid diagram, up to isotopy of the plane.
-/
import Canon.Diagram.MoveBound.Proofs.Drawing.PictureMarking
import Canon.Diagram.MoveBound.Proofs.Drawing.Traversal
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.LowDimensionalTopology.Drawing.SketchExists
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.CrossingsCard

/-!
# Drawing a knot diagram on a grid

The code of a knot diagram with `c` crossings is sketched with the outer face of the diagram
outside.  The grid diagram of the sketch has size at most `4 c`, at most `c` crossings and at least
`c` caps, and its picture is plane isotopic to the diagram.

## Main results

* `LowDimensionalTopology.exists_pictured_of_diagram`: the drawing.
-/

open Diagram Diagram.PlaneDiagram Diagram.PD

noncomputable section

namespace LowDimensionalTopology

open GridPicture

/-- **The drawing.**  A knot diagram with `c ≥ 1` crossings is plane isotopic to the picture of a
grid diagram of size at most `4 c` with at most `c` crossings and at least `c` caps. -/
theorem exists_pictured_of_diagram {c : ℕ} {D : PlaneDiagram 1} (hc : D.crossingNumber = c)
    (hpos : 1 ≤ c) : ∃ (n : ℕ) (G : Grid.Diagram n) (D₀ : PlaneDiagram 1), D.PlaneIsotopic D₀ ∧
      IsPictured G D₀ ∧ n ≤ 4 * c ∧ (GridTilt.crossings G).card ≤ c ∧
      c ≤ (GridTilt.caps G).card := by
  obtain ⟨P, o, comp, par, hm⟩ := exists_presents D
  have hnum : P.numCrossings = c := hm.numCrossings_eq.trans hc
  obtain ⟨x, hx⟩ : D.crossings.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (show D.crossings.ncard ≠ 0 by
      rw [show D.crossings.ncard = D.crossingNumber from rfl, hc]; omega)
  have hall : ∀ i, ∃ t, D i t ∈ D.crossings := by
    intro i
    obtain ⟨a, b, u, v, hu, -, -⟩ := id hx
    exact ⟨u, by rw [Subsingleton.elim i a, hu]; exact hx⟩
  have hloops : P.loops = 0 := by
    rw [hm.2.2.2.2.2.2]
    exact Nat.card_eq_zero.2 (Or.inl ⟨fun i => (hall i.1).elim fun t ht => i.2 t ht⟩)
  obtain ⟨d₀, hd₀⟩ := exists_isOuterDart hm one_pos hall
  obtain ⟨s, x, hs, hxd, htop⟩ := Sketch.exists_isValid_top P.oddOver P.edge_edge P.edge_ne
    (fun z hz hk => hm.isPlanar.exists_flow_potential z hz hk) d₀
  obtain ⟨m, _, d, -, hout, hedge, hbij⟩ := exists_traversal hm (by omega)
  obtain ⟨n, G, D₀, comp', par', hn, hpic, hm', hcaps, houter⟩ :=
    exists_pictured_of_sketch hloops (by omega) hs hout hedge hbij
  have hd₀' : IsOuterDart o D₀ comp' par' d₀ := by
    rcases hxd with rfl | rfl
    · exact houter _ htop
    · refine (houter _ htop).of_sameCycle hm' ⟨1, ?_⟩
      rw [zpow_one, Equiv.Perm.mul_apply]
      show P.rot (P.edge (P.edge (d₀.1, d₀.2 + 3))) = d₀
      rw [P.edge_edge]
      simp [PD.rot, add_assoc, show (3 : ZMod 4) + 1 = 0 from rfl]
  have hcard := hs.card_le
  rw [Finset.card_univ, Fintype.card_fin, List.length_nil, add_zero, ← hn] at hcard
  have hconn : D.MeetsConnected := fun i i' => Subsingleton.elim i i' ▸ Relation.ReflTransGen.refl
  refine ⟨n, G, D₀, planeIsotopic_of_isOuterDart hm hm' hconn one_pos hd₀ hd₀', hpic, by omega,
    ?_, by omega⟩
  rw [← hnum, hm'.numCrossings_eq]
  exact hpic.card_crossings_le

end LowDimensionalTopology
