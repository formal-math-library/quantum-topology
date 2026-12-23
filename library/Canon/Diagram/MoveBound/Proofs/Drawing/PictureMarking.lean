/-
The picture of a sketched code is marked by the code.
-/
import Canon.Diagram.MoveBound.Proofs.Drawing.SlotTable
import Canon.Diagram.MoveBound.Proofs.Drawing.TopRow
import Canon.Lemmas.LowDimensionalTopology.Drawing.GridCaps
import Canon.Lemmas.LowDimensionalTopology.Drawing.RankGrid
import Canon.Lemmas.LowDimensionalTopology.Drawing.SketchRoot

/-!
# The picture of a sketched code

The walk of a sketch of the code of a knot diagram gives a grid diagram whose picture is marked by
the code, the dart of the top row being outer.

## Main results

* `LowDimensionalTopology.exists_pictured_of_sketch`: the grid diagram, its picture and the marking.
-/

open Real Set Grid.RoundStair Diagram Diagram.PlaneDiagram Diagram.PD
open scoped Real

noncomputable section

namespace LowDimensionalTopology

open GridPicture

/-- **The picture of a sketched code.**  A sketch of the whole code, with the darts `d` in the
order of the strand, gives a grid diagram with at least as many caps as the code has crossings
whose picture is marked by the code; the dart of the top row is outer. -/
theorem exists_pictured_of_sketch {P : PD} {o : P.Orientation} (hloops : P.loops = 0)
    (hc : 0 < P.numCrossings) {s : Sketch P.numCrossings}
    (hs : s.IsValid P.edge P.oddOver Finset.univ []) {m : ℕ} [NeZero m] {d : Fin m → P.Dart}
    (hout : ∀ t, o.out (d t) = true) (hedge : ∀ t, P.edge (d t) = P.opp (d (t + 1)))
    (hbij : Function.Bijective fun x : Fin m × Bool => if x.2 then d x.1 else P.edge (d x.1)) :
    ∃ (n : ℕ) (G : Grid.Diagram n) (D : PlaneDiagram 1) (comp : P.Dart → Fin 1)
      (par : P.Dart → ℝ), 2 * n = Multiset.card s.pts ∧ IsPictured G D ∧
        P.IsMarking o D comp par ∧ P.numCrossings ≤ (GridTilt.caps G).card ∧
        ∀ x, s.HasTopRow x → IsOuterDart o D comp par x := by
  obtain ⟨N, Z, C, hdec, off, hwalk, hpts, hoffm, hoffb, hCiff, hoff, hinfix⟩ :=
    hs.exists_walk P.edge_edge (fun t => hedge t) hbij
  obtain ⟨n, j, hn2, hcard, hT, hmem, hainj, hbinj, hX⟩ :=
    hwalk.exists_cornerData (by simpa using hs.board) hpts
  have hn : 0 < n := by omega
  obtain ⟨G, i₀, hper, hord⟩ := exists_grid_of_corners hn2 (fun q => (hT.turn_periodic q).1)
    (fun q => (hT.turn_periodic q).2) hainj hbinj
  have hO : InOrder Z j (gridColumns G i₀) (gridRows G i₀) :=
    ⟨fun q q' => (hord q q').1, fun q q' => (hord q q').2⟩
  obtain ⟨D, hD⟩ := exists_isPicture (isLoose_of_isCorners (isCorners_grid hper))
    (isLevels_gridLevel n (gridColumns G i₀) (gridRows G i₀)) hn
  obtain ⟨K, cc, hcc, hsmall, hl, hcur, hover⟩ := hD.exists_isOver_iff
  have hW : IsWalkPicture s d N n Z C j off (gridColumns G i₀) (gridRows G i₀) K cc D :=
    ⟨hT, fun t h => (hCiff _ (hoffb t).1 (hoffb t).2).1 h t rfl, hoffm, hoffb, hoff, hX, hainj,
      hbinj, hO, hn, hl, hsmall, hcc, hcur, hover⟩
  obtain ⟨slot, hx, hslot, hslot_opp, hfst⟩ := exists_slot hout hedge hbij
  obtain ⟨T, hTt, hm⟩ := hW.exists_marking hloops hc (fun c => hs.over_eq c (Finset.mem_univ c))
    hx hslot hslot_opp hfst hedge
  refine ⟨n, G, D, fun _ => 0, fun x => T (slot x) * (π / n), hcard, ⟨i₀, hper, hD⟩, hm,
    ?_, fun x ⟨R, S, hRS, hR, hS, hlt⟩ => ?_⟩
  · have hcaps := hs.card_le_capRows
    rw [Finset.card_univ, Fintype.card_fin] at hcaps
    refine hcaps.trans (card_le_card_caps hper hT hO hainj hmem (fun R hR => ?_) fun y hy => ?_)
    · rw [← hpts] at hR
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hR
      rw [Finset.filter_val, Multiset.mem_filter] at hk
      obtain ⟨l, hl⟩ := (hT.corner_iff _).1 hk.2
      exact ⟨l, by rw [hl]⟩
    · simp only [Sketch.capRows, Finset.mem_filter, Multiset.mem_toFinset,
        Multiset.mem_map] at hy
      exact hy
  have hH : ∀ q, turnY Z j q ≤ s.height := fun q => hs.board.le_height _ (hmem _)
  rcases hx x with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at hRS ⊢
    obtain ⟨k, hk1, hk2, rfl, rfl, hkC⟩ := hinfix _ R S hRS
    exact (hW.isOuterDart_top hslot hout hedge hTt hm hH hk1 hk2 hkC hR hS).1 hlt
  · have e' : x = P.edge (d (slot x - 1)) := by rw [hedge, sub_add_cancel]; exact e
    rw [e'] at hRS ⊢
    rw [hs.path_edge] at hRS
    have := List.reverse_infix.2 hRS
    simp only [List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] at this
    obtain ⟨k, hk1, hk2, rfl, rfl, hkC⟩ := hinfix _ S R this
    exact (hW.isOuterDart_top hslot hout hedge hTt hm hH hk1 hk2 hkC hS hR).2 hlt

end LowDimensionalTopology
