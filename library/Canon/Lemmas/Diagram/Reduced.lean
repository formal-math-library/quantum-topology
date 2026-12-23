/-
Nugatory crossings and the cut test for planar diagram codes.
-/
import Canon.Diagram.Reduced
import Canon.Lemmas.Diagram.CutCrossing

/-!
# Reduced diagrams: nugatory crossings are cut crossings

On a planar code, cutting out a nugatory crossing leaves a picture in several pieces.  Hence a
planar code that is not reducible in the sense of the cut test has no nugatory crossing.
Conversely, on a connected code a crossing whose removal disconnects the picture is nugatory.  So
for connected planar codes `Diagram.PD.IsReducible` is the negation of `Diagram.PD.IsReduced`.
-/

namespace Diagram

namespace PD

variable (D : PD)

/-- A code is connected exactly when its connected pieces with crossings and its components
without crossings number one in all. -/
theorem isConnected_iff_numPieces_add_loops : D.IsConnected ↔ D.numPieces + D.loops = 1 := by
  unfold IsConnected
  change (_ ∨ (_ ∧ (SimpleGraph.fromRel D.Adj).Connected)) ↔ _
  rw [D.connected_fromRel_adj_iff]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [D.numPieces_eq_zero_iff.2 h0, h1]
    · rw [h0, h1]
  · intro h
    rcases Nat.eq_zero_or_pos D.numPieces with h0 | h0
    · exact Or.inl ⟨D.numPieces_eq_zero_iff.1 h0, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- Membership in the sets of the search that avoids a crossing. -/
theorem mem_ballAvoiding_succ (c c' : D.Crossing) (k : ℕ) (x : D.Crossing) :
    x ∈ D.ballAvoiding c c' (k + 1) ↔
      x ∈ D.ballAvoiding c c' k ∨ x ≠ c ∧ ∃ y ∈ D.ballAvoiding c c' k, D.Adj y x := by
  simp only [ballAvoiding, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and, Adj]

variable {D}

/-- Cutting a nugatory crossing out of a planar code leaves a picture in at least two pieces. -/
theorem IsNugatory.one_lt_numPiecesWithout (hP : D.IsPlanar) {c : D.Crossing}
    (h : D.IsNugatory c) : 1 < D.numPiecesWithout c := by
  obtain ⟨i, j, hij, hs⟩ := h
  have h2 := D.one_lt_card_search_of_sameCycle hP hij hs (B := D.ballAvoiding c)
    (fun _ => rfl) (D.mem_ballAvoiding_succ c)
  unfold numPiecesWithout
  omega

/-- A planar code with a nugatory crossing is reducible in the sense of the cut test. -/
theorem IsNugatory.isReducible (hP : D.IsPlanar) {c : D.Crossing} (h : D.IsNugatory c) :
    D.IsReducible :=
  ⟨c, h.one_lt_numPiecesWithout hP⟩

/-- A planar code that the cut test does not find reducible has no nugatory crossing. -/
theorem isReduced_of_not_isReducible (hP : D.IsPlanar) (hr : ¬ D.IsReducible) : D.IsReduced :=
  fun _ h => hr (h.isReducible hP)

/-- On a connected code, planar or not, a crossing whose removal leaves a picture in several
pieces is nugatory. -/
theorem isNugatory_of_one_lt_numPiecesWithout (hC : D.IsConnected) {c : D.Crossing}
    (h : 1 < D.numPiecesWithout c) : D.IsNugatory c := by
  have hpos : 0 < D.numPieces := D.numPieces_pos_iff.2 c.pos
  have hC' : D.numPieces + D.loops = 1 := D.isConnected_iff_numPieces_add_loops.1 hC
  refine D.exists_sameCycle_of_one_lt_card_search (by omega) (B := D.ballAvoiding c)
    (fun _ => rfl) (D.mem_ballAvoiding_succ c) ?_
  unfold numPiecesWithout at h
  omega

/-- On a connected planar code, a crossing is nugatory exactly when cutting it out leaves a
picture in several pieces. -/
theorem isNugatory_iff_one_lt_numPiecesWithout (hP : D.IsPlanar) (hC : D.IsConnected)
    {c : D.Crossing} : D.IsNugatory c ↔ 1 < D.numPiecesWithout c :=
  ⟨fun h => h.one_lt_numPiecesWithout hP, isNugatory_of_one_lt_numPiecesWithout hC⟩

/-- A connected planar code is reducible in the sense of the cut test exactly when it has a
nugatory crossing. -/
theorem isReducible_iff_exists_isNugatory (hP : D.IsPlanar) (hC : D.IsConnected) :
    D.IsReducible ↔ ∃ c, D.IsNugatory c :=
  exists_congr fun _ => (isNugatory_iff_one_lt_numPiecesWithout hP hC).symm

/-- For connected planar codes the two notions of a reduced diagram agree: the cut test fails
exactly when no crossing is nugatory. -/
theorem isReducible_iff_not_isReduced (hP : D.IsPlanar) (hC : D.IsConnected) :
    D.IsReducible ↔ ¬ D.IsReduced := by
  rw [isReducible_iff_exists_isNugatory hP hC, IsReduced, not_forall_not]

end PD

end Diagram
