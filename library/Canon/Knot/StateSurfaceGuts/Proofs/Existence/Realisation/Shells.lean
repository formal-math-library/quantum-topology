/-
The spheres of the blocks, as sets.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Links
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.CutSphere

/-!
# Shells of regions

The shell of a region is the union of the sections of its members on their sides, of its discs in
its faces and of the squares over the gaps at its members.  The middles of the walls belong to
the shells of their regions only, and a side meets a shell in the sections of the members.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.middles`, `SkeinStructure.Guts.DiscSystem.regionShell`.
* `SkeinStructure.Guts.DiscSystem.IsPolygonChart`, `SkeinStructure.Guts.DiscSystem.IsSquareChart`:
  the charts of sections from which the charts of the blocks start.

## Main results

* `SkeinStructure.Guts.DiscSystem.side_mem_regionShell_iff`
* `SkeinStructure.Guts.DiscSystem.gapRegion_of_middle_mem_regionShell`
* `SkeinStructure.Guts.DiscSystem.regionShell_subset`
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {M : Mating D} {W : WallFamily M}

/-- The middles of the walls. -/
def middles (W : WallFamily M) : Set X :=
  ⋃ q : D.gaps, range fun a => W.wall q (a, 0)

/-- The shell of a region: sections, discs in the faces and squares over the gaps. -/
def regionShell (L : Links W) (Φ : Set (Set X)) : Set X :=
  D.memberSet Φ ∪ (⋃ F ∈ Φ, range (M.hull Φ F)) ∪
    ⋃ g ∈ {g : D.memberGaps | D.cellFaces g.1.1.2 g.1.2.1 = Φ}, range (L.link g)

variable (D) in
/-- A chart of the section of a cell on the disc `i` as a polygon, its pieces in equal steps. -/
def IsPolygonChart (i : Fin m) (V : Set (Σ i, Fin (D.sides i)))
    (pc : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) : Prop :=
  IsEmbedding pc ∧ range pc = (↑) ⁻¹' D.cellSection i V 0 ∧
    (∀ z, (pc z : ℂ) ∈ frontier (D.cellSection i V 0) ↔ ‖(z : ℂ)‖ = 1) ∧
    ∃ v : ℤ → Σ i, Fin (D.sides i), (∀ n, v n ∈ V) ∧ (∀ n, v (n + 1) = D.cellNext V (v n)) ∧
      (∀ n n', v n = v n' ↔ (V.ncard : ℤ) ∣ n' - n) ∧ (∀ x ∈ V, ∃ n, v n = x) ∧
      (∀ (n : ℤ) (a : I) (z : closedBall (0 : ℂ) 1),
        ((z : ℂ) = Circle.exp (pieceAngle V.ncard (2 * n) a) → pc z = D.edgeInterval V (v n) a) ∧
        ((z : ℂ) = Circle.exp (pieceAngle V.ncard (2 * n + 1) a) → pc z = D.gapPiece V (v n) a)) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        ∃ (n : ℤ) (a : I), (z : ℂ) = Circle.exp (pieceAngle V.ncard (2 * n) a) ∨
          (z : ℂ) = Circle.exp (pieceAngle V.ncard (2 * n + 1) a)

variable (D) in
/-- A chart of the section of a cell with two edges on the disc `i` as a square, the edges being
its lower and upper side. -/
def IsSquareChart (i : Fin m) (V : Set (Σ i, Fin (D.sides i)))
    (q : C(I × I, closedBall (0 : ℂ) 1)) : Prop :=
  IsEmbedding q ∧ range q = (↑) ⁻¹' D.cellSection i V 0 ∧
    (∀ p, q p ∈ D.edges i ↔ p.2 = 0 ∨ p.2 = 1) ∧
    ∃ s ∈ V, (∀ u, q (0, u) = D.gapPiece V (D.cellNext V s) (unitInterval.symm u)) ∧
      (∀ u, q (1, u) = D.gapPiece V s u) ∧ (∀ a, q (a, 0) = D.edgeInterval V s a) ∧
      ∀ a, q (a, 1) = D.edgeInterval V (D.cellNext V s) (unitInterval.symm a)

/-- Every cell has a polygon chart. -/
theorem exists_isPolygonChart (hX : IsPared P) (hD : D.IsPrime) {i : Fin m}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) : ∃ pc, D.IsPolygonChart i V pc := by
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V)
    (by have := two_le_ncard_of_mem_cells hD hV.1; omega)
  obtain ⟨v, -, hv, hv1, hvi, hvs⟩ := exists_cellCycle hD hV.1 hs
  obtain ⟨pc, h1, h2, h3, h4, h5⟩ := exists_cellPolygon hX hD hV hv hv1 hvi
  exact ⟨pc, h1, h2, h3, v, hv, hv1, hvi, hvs, h4, h5⟩

/-- A cell of two edges has a square chart. -/
theorem exists_isSquareChart (hX : IsPared P) (hD : D.IsPrime) {i : Fin m}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) (h : V.ncard = 2) :
    ∃ q, D.IsSquareChart i V q := by
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V) (by omega)
  obtain ⟨q, h1, h2, h3, -, h5, h6, h7, h8⟩ := exists_cellSquare hX hD hV h hs
  exact ⟨q, h1, h2, h3, s, hs, h5, h6, h7, h8⟩

/-- The members of a region on one side. -/
theorem side_mem_memberSet_iff {Φ : Set (Set X)} {w : Fin m × Bool}
    {z : closedBall (0 : ℂ) 1} :
    D.side w.1 w.2 z ∈ D.memberSet Φ ↔
      ∃ V ∈ D.cellsOn w.1, D.cellFaces w.2 V = Φ ∧ (z : ℂ) ∈ D.cellSection w.1 V 0 := by
  refine ⟨?_, fun ⟨V, hV, hf, hz⟩ => ⟨w, V, z, hV, hf, hz, rfl⟩⟩
  rintro ⟨w', V, z', hV, hf, hz, he⟩
  obtain ⟨hw, rfl⟩ := side_inj he
  obtain rfl : w' = w := hw
  exact ⟨V, hV, hf, hz⟩

/-- A square over a gap not held is a middle of a wall. -/
theorem link_mem_middles_iff (L : Links W) (g : D.memberGaps) (p : I × I) :
    L.link g p ∈ middles W ↔ ¬ D.HoldsGap g.1.2.1 g.1.2.2 := by
  rw [← L.link_mem_wall_iff g p]
  simp only [middles, mem_iUnion, mem_range, eq_comm]

/-- The middle of a wall meets a side in the chord of a gap of the region of the wall. -/
theorem exists_gap_of_middle_eq_side (L : Links W) {q : D.gaps} {a u : I} {w : Fin m × Bool}
    {z : closedBall (0 : ℂ) 1} (h : W.wall q ((a, u), 0) = D.side w.1 w.2 z) :
    ∃ (g : D.memberGaps) (v : I), g.1.1 = w ∧ ¬ D.HoldsGap g.1.2.1 g.1.2.2 ∧
      D.cellFaces g.1.1.2 g.1.2.1 = D.gapRegion q ∧ z = D.gapPiece g.1.2.1 g.1.2.2 v := by
  let g : D.memberGaps := ⟨q.1, q.2.1, q.2.2.1⟩
  rw [← L.link_eq_wall g q a u rfl] at h
  rcases L.eq_of_link_eq_side h with ⟨-, hw, hz⟩ | ⟨-, hw, hz⟩
  · exact ⟨g, u, hw, q.2.2.2, rfl, hz⟩
  · exact ⟨L.opp g, _, hw, fun hh => q.2.2.2 ((L.holdsGap_opp_iff g).1 hh), L.region_opp g, hz⟩

/-- A middle of a wall in the disc of a region in a face is on its rim, and the wall is one of the
region. -/
theorem middle_mem_hull (hD : D.IsPrime) (L : Links W) {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions)
    {F : Set X} (hF : F ∈ Φ) {q : D.gaps} {a : I × I}
    (h : W.wall q (a, 0) ∈ range (M.hull Φ F)) :
    D.gapRegion q = Φ ∧ W.wall q (a, 0) ∈ M.hull Φ F '' {z | ‖(z : ℂ)‖ = 1} := by
  obtain ⟨a, u⟩ := a
  let g : D.memberGaps := ⟨q.1, q.2.1, q.2.2.1⟩
  have hq : L.link g (a, u) = W.wall q ((a, u), 0) := L.link_eq_wall g q a u rfl
  obtain ⟨e, rfl, hFg⟩ := L.eq_of_link_mem_hull hD hΦ hF (hq ▸ h)
  rw [W.wall_end, W.width_zero] at h
  have hreg : D.gapRegion q = Φ :=
    ((M.seg_mem_hull_iff hΦ hF q e 0 a (by simp) ((M.isEmbedding_hull hΦ hF).2 h)).1 h).1
  refine ⟨hreg, hq ▸ ?_⟩
  rw [hFg, ← hreg]
  exact L.link_mem_hull hD g e a

/-- **The middle of a wall in a shell is of the region of the shell.** -/
theorem gapRegion_of_middle_mem_regionShell (hX : IsPared P) (hD : D.IsPrime) (L : Links W)
    {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions) {q : D.gaps} {a : I × I}
    (h : W.wall q (a, 0) ∈ regionShell L Φ) : D.gapRegion q = Φ := by
  obtain ⟨a, u⟩ := a
  rcases h with (h | h) | h
  · obtain ⟨w, V, z, hV, hf, hz, he⟩ := h
    obtain ⟨g, v, hw, -, hg, rfl⟩ := exists_gap_of_middle_eq_side L he.symm
    obtain rfl : g.1.2.1 = V := eq_of_mem_cellSection hX hD (hw ▸ g.2.1) hV (by simp) (by simp)
      (gapPiece_mem_cellSection hD (hw ▸ g.2.1) g.2.2 v) hz
    rw [← hg, hw, hf]
  · obtain ⟨F, hF, h⟩ := mem_iUnion₂.1 h
    exact (middle_mem_hull hD L hΦ hF h).1
  · obtain ⟨g, hg, p, hp⟩ := mem_iUnion₂.1 h
    have hq := L.link_eq_wall ⟨q.1, q.2.1, q.2.2.1⟩ q a u rfl
    rw [← hq] at hp
    rw [← (show D.cellFaces g.1.1.2 g.1.2.1 = Φ from hg)]
    let g₀ : D.memberGaps := ⟨q.1, q.2.1, q.2.2.1⟩
    by_contra hne
    refine disjoint_left.1 (L.disjoint_link g g₀ (fun e => hne ?_) fun e => hne ?_) ⟨p, hp⟩ ⟨_, rfl⟩
    · rw [← e]
      rfl
    · rw [← L.region_opp g, ← e]
      rfl

/-- **A side meets a shell in the sections of the members.** -/
theorem side_mem_regionShell_iff (hD : D.IsPrime) (L : Links W)
    {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions) {w : Fin m × Bool} {z : closedBall (0 : ℂ) 1} :
    D.side w.1 w.2 z ∈ regionShell L Φ ↔ D.side w.1 w.2 z ∈ D.memberSet Φ := by
  refine ⟨fun h => ?_, fun h => Or.inl (Or.inl h)⟩
  rcases h with (h | h) | h
  · exact h
  · obtain ⟨F, hF, h⟩ := mem_iUnion₂.1 h
    exact ((M.side_mem_hull_iff hΦ hF _ _ _).1 h).2
  · obtain ⟨g, hg, ⟨a, u⟩, hp⟩ := mem_iUnion₂.1 h
    rcases L.eq_of_link_eq_side hp with ⟨-, hw, rfl⟩ | ⟨-, hw, rfl⟩
    · exact side_mem_memberSet_iff.2 ⟨_, hw ▸ g.2.1, hw ▸ hg,
        gapPiece_mem_cellSection hD (hw ▸ g.2.1) g.2.2 _⟩
    · exact side_mem_memberSet_iff.2 ⟨_, hw ▸ (L.opp g).2.1, hw ▸ (L.region_opp g).trans hg,
        gapPiece_mem_cellSection hD (hw ▸ (L.opp g).2.1) (L.opp g).2.2 _⟩

/-- A shell lies on the sides, on the boundary and on the middles of the walls. -/
theorem regionShell_subset (hX : IsPared P) (L : Links W) {Φ : Set (Set X)}
    (hΦ : Φ ∈ D.regions) : regionShell L Φ ⊆ D.cut ∩ (D.cutSphere ∪ middles W) := by
  rintro x ((h | h) | h)
  · obtain ⟨w, V, z, -, -, -, rfl⟩ := h
    exact ⟨side_mem_cut _ _ _, Or.inl (Or.inl (mem_iUnion₂.2 ⟨_, _, z, rfl⟩))⟩
  · obtain ⟨F, hF, h⟩ := mem_iUnion₂.1 h
    have hxF := (M.isEmbedding_hull hΦ hF).2 h
    obtain ⟨w₀, V₀, -, rfl⟩ := hΦ
    obtain ⟨y, -, rfl⟩ := hF
    have := connectedComponentIn_subset _ _ hxF
    exact ⟨this.2, Or.inl (Or.inr (hX.subset_boundary this.1))⟩
  · obtain ⟨g, -, p, rfl⟩ := mem_iUnion₂.1 h
    refine ⟨L.link_mem_cut g p, ?_⟩
    by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · exact Or.inl (Or.inr ((L.link_mem_boundary_iff g p).2 (Or.inl hg)))
    · exact Or.inr ((link_mem_middles_iff L g p).2 hg)

end SkeinStructure.Guts.DiscSystem

end
