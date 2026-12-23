/-
The shape of the submanifold that realises the chords.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Members
import Canon.Lemmas.SkeinStructure.Guts.BandChains

/-!
# The shape of the realisation

The regions are the sets of faces of the cells on the sides.  Given a block for every region, the
realisation is the union of the blocks and of the sections times the closed slabs.

The blocks are bounded on the spheres of their balls by discs in the faces, the sections, the
rectangles over held gaps and walls.  The chords of the gaps are paired by segments in the faces
(`Mating`), the pairs bound two-sided walls (`WallFamily`), and the walls cut the blocks from the
balls (`Blocks`).

## Main definitions

* `SkeinStructure.Guts.DiscSystem.regions`, `SkeinStructure.Guts.DiscSystem.realisation`.
* `SkeinStructure.Guts.DiscSystem.Mating`, `SkeinStructure.Guts.DiscSystem.WallFamily`,
  `SkeinStructure.Guts.DiscSystem.Blocks`.

## Main results

* `SkeinStructure.Guts.DiscSystem.finite_regions`: the regions are finitely many.
-/

open Set Metric Topology
open scoped unitInterval ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The sets of faces of the cells on the sides. -/
def regions : Set (Set (Set X)) :=
  {Φ | ∃ (w : Fin m × Bool) (V : Set (Σ i, Fin (D.sides i))),
    V ∈ D.cellsOn w.1 ∧ D.cellFaces w.2 V = Φ}

variable (D) in
/-- The sections times the closed slabs, with the blocks `K` of the regions. -/
def realisation (K : Set (Set X) → Set X) : Set X :=
  (⋃ i, D.slab i '' (D.sectionSet 0 i ×ˢ Icc (-1) 1)) ∪ ⋃ Φ ∈ D.regions, K Φ

variable (D) in
/-- The faces of the region of a gap. -/
def gapRegion (q : D.gaps) : Set (Set X) :=
  D.cellFaces q.1.1.2 q.1.2.1

variable (D) in
/-- The point of parameter `u` on the chord of a gap, on its side. -/
def gapSide (q : D.gaps) (t : ℝ) (u : I) : X :=
  D.side q.1.1.1 q.1.1.2 (D.gapPoint q t u)

/-- A parameter of the interval, or the opposite one. -/
def turn (r : Bool) (u : I) : I :=
  bif r then unitInterval.symm u else u

/-- A reflected end of the interval. -/
theorem turn_endPoint (r e : Bool) : turn r (endPoint e) = endPoint (r ^^ e) := by
  cases r <;> cases e <;> simp [turn, endPoint]

variable (D) in
/-- The points of the sides in the sections of the members of a region at the parameter `0`. -/
def memberSet (Φ : Set (Set X)) : Set X :=
  {x | ∃ (w : Fin m × Bool) (V : Set (Σ i, Fin (D.sides i))) (z : closedBall (0 : ℂ) 1),
    V ∈ D.cellsOn w.1 ∧ D.cellFaces w.2 V = Φ ∧ (z : ℂ) ∈ D.cellSection w.1 V 0 ∧
      D.side w.1 w.2 z = x}

/-- The chords of the gaps paired by segments in the faces, with the discs that the regions
have in their faces. -/
structure Mating (D : DiscSystem P m) where
  /-- The gap across the wall. -/
  mate : D.gaps → D.gaps
  /-- Whether the wall exchanges the ends. -/
  rev : D.gaps → Bool
  /-- The segments from the ends of the chord of a gap. -/
  seg : D.gaps → Bool → C(ℝ × I, X)
  mate_mate (q : D.gaps) : mate (mate q) = q
  mate_side_ne (q : D.gaps) : (mate q).1.1 ≠ q.1.1
  rev_mate (q : D.gaps) : rev (mate q) = rev q
  region_mate (q : D.gaps) : D.gapRegion (mate q) = D.gapRegion q
  seg_zero (q : D.gaps) (e : Bool) {t : ℝ} (ht : |t| ≤ 1) :
    seg q e (t, 0) = D.gapSide q t (endPoint e)
  seg_one (q : D.gaps) (e : Bool) {t : ℝ} (ht : |t| ≤ 1) :
    seg q e (t, 1) = D.gapSide (mate q) t (turn (rev q) (endPoint e))
  seg_mem (q : D.gaps) (e : Bool) {t : ℝ} (ht : |t| ≤ 1) (u : I) :
    seg q e (t, u) ∈ D.face (D.gapSide q t (endPoint e)) ∧ seg q e (t, u) ∈ P \ parabolic P ∧
      ((∃ i b z, seg q e (t, u) = D.side i b z) → u = 0 ∨ u = 1)
  seg_mate (q : D.gaps) (e : Bool) {t : ℝ} (ht : |t| ≤ 1) (u : I) :
    seg (mate q) (bif rev q then !e else e) (t, u) = seg q e (t, unitInterval.symm u)
  seg_inj {q q' : D.gaps} {e e' : Bool} {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {u u' : I} :
    seg q e (t, u) = seg q' e' (t', u') → t' = t ∧ ((q' = q ∧ e' = e ∧ u' = u) ∨
      (q' = mate q ∧ e' = (bif rev q then !e else e) ∧ u' = unitInterval.symm u))
  /-- The disc of a region in one of its faces. -/
  hull : Set (Set X) → Set X → C(closedBall (0 : ℂ) 1, X)
  isEmbedding_hull {Φ : Set (Set X)} {F : Set X} :
    Φ ∈ D.regions → F ∈ Φ → IsEmbedding (hull Φ F) ∧ range (hull Φ F) ⊆ F
  side_mem_hull_iff {Φ : Set (Set X)} {F : Set X} : Φ ∈ D.regions → F ∈ Φ → ∀ i b z,
    D.side i b z ∈ range (hull Φ F) ↔ D.side i b z ∈ F ∩ D.memberSet Φ
  parabolic_mem_hull_iff {Φ : Set (Set X)} {F : Set X} : Φ ∈ D.regions → F ∈ Φ →
    ∀ x ∈ F ∩ parabolic P, x ∈ range (hull Φ F) ↔
      (connectedComponentIn (parabolic P ∩ D.cut) x ∩ D.memberSet Φ).Nonempty
  seg_mem_hull_iff {Φ : Set (Set X)} {F : Set X} : Φ ∈ D.regions → F ∈ Φ →
    ∀ q e t u, |t| ≤ 1 → seg q e (t, u) ∈ F →
      (seg q e (t, u) ∈ range (hull Φ F) ↔ D.gapRegion q = Φ ∧ t ≤ 0)
  disjoint_hull {Φ Φ' : Set (Set X)} {F : Set X} : Φ ∈ D.regions → Φ' ∈ D.regions → F ∈ Φ →
    F ∈ Φ' → Φ ≠ Φ' → Disjoint (range (hull Φ F)) (range (hull Φ' F))
  rim_hull {Φ : Set (Set X)} {F : Set X} : Φ ∈ D.regions → F ∈ Φ →
    hull Φ F '' {z | ‖(z : ℂ)‖ = 1} = {x ∈ range (hull Φ F) |
      (∃ i b z, x = D.side i b z) ∨ x ∈ parabolic P ∨ ∃ q e u, x = seg q e (0, u)}

/-- Two-sided walls on the rims of the paired chords and segments. -/
structure WallFamily (M : Mating D) where
  /-- The parameter of the chords over the height in a wall. -/
  width : ℝ → ℝ
  /-- The wall of a gap. -/
  wall : D.gaps → (I × I) × ℝ → X
  continuous_width : Continuous width
  strictMono_width : StrictMono width
  width_zero : width 0 = 0
  abs_width_le (t : ℝ) : |width t| ≤ 1
  isEmbedding_wall (q : D.gaps) : IsEmbedding (wall q)
  isOpen_wall (q : D.gaps) : IsOpen (Subtype.val ⁻¹' range (wall q) : Set D.cut)
  range_wall_subset (q : D.gaps) :
    range (wall q) ⊆ connectedComponentIn D.cut (D.gapSide q 0 0)
  wall_left (q : D.gaps) (u : I) (t : ℝ) : wall q ((0, u), t) = D.gapSide q (width t) u
  wall_right (q : D.gaps) (u : I) (t : ℝ) :
    wall q ((1, u), t) = D.gapSide (M.mate q) (width t) (turn (M.rev q) u)
  wall_end (q : D.gaps) (e : Bool) (a : I) (t : ℝ) :
    wall q ((a, endPoint e), t) = M.seg q e (width t, a)
  wall_mate (q : D.gaps) (a u : I) (t : ℝ) :
    wall (M.mate q) ((a, u), t) = wall q ((unitInterval.symm a, turn (M.rev q) u), t)
  mem_boundary_iff (q : D.gaps) (p : (I × I) × ℝ) :
    wall q p ∈ TopManifold.boundary 3 X ↔ p.1.2 = 0 ∨ p.1.2 = 1
  mem_iff (q : D.gaps) (p : (I × I) × ℝ) :
    wall q p ∈ P ↔ p.1.2 = 0 ∨ p.1.2 = 1
  notMem_parabolic (q : D.gaps) (p : (I × I) × ℝ) : wall q p ∉ parabolic P
  side_mem (q : D.gaps) (p : (I × I) × ℝ) :
    (∃ i b z, wall q p = D.side i b z) → p.1.1 = 0 ∨ p.1.1 = 1
  disjoint_wall (q q' : D.gaps) : q' ≠ q → q' ≠ M.mate q →
    Disjoint (range (wall q)) (range (wall q'))

/-- The blocks cut from the balls by the walls, with their charts. -/
structure Blocks {M : Mating D} (W : WallFamily M) where
  /-- The block of a region. -/
  block : Set (Set X) → Set X
  /-- The square on the section of a cell with two edges. -/
  square : Set (Σ i, Fin (D.sides i)) → C(I × I, closedBall (0 : ℂ) 1)
  /-- The chart of the section of a cell with more edges. -/
  polygonChart : Set (Σ i, Fin (D.sides i)) → C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)
  isCompact_block {Φ : Set (Set X)} : Φ ∈ D.regions → IsCompact (block Φ)
  isPreconnected_block {Φ : Set (Set X)} : Φ ∈ D.regions → IsPreconnected (block Φ)
  block_subset {Φ : Set (Set X)} : Φ ∈ D.regions → block Φ ⊆ D.cut
  subset_closure_interior {Φ : Set (Set X)} :
    Φ ∈ D.regions → block Φ ⊆ closure (interior (block Φ))
  disjoint_block {Φ Φ' : Set (Set X)} :
    Φ ∈ D.regions → Φ' ∈ D.regions → Φ ≠ Φ' → Disjoint (block Φ) (block Φ')
  side_mem_block_iff {Φ : Set (Set X)} : Φ ∈ D.regions → ∀ i b z,
    D.side i b z ∈ block Φ ↔ D.side i b z ∈ D.memberSet Φ
  wall_mem_block_iff {Φ : Set (Set X)} : Φ ∈ D.regions → ∀ q p,
    W.wall q p ∈ block Φ ↔ D.gapRegion q = Φ ∧ p.2 ≤ 0
  block_mem_nhdsWithin {Φ : Set (Set X)} : Φ ∈ D.regions → ∀ x ∈ block Φ,
    (∀ q a, x ≠ W.wall q (a, 0)) → block Φ ∈ 𝓝[D.cut] x
  square_spec {i : Fin m} {V : Set (Σ i, Fin (D.sides i))} : V ∈ D.cellsOn i → V.ncard = 2 →
    IsEmbedding (square V) ∧ range (square V) = (↑) ⁻¹' D.cellSection i V 0 ∧
      ∀ p, square V p ∈ D.edges i ↔ p.2 = 0 ∨ p.2 = 1
  polygonChart_spec {i : Fin m} {V : Set (Σ i, Fin (D.sides i))} : V ∈ D.cellsOn i →
    3 ≤ V.ncard → IsEmbedding (polygonChart V) ∧
      range (polygonChart V) = (↑) ⁻¹' D.cellSection i V 0
  exists_prismChart {Φ : Set (Set X)} : Φ ∈ D.regions → Φ.ncard = 2 →
    ∃ H : closedBall (0 : ℂ) 1 × I → X, IsEmbedding H ∧ range H = block Φ ∧
      (∀ p, H p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      ∀ (w : Fin m × Bool) (V : Set (Σ i, Fin (D.sides i))) (z : closedBall (0 : ℂ) 1) (u : I),
        V ∈ D.cellsOn w.1 → D.cellFaces w.2 V = Φ → H (z, u) ∈ range (D.side w.1 w.2) →
          ∃ a r, ∀ u', H (z, u') = D.side w.1 w.2 (square V (a, turn r u'))
  exists_stepChart {w w' : Fin m × Bool} {V V' : Set (Σ i, Fin (D.sides i))} :
    V ∈ D.cellsOn w.1 → V' ∈ D.cellsOn w'.1 → w ≠ w' → 3 ≤ V.ncard →
    D.cellFaces w'.2 V' = D.cellFaces w.2 V →
    ∃ (H : closedBall (0 : ℂ) 1 × I → X) (l : ℕ) (r : Bool), IsEmbedding H ∧
      range H = block (D.cellFaces w.2 V) ∧
      (∀ z, H (z, 0) = D.side w.1 w.2 (polygonChart V z)) ∧
      (∀ z z' : closedBall (0 : ℂ) 1,
        (z' : ℂ) = Complex.exp (2 * Real.pi * l / V.ncard * Complex.I) *
          (bif r then conj (z : ℂ) else z) →
        H (z, 1) = D.side w'.1 w'.2 (polygonChart V' z')) ∧
      ∀ z u, (H (z, u) ∈ P ↔ H (z, 0) ∈ P) ∧
        (H (z, u) ∈ TopManifold.boundary 3 X ↔ H (z, 0) ∈ TopManifold.boundary 3 X) ∧
        ((∃ q a, H (z, u) = W.wall q (a, 0)) ↔ ∃ q a, H (z, 0) = W.wall q (a, 0))

/-- The regions are finitely many. -/
theorem finite_regions : D.regions.Finite := by
  refine (finite_range fun p : (Fin m × Bool) × Set (Σ i, Fin (D.sides i)) =>
    D.cellFaces p.1.2 p.2).subset ?_
  rintro _ ⟨w, V, -, rfl⟩
  exact ⟨(w, V), rfl⟩

end SkeinStructure.Guts.DiscSystem

end
