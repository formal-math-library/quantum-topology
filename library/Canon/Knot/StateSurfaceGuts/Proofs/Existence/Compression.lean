/-
Compression of a disc system along a bigon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Chords
import Canon.Knot.StateSurfaceGuts.Proofs.Interface

/-!
# Compression along a bigon

When a face meets the side `b` of the disc `i` in the edges `j` and `j'`, an arc of the face and
a chord of the side bound a bigon in the ball.  The disc is replaced by the two halves that the
chord leaves, each completed by a copy of the bigon and pushed into the ball.  The ball falls
into a middle part beside the old disc, which joins the ball on the other side, and two parts
beyond the new discs.

A system has no monogon when each disc has at least two edges and no gap between neighbouring
edges is homotopic, keeping its ends, to a path in `P`.  This file gives the definitions only.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.gapArc`, `SkeinStructure.Guts.DiscSystem.HasNoMonogon`.
* `SkeinStructure.Guts.DiscSystem.IsCompression`: the result of one compression.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The gap after the edge `j` of the disc `i`, run anticlockwise. -/
def gapArc (D : DiscSystem P m) (i : Fin m) (j : Fin (D.sides i)) : I → closedBall (0 : ℂ) 1 :=
  fun t => ⟨Circle.exp (Real.pi * (2 * (j : ℕ) + 1 + (t : ℝ)) / D.sides i),
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- Every disc has two edges at least, and no gap beside a disc is homotopic, keeping its ends,
to a path in `P`. -/
structure HasNoMonogon (D : DiscSystem P m) : Prop where
  two_le_sides : ∀ i, 2 ≤ D.sides i
  not_homotopic : ∀ (i : Fin m) (b : Bool) (j : Fin (D.sides i)) {x y : X} (γ δ : Path x y),
    (∀ t, γ t = D.side i b (D.gapArc i j t)) → (∀ t, δ t ∈ P) → ¬ γ.Homotopic δ

/-- The number of edges passed from `j` to `j'`, anticlockwise. -/
def edgeSteps {k : ℕ} (j j' : Fin k) : ℕ :=
  (k + (j' : ℕ) - (j : ℕ)) % k

/-- The two discs that replace the disc `i`. -/
def newDiscs (i : Fin m) : Set (Fin (m + 1)) :=
  {i.castSucc, Fin.last m}

/-- The open slabs of the two discs that replace the disc `i`. -/
def newBands (D' : DiscSystem P (m + 1)) (i : Fin m) : Set X :=
  ⋃ a ∈ newDiscs i, D'.slab a '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}

/-- The system `D'` is the compression of `D` along a bigon at the side `b` of the disc `i`
between the edges `j` and `j'`, with the part `M` of the ball beside the old disc: the new discs
`i` and the last one lie parallel to the two halves, their first edge being the one through the
bigon and the others following in order. -/
structure IsCompression (D : DiscSystem P m) (D' : DiscSystem P (m + 1)) (i : Fin m) (b : Bool)
    (j j' : Fin (D.sides i)) (M : Set X) : Prop where
  slab_eq : ∀ l, l ≠ i → ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, D'.slab l.castSucc (z, t) = D.slab l (z, t)
  sides_eq : ∀ l, l ≠ i → D'.sides l.castSucc = D.sides l
  sides_fst : D'.sides i.castSucc = edgeSteps j j'
  sides_snd : D'.sides (Fin.last m) = edgeSteps j' j
  range_subset : ∀ a ∈ newDiscs i, range (D'.slab a) ⊆
    connectedComponentIn D.cut (D.side i b 0) \ ⋃ l, ⋃ c, range (D.side l c)
  range_inter_boundary : ∀ a ∈ newDiscs i,
    range (D'.slab a) ∩ TopManifold.boundary 3 X ⊆ range (D.slab i) ∪ D.edgeFace i b j
  middle_eq : M = connectedComponentIn
    (connectedComponentIn D.cut (D.side i b 0) \ newBands D' i) (D.side i b 0)
  middle_inter_boundary : M ∩ TopManifold.boundary 3 X ⊆ range (D.slab i) ∪ D.edgeFace i b j
  disjoint_middle : ∀ l c, (l, c) ≠ (i, b) → Disjoint (range (D.side l c)) M
  side_not_mem : ∀ a ∈ newDiscs i, range (D'.side a (!b)) ⊆ M ∧ D'.side a b 0 ∉ M
  outer_ne : connectedComponentIn D'.cut (D'.side i.castSucc b 0) ≠
    connectedComponentIn D'.cut (D'.side (Fin.last m) b 0)
  cases_ball : ∀ x ∈ connectedComponentIn D.cut (D.side i b 0) \ newBands D' i,
    x ∈ M ∨ ∃ a ∈ newDiscs i, x ∈ connectedComponentIn
      (connectedComponentIn D.cut (D.side i b 0) \ newBands D' i) (D'.side a b 0)
  exists_edge : ∀ x ∈ P ∩ M, ∃ l : Fin (D.sides i),
    x ∈ connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l))
  edge_eq_iff : ∀ l l' : Fin (D.sides i),
    connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l)) =
        connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l')) ↔
      l = l' ∨ (l = j ∧ l' = j') ∨ (l = j' ∧ l' = j)
  edge_fst : ∀ (l : Fin (D'.sides i.castSucc)) (l' : Fin (D.sides i)),
    (l' : ℕ) = ((j : ℕ) + l) % D.sides i → D'.side i.castSucc (!b) (D'.edgePoint i.castSucc l) ∈
      connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l'))
  edge_snd : ∀ (l : Fin (D'.sides (Fin.last m))) (l' : Fin (D.sides i)),
    (l' : ℕ) = ((j' : ℕ) + l) % D.sides i →
      D'.side (Fin.last m) (!b) (D'.edgePoint (Fin.last m) l) ∈
        connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l'))

end SkeinStructure.Guts.DiscSystem

end
