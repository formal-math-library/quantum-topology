/-
The longitude of a rim on the boundary of the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Join

/-!
# The standard rim on the exterior of a grid diagram

The longitude of a rim runs on the boundary of the exterior: up or down the meridian circles of the
columns through the levels between start and stop, and round each arc through the slab next to it.
It is pushed to the right of the vertices that it runs through, seen going up at the columns that
start at their `X`.  So the standard rim crosses exactly the boundary edges from these vertices to
the neighbours on their right, the gaps on the right of an arc being those from the one end up to
the other.  On the level `l` strictly between start and stop of the column `s` it crosses the edge
from `({s}, {s, l})` to `({s}, g ∪ {l})`, where `g` is the gap on the right of `s`.

## Main definitions

* `LowDimensionalTopology.GridJoin.sideGap`, `arcGaps`: the gaps on the right.
* `LowDimensionalTopology.GridJoin.IsSpine`: the vertices of the longitude.
* `LowDimensionalTopology.GridJoin.rimEdges`, `rimLeft`: the edges crossed by the rim, with their left ends.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n]

/-- The row after that of a level is that of the next level. -/
theorem rowOfLevel_add_one (l : ℤ) : (rowOfLevel (l + 1) : Fin n) = rowOfLevel l + 1 := by
  refine Fin.ext ?_
  have h₀ : (0 : ℤ) < n := Int.natCast_pos.2 (Nat.pos_of_neZero n)
  have h₁ := Int.emod_nonneg l h₀.ne'
  have key : (l + 1) % n = ((l % n).toNat + 1) % n := by
    rw [Int.toNat_of_nonneg h₁, Int.emod_add_emod]
  simp only [rowOfLevel, Fin.val_add, Fin.val_one', Nat.add_mod_mod, key]
  norm_cast

/-- The gap on the right of a column: going up from an `X` it is the gap after it, going down from
an `O` the one before. -/
def sideGap (G : Grid.Diagram n) (R : Matching.Rim n) (s : Fin n) : Fin n :=
  if rowOfLevel (R.lo s) = G.X s then s else s - 1

/-- The gaps met going from one column up to another. -/
def arcGaps (a b : Fin n) : Finset (Fin n) :=
  {h | (h - a).val < (b - a).val}

/-- A face has, as columns, a gap of the given ones or a column inside them. -/
def IsInGaps (C : Finset (Fin n)) (σ : Finset (Vertex n)) : Prop :=
  (∃ h ∈ C, σ.toLeft = {h, h + 1}) ∨ ∃ c ∈ C, c - 1 ∈ C ∧ σ.toLeft = {c}

/-- The pairs of the longitude of a rim, each with the gaps on its right: the levels and slabs of
each column, and at both ends the two pairs of the slab next to the arc at the column and, at the
columns going up from an `X`, the middle of the arc. -/
inductive IsSpine (G : Grid.Diagram n) (R : Matching.Rim n) :
    Finset (Vertex n) × Finset (Vertex n) → Finset (Fin n) → Prop
  | page (s : Fin n) (l : ℤ) (h₁ : R.lo s < l) (h₂ : l < R.hi s) :
      IsSpine G R ({.inl s}, {.inl s, .inr (rowOfLevel l)}) {sideGap G R s}
  | slab (s : Fin n) (l : ℤ) (h₁ : R.lo s ≤ l) (h₂ : l < R.hi s) :
      IsSpine G R ({.inl s}, insert (.inl s) (slabFace (rowOfLevel l))) {sideGap G R s}
  | startArc (s : Fin n) :
      IsSpine G R ({.inl s, .inr (rowOfLevel (R.lo s))},
        insert (.inl s) (slabFace (rowOfLevel (R.lo s)))) {sideGap G R s}
  | startRow (s : Fin n) :
      IsSpine G R ({.inr (rowOfLevel (R.lo s))},
        insert (.inl s) (slabFace (rowOfLevel (R.lo s)))) {sideGap G R s}
  | stopArc (s : Fin n) :
      IsSpine G R ({.inl s, .inr (rowOfLevel (R.hi s))},
        insert (.inl s) (slabFace (rowOfLevel (R.hi s - 1)))) {sideGap G R s}
  | stopRow (s : Fin n) :
      IsSpine G R ({.inr (rowOfLevel (R.hi s))},
        insert (.inl s) (slabFace (rowOfLevel (R.hi s - 1)))) {sideGap G R s}
  | startMiddle (s : Fin n) (hs : rowOfLevel (R.lo s) = G.X s) :
      IsSpine G R ({.inr (rowOfLevel (R.lo s))}, slabFace (rowOfLevel (R.lo s)))
        (arcGaps s (R.loMate s))
  | stopMiddle (s : Fin n) (hs : rowOfLevel (R.lo s) = G.X s) :
      IsSpine G R ({.inr (rowOfLevel (R.hi s))}, slabFace (rowOfLevel (R.hi s - 1)))
        (arcGaps s (R.hiMate s))

/-- The second vertex is a neighbour on the boundary on the right of the first one, which is on
the longitude. -/
def IsRightOf (G : Grid.Diagram n) (R : Matching.Rim n) (v w : Fin (exterior G).numVertices) :
    Prop :=
  ({v, w} : Finset _) ∈ (exterior G).complex.faces ∧ (vertexPair G w).1.Nonempty ∧
    ∃ C, IsSpine G R (vertexPair G v) C ∧ IsInGaps C (vertexPair G w).2

open Classical in
/-- The edges crossed by the standard rim. -/
noncomputable def rimEdges (G : Grid.Diagram n) (R : Matching.Rim n) :
    Finset (Finset (Fin (exterior G).numVertices)) :=
  {e ∈ univ.powersetCard 2 | ∃ v w, e = {v, w} ∧ IsRightOf G R v w}

open Classical in
/-- The left end of an edge crossed by the rim: the one on the longitude. -/
noncomputable def rimLeft (G : Grid.Diagram n) [Nonempty (Fin (exterior G).numVertices)]
    (R : Matching.Rim n)
    (e : Finset (Fin (exterior G).numVertices)) : Fin (exterior G).numVertices :=
  Classical.epsilon fun v => ∃ w, e = {v, w} ∧ IsRightOf G R v w

/-- Membership of the edges crossed by the rim. -/
theorem mem_rimEdges {G : Grid.Diagram n} {R : Matching.Rim n}
    {e : Finset (Fin (exterior G).numVertices)} :
    e ∈ rimEdges G R ↔ ∃ v w, e = {v, w} ∧ v ≠ w ∧ IsRightOf G R v w := by
  simp only [rimEdges, mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨hc, v, w, rfl, h⟩
    exact ⟨v, w, rfl, fun e => by simp [e] at hc, h⟩
  · rintro ⟨v, w, rfl, hne, h⟩
    exact ⟨card_pair hne, v, w, rfl, h⟩

end LowDimensionalTopology.GridJoin
