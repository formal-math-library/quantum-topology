/-
The halved complex of an arc presentation in the join of two cycles.
-/
import Canon.Grid.Diagram
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Basic
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Twist
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

/-!
# The exterior of a grid diagram as a halved complex

A grid diagram of size `n` is an arc presentation in the join of two cycles with `n` vertices: the
columns on the binding, the rows on the axis, and an arc from a column to the rows of its two
decorations.  Its exterior is the barycentric subdivision of the join, halved at the arcs.  A face
of the join lies in the page of a row `k` when `k` is its only row, and in the slab from `k` when
its rows are among `k` and `k + 1`; this sorts the vertices `(a, u)` of the exterior by `u`.

The arcs of the rows are cones from the axis over pairs of columns.  The algebraic number of times
that a row passes over a gap gives, added up from row `0`, an integer on each square of the grid,
whose differences along the edges count linking with the diagram.

## Main definitions

* `LowDimensionalTopology.GridJoin.joinFaces`, `arcFaces`, `exterior`.
* `LowDimensionalTopology.GridJoin.squareWinding`, `crossings`: the linking cochain.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n]

/-- The vertices of the join: columns and rows. -/
abbrev Vertex (n : ℕ) : Type := Fin n ⊕ Fin n

/-- The edge of the binding from a column to the next one. -/
def gapFace (s : Fin n) : Finset (Vertex n) :=
  ({s, s + 1} : Finset (Fin n)).image Sum.inl

/-- The edge of the axis from a row to the next one. -/
def slabFace (k : Fin n) : Finset (Vertex n) :=
  ({k, k + 1} : Finset (Fin n)).image Sum.inr

/-- The faces of the join of the two cycles. -/
def joinFaces (n : ℕ) [NeZero n] : Finset (Finset (Vertex n)) :=
  ((univ : Finset (Fin n × Fin n)).biUnion fun p => (gapFace p.1 ∪ slabFace p.2).powerset).erase ∅

/-- The faces of the arcs of a grid diagram. -/
def arcFaces (G : Grid.Diagram n) : Finset (Finset (Vertex n)) :=
  ((univ : Finset (Fin n)).biUnion fun s =>
    ({.inl s, .inr (G.O s)} : Finset (Vertex n)).powerset ∪
      ({.inl s, .inr (G.X s)} : Finset (Vertex n)).powerset).erase ∅

/-- Membership in the join. -/
theorem mem_joinFaces {σ : Finset (Vertex n)} :
    σ ∈ joinFaces n ↔ σ.Nonempty ∧ ∃ s k, σ ⊆ gapFace s ∪ slabFace k := by
  simp [joinFaces, nonempty_iff_ne_empty]

omit [NeZero n] in
/-- Membership in the arcs. -/
theorem mem_arcFaces {G : Grid.Diagram n} {σ : Finset (Vertex n)} :
    σ ∈ arcFaces G ↔ σ.Nonempty ∧ ∃ s r, (r = G.O s ∨ r = G.X s) ∧
      σ ⊆ {.inl s, .inr r} := by
  simp [arcFaces, nonempty_iff_ne_empty, or_and_right, exists_or]

/-- The arcs lie in the join. -/
theorem arcFaces_subset (G : Grid.Diagram n) : arcFaces G ⊆ joinFaces n := fun σ hσ => by
  obtain ⟨hne, s, r, -, hσ'⟩ := mem_arcFaces.1 hσ
  exact mem_joinFaces.2 ⟨hne, s, r, hσ'.trans (by simp [insert_subset_iff, gapFace, slabFace])⟩

/-- The arcs are closed under faces. -/
theorem arcFaces_down {G : Grid.Diagram n} {σ τ : Finset (Vertex n)} (hσ : σ ∈ arcFaces G)
    (hτ : τ ∈ joinFaces n) (hτσ : τ ⊆ σ) : τ ∈ arcFaces G := by
  obtain ⟨-, s, r, hr, hσ'⟩ := mem_arcFaces.1 hσ
  exact mem_arcFaces.2 ⟨(mem_joinFaces.1 hτ).1, s, r, hr, hτσ.trans hσ'⟩

omit [NeZero n] in
/-- Single columns and rows are arc faces. -/
theorem singleton_mem_arcFaces (G : Grid.Diagram n) (v : Vertex n) : {v} ∈ arcFaces G :=
  match v with
  | .inl s => mem_arcFaces.2 ⟨singleton_nonempty _, s, G.O s, .inl rfl, by simp⟩
  | .inr r => mem_arcFaces.2 ⟨singleton_nonempty _, G.O.symm r, r, .inl (by simp), by simp⟩

/-- The triangulated exterior of a grid diagram. -/
noncomputable def exterior (G : Grid.Diagram n) :
    Canon.Triangulation (Canon.geometricRealization (halvedComplex (joinFaces n) (arcFaces G))) :=
  halvedTriangulation (joinFaces n) (arcFaces G)

/-- The pair of a vertex of the exterior. -/
noncomputable def vertexPair (G : Grid.Diagram n) (v : Fin (exterior G).numVertices) :
    Finset (Vertex n) × Finset (Vertex n) :=
  halvedPair (joinFaces n) (arcFaces G) v

/-- The winding number of a square: the crossings added up from row `0`. -/
def squareWinding (G : Grid.Diagram n) (g k : Fin n) : ℤ :=
  ∑ i ∈ Iic k, rowCross G g i

/-- Going up one row adds its crossings, also past the last one. -/
theorem squareWinding_succ (G : Grid.Diagram n) (g k : Fin n) :
    squareWinding G g (k + 1) = squareWinding G g k + rowCross G g (k + 1) := by
  simp only [squareWinding]
  rcases Nat.lt_or_ge (k.val + 1) n with h | h
  · have hv : (k + 1 : Fin n).val = k.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt h]
    have he : Iic (k + 1) = insert (k + 1) (Iic k) := by
      ext i
      simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, hv]
      omega
    rw [he, sum_insert (by simp [Fin.le_def, hv]), add_comm]
  · have hv : (k + 1 : Fin n) = 0 := Fin.ext (by
      simp [Fin.val_add, show k.val + 1 = n by omega])
    have h₀ : Iic (0 : Fin n) = {0} := by ext i; simp
    have hu : Iic k = univ := eq_univ_of_forall fun i => mem_Iic.2 <| by
      rw [Fin.le_def]
      omega
    rw [hv, h₀, hu, sum_rowCross, sum_singleton, zero_add]

/-- The gap at the right of a face: its first column, or the only one. -/
noncomputable def faceGap (σ : Finset (Vertex n)) : Fin n :=
  if h : ∃ s, σ.toLeft = {s, s + 1} then h.choose
  else if h : σ.toLeft.Nonempty then h.choose else 0

/-- The slab of a face: its first row, or the only one. -/
noncomputable def faceSlab (σ : Finset (Vertex n)) : Fin n :=
  if h : ∃ k, σ.toRight = {k, k + 1} then h.choose
  else if h : σ.toRight.Nonempty then h.choose else 0

/-- The linking cochain between a face off the arcs and one around it. -/
noncomputable def crossings (G : Grid.Diagram n) (σ τ : Finset (Vertex n)) : ℤ :=
  squareWinding G (faceGap τ) (faceSlab τ) - squareWinding G (faceGap τ) (faceSlab σ)

variable {G : Grid.Diagram n}

/-- Membership in the faces of the exterior. -/
theorem mem_faces_exterior {s : Finset (Fin (exterior G).numVertices)} :
    s ∈ (exterior G).complex.faces ↔ s.Nonempty ∧ IsChain (· ≤ ·) (vertexPair G '' s) ∧
      ∀ v ∈ s, ∀ w ∈ s, (vertexPair G v).1 ⊆ (vertexPair G w).2 :=
  Iff.rfl

/-- Vertices are faces of pairs linearly ordered. -/
theorem mem_faces_of_le {a b c : Fin (exterior G).numVertices}
    (hab : vertexPair G a ≤ vertexPair G b) (hbc : vertexPair G b ≤ vertexPair G c)
    (hca : (vertexPair G c).1 ⊆ (vertexPair G a).2) :
    ({a, b, c} : Finset _) ∈ (exterior G).complex.faces := by
  refine mem_faces_exterior.2 ⟨insert_nonempty _ _, ?_, fun v hv w hw => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ -
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      simp [hab, hbc, hab.trans hbc]
  · have h₁ : (vertexPair G v).1 ⊆ (vertexPair G c).1 := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      exacts [(hab.trans hbc).1, hbc.1, subset_rfl]
    have h₂ : (vertexPair G a).2 ⊆ (vertexPair G w).2 := by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [subset_rfl, hab.2, (hab.trans hbc).2]
    exact (h₁.trans hca).trans h₂

end LowDimensionalTopology.GridJoin
