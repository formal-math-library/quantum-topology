import Canon.Lemmas.Cluster.MutationFinite.Basic
import Canon.RingTheory.ClusterAlgebra.BlockDecomposable

/-!
# Block decompositions of integer matrices

A matrix is decomposable when it is a sum of the six blocks of Fomin, Shapiro and Thurston, each
index being used by the blocks at most twice as an outlet or once as a dead end.
-/

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

/-- A block placed on indices from `V`: its kind and its vertices, listed in the order of the
labels of the kind (the outlets first). -/
structure Block (V : Type*) where
  /-- The kind of the block. -/
  kind : BlockType
  /-- The vertices, in the order of the labels of the kind. -/
  vert : List V
  deriving DecidableEq

namespace Block

variable {V W : Type*}

/-- The vertices are distinct and as many as the kind has labels. -/
def Valid (b : Block V) : Prop := b.vert.length = b.kind.card ∧ b.vert.Nodup

/-- Only arrows and oriented triangles. -/
def IsSimple (b : Block V) : Prop := b.kind = .one ∨ b.kind = .two

variable [DecidableEq V]

instance (b : Block V) : Decidable b.Valid := inferInstanceAs (Decidable (_ ∧ _))

instance (b : Block V) : Decidable b.IsSimple := inferInstanceAs (Decidable (_ ∨ _))

/-- The number of arrows of the block from `i` to `j`. -/
def arrows (b : Block V) (i j : V) : ℕ :=
  b.kind.edges.countP fun e => b.vert[e.1]? = some i ∧ b.vert[e.2]? = some j

/-- The contribution of the block to the entry at `(i, j)`. -/
def entry (b : Block V) (i j : V) : ℤ := (b.arrows i j : ℤ) - b.arrows j i

/-- The use that the block makes of a vertex: `1` for an outlet, `2` for a dead end. -/
def slots (b : Block V) (v : V) : ℕ :=
  if v ∈ b.vert.take b.kind.numOutlets then 1 else if v ∈ b.vert then 2 else 0

/-- The block carried along a map of the indices. -/
def map (f : V → W) (b : Block V) : Block W := ⟨b.kind, b.vert.map f⟩

/-- The contribution of a block is skew-symmetric. -/
theorem entry_swap (b : Block V) (i j : V) : b.entry j i = -b.entry i j := by
  simp [entry]

end Block

variable {V : Type*} [DecidableEq V]

/-- The sum of the contributions of the blocks at `(i, j)`. -/
def blockSum (L : List (Block V)) (i j : V) : ℤ := (L.map fun b => b.entry i j).sum

/-- The total use of a vertex by the blocks. -/
def slotSum (L : List (Block V)) (v : V) : ℕ := (L.map fun b => b.slots v).sum

/-- The blocks are valid, use every vertex at most twice and add up to the matrix. -/
structure IsDecomposition (L : List (Block V)) (A : Matrix V V ℤ) : Prop where
  valid : ∀ b ∈ L, b.Valid
  slots_le : ∀ v, slotSum L v ≤ 2
  sum_eq : ∀ i j, A i j = blockSum L i j

/-- The matrix has a block decomposition. -/
def Decomposable (A : Matrix V V ℤ) : Prop := ∃ L, IsDecomposition L A

/-- The matrix has a block decomposition into arrows and oriented triangles. -/
def SimplyDecomposable (A : Matrix V V ℤ) : Prop :=
  ∃ L : List (Block V), IsDecomposition L A ∧ ∀ b ∈ L, b.IsSimple

/-- The sum of the contributions of blocks is skew-symmetric. -/
theorem blockSum_swap (L : List (Block V)) (i j : V) : blockSum L j i = -blockSum L i j := by
  induction L with
  | nil => simp [blockSum]
  | cons b L ih =>
    simp only [blockSum, List.map_cons, List.sum_cons, b.entry_swap i j, neg_add] at ih ⊢
    rw [ih]

/-- A decomposable matrix is skew-symmetric. -/
theorem Decomposable.skew {A : Matrix V V ℤ} (h : Decomposable A) : Skew A := by
  obtain ⟨L, hL⟩ := h
  intro i j
  rw [hL.sum_eq, hL.sum_eq, blockSum_swap]

end Cluster.Quiv
