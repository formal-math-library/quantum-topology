import Canon.Lemmas.Cluster.MutationFinite.BlockMutation
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency

/-!
# The signed adjacency matrix of an ideal triangulation is decomposable

A face that is not self-folded, together with the self-folded faces inside its sides, gives blocks
on the arcs whose enclosing edges are its sides; the blocks of all such faces decompose the signed
adjacency matrix.
-/

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

/-- The blocks of a face, by the numbers of arcs standing at its three sides. -/
def faceTable : ℕ → ℕ → ℕ → List (BlockType × List ℕ)
  | 0, 1, 1 => [(.one, [1, 0])]
  | 0, 1, 2 => [(.threeB, [0, 1, 2])]
  | 0, 2, 1 => [(.threeA, [2, 0, 1])]
  | 0, 2, 2 => [(.one, [2, 0]), (.one, [2, 1]), (.one, [3, 0]), (.one, [3, 1])]
  | 1, 0, 1 => [(.one, [0, 1])]
  | 1, 0, 2 => [(.threeA, [0, 1, 2])]
  | 1, 1, 0 => [(.one, [1, 0])]
  | 1, 1, 1 => [(.two, [0, 2, 1])]
  | 1, 1, 2 => [(.four, [1, 0, 2, 3])]
  | 1, 2, 0 => [(.threeB, [0, 1, 2])]
  | 1, 2, 1 => [(.four, [0, 3, 1, 2])]
  | 1, 2, 2 => [(.five, [0, 3, 4, 1, 2])]
  | 2, 0, 1 => [(.threeB, [2, 0, 1])]
  | 2, 0, 2 => [(.one, [0, 2]), (.one, [0, 3]), (.one, [1, 2]), (.one, [1, 3])]
  | 2, 1, 0 => [(.threeA, [2, 0, 1])]
  | 2, 1, 1 => [(.four, [3, 2, 0, 1])]
  | 2, 1, 2 => [(.five, [2, 0, 1, 3, 4])]
  | 2, 2, 0 => [(.one, [2, 0]), (.one, [2, 1]), (.one, [3, 0]), (.one, [3, 1])]
  | 2, 2, 1 => [(.five, [4, 2, 3, 0, 1])]
  | 2, 2, 2 => [(.two, [0, 4, 2]), (.two, [0, 5, 3]), (.two, [1, 4, 3]), (.two, [1, 5, 2])]
  | _, _, _ => []

/-- The side at which the arc with the given label stands, the arcs being listed side by side. -/
def facePart (s₀ s₁ i : ℕ) : Fin 3 := if i < s₀ then 0 else if i < s₀ + s₁ then 1 else 2

/-- The arrows of a face between two of its sides: `1` when going clockwise the second follows
the first, `-1` in the opposite case. -/
def faceArrow (k l : Fin 3) : ℤ :=
  (if k = l + 1 then 1 else 0) - (if l = k + 1 then 1 else 0)

/-- The condition on a row of the table of faces. -/
def FaceOK (s₀ s₁ s₂ : ℕ) : Prop :=
  (∀ b ∈ labelBlocks (faceTable s₀ s₁ s₂), b.Valid ∧ ∀ x ∈ b.vert, x < s₀ + s₁ + s₂) ∧
    (∀ i < s₀ + s₁ + s₂, slotSum (labelBlocks (faceTable s₀ s₁ s₂)) i ≤
      if ![s₀, s₁, s₂] (facePart s₀ s₁ i) = 2 then 2 else 1) ∧
    ∀ i < s₀ + s₁ + s₂, ∀ j < s₀ + s₁ + s₂, blockSum (labelBlocks (faceTable s₀ s₁ s₂)) i j =
      faceArrow (facePart s₀ s₁ i) (facePart s₀ s₁ j)

instance (s₀ s₁ s₂ : ℕ) : Decidable (FaceOK s₀ s₁ s₂) := by
  unfold FaceOK; infer_instance

/-- Every row of the table of faces is correct. -/
theorem faceOK : ∀ s₀ < 3, ∀ s₁ < 3, ∀ s₂ < 3, FaceOK s₀ s₁ s₂ := by decide +kernel

end Cluster.Quiv
