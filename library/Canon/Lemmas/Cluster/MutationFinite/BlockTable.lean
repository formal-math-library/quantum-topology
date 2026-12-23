import Canon.Lemmas.Cluster.MutationFinite.BlockMap

/-!
# The table of block replacements under a mutation

A mutation at an index changes only the blocks at that index.  For a lone block and for every way
in which two blocks can meet at an outlet, the tables below give blocks with the mutated sum that
use the other indices no more than before; the kernel checks every row.
-/

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

/-- All kinds of blocks. -/
def allKinds : List BlockType := [.one, .two, .threeA, .threeB, .four, .five]

/-- Every kind occurs in the list of all kinds. -/
theorem mem_allKinds (t : BlockType) : t ∈ allKinds := by cases t <;> simp [allKinds]

/-- The weight of a kind: how far it is from arrows and oriented triangles. -/
def kindWeight : BlockType → ℕ
  | .one => 0 | .two => 0 | .threeA => 1 | .threeB => 1 | .four => 1 | .five => 2

/-- Blocks on labels from their kinds and lists of labels. -/
def labelBlocks (L : List (BlockType × List ℕ)) : List (Block ℕ) := L.map fun p => ⟨p.1, p.2⟩

/-- The replacement of a lone block after a mutation at one of its labels. -/
def singleTable : BlockType → List (ℕ × List (BlockType × List ℕ))
  | .one => [
    (0, [(.one, [1, 0])]),
    (1, [(.one, [1, 0])])]
  | .two => [
    (0, [(.one, [0, 2]), (.one, [1, 0])]),
    (1, [(.one, [1, 0]), (.one, [2, 1])]),
    (2, [(.one, [0, 2]), (.one, [2, 1])])]
  | .threeA => [
    (0, [(.one, [1, 0]), (.one, [2, 0])]),
    (1, [(.two, [0, 2, 1]), (.one, [1, 2])]),
    (2, [(.two, [0, 1, 2]), (.one, [2, 1])])]
  | .threeB => [
    (0, [(.one, [0, 1]), (.one, [0, 2])]),
    (1, [(.two, [0, 1, 2]), (.one, [2, 1])]),
    (2, [(.two, [0, 2, 1]), (.one, [1, 2])])]
  | .four => [
    (0, [(.one, [1, 0]), (.threeA, [0, 2, 3])]),
    (1, [(.one, [1, 0]), (.threeB, [1, 2, 3])]),
    (2, [(.two, [0, 2, 3]), (.two, [1, 3, 2])]),
    (3, [(.two, [0, 3, 2]), (.two, [1, 2, 3])])]
  | .five => [
    (0, [(.two, [0, 3, 1]), (.one, [1, 3]), (.two, [0, 4, 2]), (.one, [2, 4])]),
    (1, [(.two, [0, 2, 1]), (.four, [1, 2, 3, 4])]),
    (2, [(.two, [0, 1, 2]), (.four, [2, 1, 3, 4])]),
    (3, [(.two, [0, 3, 4]), (.four, [4, 3, 1, 2])]),
    (4, [(.two, [0, 4, 3]), (.four, [3, 4, 1, 2])])]

/-- The replacement of two blocks after a mutation at a common outlet, by the kind of the first
block, the label of the outlet, the kind of the second block and the labels of its vertices. -/
def pairTable : BlockType → List ((ℕ × BlockType × List ℕ) × List (BlockType × List ℕ))
  | .one => [
    ((0, .one, [0, 1]), [(.one, [1, 0]), (.one, [1, 0])]),
    ((0, .one, [0, 2]), [(.one, [1, 0]), (.one, [2, 0])]),
    ((0, .one, [1, 0]), []),
    ((0, .one, [2, 0]), [(.two, [0, 2, 1])]),
    ((0, .two, [0, 1, 2]), [(.two, [0, 2, 1]), (.one, [1, 0])]),
    ((0, .two, [0, 2, 1]), [(.threeA, [2, 0, 1])]),
    ((0, .two, [0, 2, 3]), [(.two, [0, 3, 1]), (.one, [2, 0])]),
    ((0, .two, [1, 0, 2]), [(.threeA, [2, 0, 1])]),
    ((0, .two, [2, 0, 1]), [(.two, [0, 2, 1]), (.one, [1, 0])]),
    ((0, .two, [2, 0, 3]), [(.two, [0, 2, 1]), (.one, [3, 0])]),
    ((0, .two, [1, 2, 0]), [(.two, [0, 2, 1]), (.one, [1, 0])]),
    ((0, .two, [2, 1, 0]), [(.threeA, [2, 0, 1])]),
    ((0, .two, [2, 3, 0]), [(.two, [0, 3, 1]), (.one, [2, 0])]),
    ((0, .threeA, [0, 2, 3]), [(.one, [1, 0]), (.threeB, [0, 2, 3])]),
    ((0, .threeB, [0, 2, 3]), [(.four, [1, 0, 2, 3])]),
    ((0, .four, [0, 1, 2, 3]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((0, .four, [0, 2, 3, 4]), [(.four, [1, 0, 3, 4]), (.one, [2, 0])]),
    ((0, .four, [1, 0, 2, 3]), [(.one, [2, 0]), (.one, [2, 1]), (.one, [3, 0]), (.one, [3, 1])]),
    ((0, .four, [2, 0, 3, 4]), [(.two, [0, 2, 1]), (.threeB, [0, 3, 4])]),
    ((0, .five, [0, 2, 3, 4, 5]), [(.four, [1, 0, 4, 5]), (.threeB, [0, 2, 3])]),
    ((1, .one, [1, 0]), []),
    ((1, .one, [1, 2]), [(.two, [0, 2, 1])]),
    ((1, .one, [0, 1]), [(.one, [1, 0]), (.one, [1, 0])]),
    ((1, .one, [2, 1]), [(.one, [1, 0]), (.one, [1, 2])]),
    ((1, .two, [1, 0, 2]), [(.threeB, [2, 0, 1])]),
    ((1, .two, [1, 2, 0]), [(.two, [0, 2, 1]), (.one, [1, 0])]),
    ((1, .two, [1, 2, 3]), [(.two, [0, 2, 1]), (.one, [1, 3])]),
    ((1, .two, [0, 1, 2]), [(.two, [0, 2, 1]), (.one, [1, 0])]),
    ((1, .two, [2, 1, 0]), [(.threeB, [2, 0, 1])]),
    ((1, .two, [2, 1, 3]), [(.two, [0, 3, 1]), (.one, [1, 2])]),
    ((1, .two, [0, 2, 1]), [(.threeB, [2, 0, 1])]),
    ((1, .two, [2, 0, 1]), [(.two, [0, 2, 1]), (.one, [1, 0])]),
    ((1, .two, [2, 3, 1]), [(.two, [0, 2, 1]), (.one, [1, 3])]),
    ((1, .threeA, [1, 2, 3]), [(.four, [1, 0, 2, 3])]),
    ((1, .threeB, [1, 2, 3]), [(.one, [1, 0]), (.threeA, [1, 2, 3])]),
    ((1, .four, [1, 0, 2, 3]), [(.one, [0, 2]), (.one, [0, 3]), (.one, [1, 2]), (.one, [1, 3])]),
    ((1, .four, [1, 2, 3, 4]), [(.two, [0, 2, 1]), (.threeA, [1, 3, 4])]),
    ((1, .four, [0, 1, 2, 3]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((1, .four, [2, 1, 3, 4]), [(.four, [1, 0, 3, 4]), (.one, [1, 2])]),
    ((1, .five, [1, 2, 3, 4, 5]), [(.four, [1, 0, 2, 3]), (.threeA, [1, 4, 5])])]
  | .two => [
    ((0, .one, [0, 1]), [(.two, [0, 2, 1]), (.one, [1, 0])]),
    ((0, .one, [0, 2]), [(.threeA, [1, 0, 2])]),
    ((0, .one, [0, 3]), [(.two, [0, 2, 3]), (.one, [1, 0])]),
    ((0, .one, [1, 0]), [(.threeB, [2, 0, 1])]),
    ((0, .one, [2, 0]), [(.two, [0, 2, 1]), (.one, [0, 2])]),
    ((0, .one, [3, 0]), [(.two, [0, 3, 1]), (.one, [0, 2])]),
    ((0, .two, [0, 1, 2]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((0, .two, [0, 1, 3]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((0, .two, [0, 2, 1]), []),
    ((0, .two, [0, 2, 3]), [(.four, [3, 1, 0, 2])]),
    ((0, .two, [0, 3, 1]), [(.four, [2, 3, 0, 1])]),
    ((0, .two, [0, 3, 2]), [(.two, [0, 2, 1]), (.two, [0, 2, 3])]),
    ((0, .two, [0, 3, 4]), [(.two, [0, 2, 3]), (.two, [0, 4, 1])]),
    ((0, .two, [1, 0, 2]), []),
    ((0, .two, [1, 0, 3]), [(.four, [2, 3, 0, 1])]),
    ((0, .two, [2, 0, 1]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((0, .two, [2, 0, 3]), [(.two, [0, 2, 1]), (.two, [0, 2, 3])]),
    ((0, .two, [3, 0, 1]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((0, .two, [3, 0, 2]), [(.four, [3, 1, 0, 2])]),
    ((0, .two, [3, 0, 4]), [(.two, [0, 2, 4]), (.two, [0, 3, 1])]),
    ((0, .two, [1, 2, 0]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((0, .two, [1, 3, 0]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((0, .two, [2, 1, 0]), []),
    ((0, .two, [2, 3, 0]), [(.four, [3, 1, 0, 2])]),
    ((0, .two, [3, 1, 0]), [(.four, [2, 3, 0, 1])]),
    ((0, .two, [3, 2, 0]), [(.two, [0, 2, 1]), (.two, [0, 2, 3])]),
    ((0, .two, [3, 4, 0]), [(.two, [0, 2, 3]), (.two, [0, 4, 1])]),
    ((0, .threeA, [0, 3, 4]), [(.four, [0, 2, 3, 4]), (.one, [1, 0])]),
    ((0, .threeB, [0, 3, 4]), [(.one, [0, 2]), (.four, [1, 0, 3, 4])]),
    ((0, .four, [0, 1, 3, 4]), [(.two, [0, 2, 1]), (.four, [1, 0, 3, 4])]),
    ((0, .four, [0, 2, 3, 4]), [(.five, [1, 0, 2, 3, 4])]),
    ((0, .four, [0, 3, 4, 5]), [(.two, [0, 2, 3]), (.four, [1, 0, 4, 5])]),
    ((0, .four, [1, 0, 3, 4]), [(.five, [2, 3, 4, 0, 1])]),
    ((0, .four, [2, 0, 3, 4]), [(.two, [0, 2, 1]), (.four, [0, 2, 3, 4])]),
    ((0, .four, [3, 0, 4, 5]), [(.two, [0, 3, 1]), (.four, [0, 2, 4, 5])]),
    ((0, .five, [0, 3, 4, 5, 6]), [(.four, [0, 2, 3, 4]), (.four, [1, 0, 5, 6])]),
    ((1, .one, [1, 0]), [(.threeA, [2, 0, 1])]),
    ((1, .one, [1, 2]), [(.two, [0, 2, 1]), (.one, [2, 1])]),
    ((1, .one, [1, 3]), [(.two, [0, 3, 1]), (.one, [2, 1])]),
    ((1, .one, [0, 1]), [(.two, [0, 2, 1]), (.one, [1, 0])]),
    ((1, .one, [2, 1]), [(.threeB, [0, 1, 2])]),
    ((1, .one, [3, 1]), [(.two, [1, 3, 2]), (.one, [1, 0])]),
    ((1, .two, [1, 0, 2]), []),
    ((1, .two, [1, 0, 3]), [(.four, [3, 2, 0, 1])]),
    ((1, .two, [1, 2, 0]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((1, .two, [1, 2, 3]), [(.two, [0, 2, 1]), (.two, [1, 3, 2])]),
    ((1, .two, [1, 3, 0]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((1, .two, [1, 3, 2]), [(.four, [0, 3, 1, 2])]),
    ((1, .two, [1, 3, 4]), [(.two, [0, 3, 1]), (.two, [1, 4, 2])]),
    ((1, .two, [0, 1, 2]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((1, .two, [0, 1, 3]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((1, .two, [2, 1, 0]), []),
    ((1, .two, [2, 1, 3]), [(.four, [0, 3, 1, 2])]),
    ((1, .two, [3, 1, 0]), [(.four, [3, 2, 0, 1])]),
    ((1, .two, [3, 1, 2]), [(.two, [0, 2, 1]), (.two, [1, 3, 2])]),
    ((1, .two, [3, 1, 4]), [(.two, [0, 4, 1]), (.two, [1, 3, 2])]),
    ((1, .two, [0, 2, 1]), []),
    ((1, .two, [0, 3, 1]), [(.four, [3, 2, 0, 1])]),
    ((1, .two, [2, 0, 1]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((1, .two, [2, 3, 1]), [(.two, [0, 2, 1]), (.two, [1, 3, 2])]),
    ((1, .two, [3, 0, 1]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((1, .two, [3, 2, 1]), [(.four, [0, 3, 1, 2])]),
    ((1, .two, [3, 4, 1]), [(.two, [0, 3, 1]), (.two, [1, 4, 2])]),
    ((1, .threeA, [1, 3, 4]), [(.four, [1, 0, 3, 4]), (.one, [2, 1])]),
    ((1, .threeB, [1, 3, 4]), [(.one, [1, 0]), (.four, [2, 1, 3, 4])]),
    ((1, .four, [1, 0, 3, 4]), [(.five, [2, 0, 1, 3, 4])]),
    ((1, .four, [1, 2, 3, 4]), [(.two, [0, 2, 1]), (.four, [2, 1, 3, 4])]),
    ((1, .four, [1, 3, 4, 5]), [(.two, [0, 3, 1]), (.four, [2, 1, 4, 5])]),
    ((1, .four, [0, 1, 3, 4]), [(.two, [0, 2, 1]), (.four, [1, 0, 3, 4])]),
    ((1, .four, [2, 1, 3, 4]), [(.five, [0, 3, 4, 1, 2])]),
    ((1, .four, [3, 1, 4, 5]), [(.two, [1, 3, 2]), (.four, [1, 0, 4, 5])]),
    ((1, .five, [1, 3, 4, 5, 6]), [(.four, [1, 0, 3, 4]), (.four, [2, 1, 5, 6])]),
    ((2, .one, [2, 0]), [(.two, [0, 2, 1]), (.one, [0, 2])]),
    ((2, .one, [2, 1]), [(.threeA, [0, 1, 2])]),
    ((2, .one, [2, 3]), [(.two, [1, 3, 2]), (.one, [0, 2])]),
    ((2, .one, [0, 2]), [(.threeB, [1, 0, 2])]),
    ((2, .one, [1, 2]), [(.two, [0, 2, 1]), (.one, [2, 1])]),
    ((2, .one, [3, 2]), [(.two, [0, 2, 3]), (.one, [2, 1])]),
    ((2, .two, [2, 0, 1]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((2, .two, [2, 0, 3]), [(.two, [0, 2, 1]), (.two, [0, 2, 3])]),
    ((2, .two, [2, 1, 0]), []),
    ((2, .two, [2, 1, 3]), [(.four, [3, 0, 1, 2])]),
    ((2, .two, [2, 3, 0]), [(.four, [1, 3, 0, 2])]),
    ((2, .two, [2, 3, 1]), [(.two, [0, 2, 1]), (.two, [1, 3, 2])]),
    ((2, .two, [2, 3, 4]), [(.two, [1, 3, 2]), (.two, [0, 2, 4])]),
    ((2, .two, [0, 2, 1]), []),
    ((2, .two, [0, 2, 3]), [(.four, [1, 3, 0, 2])]),
    ((2, .two, [1, 2, 0]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((2, .two, [1, 2, 3]), [(.two, [0, 2, 1]), (.two, [1, 3, 2])]),
    ((2, .two, [3, 2, 0]), [(.two, [0, 2, 1]), (.two, [0, 2, 3])]),
    ((2, .two, [3, 2, 1]), [(.four, [3, 0, 1, 2])]),
    ((2, .two, [3, 2, 4]), [(.two, [1, 4, 2]), (.two, [0, 2, 3])]),
    ((2, .two, [0, 1, 2]), [(.two, [0, 2, 1]), (.two, [0, 2, 1])]),
    ((2, .two, [0, 3, 2]), [(.two, [0, 2, 1]), (.two, [0, 2, 3])]),
    ((2, .two, [1, 0, 2]), []),
    ((2, .two, [1, 3, 2]), [(.four, [3, 0, 1, 2])]),
    ((2, .two, [3, 0, 2]), [(.four, [1, 3, 0, 2])]),
    ((2, .two, [3, 1, 2]), [(.two, [0, 2, 1]), (.two, [1, 3, 2])]),
    ((2, .two, [3, 4, 2]), [(.two, [1, 3, 2]), (.two, [0, 2, 4])]),
    ((2, .threeA, [2, 3, 4]), [(.one, [0, 2]), (.four, [2, 1, 3, 4])]),
    ((2, .threeB, [2, 3, 4]), [(.four, [0, 2, 3, 4]), (.one, [2, 1])]),
    ((2, .four, [2, 0, 3, 4]), [(.two, [0, 2, 1]), (.four, [0, 2, 3, 4])]),
    ((2, .four, [2, 1, 3, 4]), [(.five, [0, 1, 2, 3, 4])]),
    ((2, .four, [2, 3, 4, 5]), [(.two, [1, 3, 2]), (.four, [0, 2, 4, 5])]),
    ((2, .four, [0, 2, 3, 4]), [(.five, [1, 3, 4, 0, 2])]),
    ((2, .four, [1, 2, 3, 4]), [(.two, [0, 2, 1]), (.four, [2, 1, 3, 4])]),
    ((2, .four, [3, 2, 4, 5]), [(.two, [0, 2, 3]), (.four, [2, 1, 4, 5])]),
    ((2, .five, [2, 3, 4, 5, 6]), [(.four, [0, 2, 5, 6]), (.four, [2, 1, 3, 4])])]
  | .threeA => [
    ((0, .one, [0, 3]), [(.one, [3, 0]), (.threeB, [0, 1, 2])]),
    ((0, .one, [3, 0]), [(.four, [0, 3, 1, 2])]),
    ((0, .two, [0, 3, 4]), [(.four, [0, 4, 1, 2]), (.one, [3, 0])]),
    ((0, .two, [3, 0, 4]), [(.four, [0, 3, 1, 2]), (.one, [4, 0])]),
    ((0, .two, [3, 4, 0]), [(.four, [0, 4, 1, 2]), (.one, [3, 0])]),
    ((0, .threeA, [0, 3, 4]), [(.threeB, [0, 1, 2]), (.threeB, [0, 3, 4])]),
    ((0, .threeB, [0, 3, 4]),
      [(.two, [0, 3, 1]), (.two, [0, 4, 2]), (.one, [3, 2]), (.one, [4, 1])]),
    ((0, .four, [0, 3, 4, 5]), [(.one, [3, 0]), (.five, [0, 4, 5, 1, 2])]),
    ((0, .four, [3, 0, 4, 5]), [(.four, [0, 3, 1, 2]), (.threeB, [0, 4, 5])]),
    ((0, .five, [0, 3, 4, 5, 6]), [(.five, [0, 5, 6, 1, 2]), (.threeB, [0, 3, 4])])]
  | .threeB => [
    ((0, .one, [0, 3]), [(.four, [3, 0, 1, 2])]),
    ((0, .one, [3, 0]), [(.one, [0, 3]), (.threeA, [0, 1, 2])]),
    ((0, .two, [0, 3, 4]), [(.one, [0, 4]), (.four, [3, 0, 1, 2])]),
    ((0, .two, [3, 0, 4]), [(.one, [0, 3]), (.four, [4, 0, 1, 2])]),
    ((0, .two, [3, 4, 0]), [(.one, [0, 4]), (.four, [3, 0, 1, 2])]),
    ((0, .threeA, [0, 3, 4]),
      [(.two, [0, 1, 3]), (.two, [0, 2, 4]), (.one, [1, 4]), (.one, [2, 3])]),
    ((0, .threeB, [0, 3, 4]), [(.threeA, [0, 1, 2]), (.threeA, [0, 3, 4])]),
    ((0, .four, [0, 3, 4, 5]), [(.four, [3, 0, 1, 2]), (.threeA, [0, 4, 5])]),
    ((0, .four, [3, 0, 4, 5]), [(.one, [0, 3]), (.five, [0, 1, 2, 4, 5])]),
    ((0, .five, [0, 3, 4, 5, 6]), [(.five, [0, 1, 2, 3, 4]), (.threeA, [0, 5, 6])])]
  | .four => [
    ((0, .one, [0, 1]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((0, .one, [0, 4]), [(.one, [1, 0]), (.four, [4, 0, 2, 3])]),
    ((0, .one, [1, 0]), [(.one, [0, 2]), (.one, [0, 3]), (.one, [1, 2]), (.one, [1, 3])]),
    ((0, .one, [4, 0]), [(.two, [0, 4, 1]), (.threeA, [0, 2, 3])]),
    ((0, .two, [0, 1, 4]), [(.two, [0, 4, 1]), (.four, [1, 0, 2, 3])]),
    ((0, .two, [0, 4, 1]), [(.five, [4, 0, 1, 2, 3])]),
    ((0, .two, [0, 4, 5]), [(.two, [0, 5, 1]), (.four, [4, 0, 2, 3])]),
    ((0, .two, [1, 0, 4]), [(.five, [4, 0, 1, 2, 3])]),
    ((0, .two, [4, 0, 1]), [(.two, [0, 4, 1]), (.four, [1, 0, 2, 3])]),
    ((0, .two, [4, 0, 5]), [(.two, [0, 4, 1]), (.four, [5, 0, 2, 3])]),
    ((0, .two, [1, 4, 0]), [(.two, [0, 4, 1]), (.four, [1, 0, 2, 3])]),
    ((0, .two, [4, 1, 0]), [(.five, [4, 0, 1, 2, 3])]),
    ((0, .two, [4, 5, 0]), [(.two, [0, 5, 1]), (.four, [4, 0, 2, 3])]),
    ((0, .threeA, [0, 4, 5]), [(.one, [1, 0]), (.five, [0, 2, 3, 4, 5])]),
    ((0, .threeB, [0, 4, 5]), [(.four, [1, 0, 4, 5]), (.threeA, [0, 2, 3])]),
    ((0, .four, [0, 1, 4, 5]), [(.four, [1, 0, 2, 3]), (.four, [1, 0, 4, 5])]),
    ((0, .four, [0, 4, 5, 6]), [(.four, [1, 0, 5, 6]), (.four, [4, 0, 2, 3])]),
    ((0, .four, [1, 0, 4, 5]),
      [(.two, [0, 2, 4]), (.two, [0, 3, 5]), (.two, [1, 2, 5]), (.two, [1, 3, 4])]),
    ((0, .four, [4, 0, 5, 6]), [(.two, [0, 4, 1]), (.five, [0, 2, 3, 5, 6])]),
    ((0, .five, [0, 4, 5, 6, 7]), [(.four, [1, 0, 6, 7]), (.five, [0, 2, 3, 4, 5])]),
    ((1, .one, [1, 0]), [(.one, [2, 0]), (.one, [2, 1]), (.one, [3, 0]), (.one, [3, 1])]),
    ((1, .one, [1, 4]), [(.two, [0, 4, 1]), (.threeB, [1, 2, 3])]),
    ((1, .one, [0, 1]), [(.two, [0, 2, 1]), (.two, [0, 3, 1])]),
    ((1, .one, [4, 1]), [(.one, [1, 0]), (.four, [1, 4, 2, 3])]),
    ((1, .two, [1, 0, 4]), [(.five, [4, 2, 3, 0, 1])]),
    ((1, .two, [1, 4, 0]), [(.two, [0, 4, 1]), (.four, [1, 0, 2, 3])]),
    ((1, .two, [1, 4, 5]), [(.two, [0, 4, 1]), (.four, [1, 5, 2, 3])]),
    ((1, .two, [0, 1, 4]), [(.two, [0, 4, 1]), (.four, [1, 0, 2, 3])]),
    ((1, .two, [4, 1, 0]), [(.five, [4, 2, 3, 0, 1])]),
    ((1, .two, [4, 1, 5]), [(.two, [0, 5, 1]), (.four, [1, 4, 2, 3])]),
    ((1, .two, [0, 4, 1]), [(.five, [4, 2, 3, 0, 1])]),
    ((1, .two, [4, 0, 1]), [(.two, [0, 4, 1]), (.four, [1, 0, 2, 3])]),
    ((1, .two, [4, 5, 1]), [(.two, [0, 4, 1]), (.four, [1, 5, 2, 3])]),
    ((1, .threeA, [1, 4, 5]), [(.four, [1, 0, 4, 5]), (.threeB, [1, 2, 3])]),
    ((1, .threeB, [1, 4, 5]), [(.one, [1, 0]), (.five, [1, 4, 5, 2, 3])]),
    ((1, .four, [1, 0, 4, 5]),
      [(.two, [0, 4, 2]), (.two, [0, 5, 3]), (.two, [1, 4, 3]), (.two, [1, 5, 2])]),
    ((1, .four, [1, 4, 5, 6]), [(.two, [0, 4, 1]), (.five, [1, 5, 6, 2, 3])]),
    ((1, .four, [0, 1, 4, 5]), [(.four, [1, 0, 2, 3]), (.four, [1, 0, 4, 5])]),
    ((1, .four, [4, 1, 5, 6]), [(.four, [1, 0, 5, 6]), (.four, [1, 4, 2, 3])]),
    ((1, .five, [1, 4, 5, 6, 7]), [(.four, [1, 0, 4, 5]), (.five, [1, 6, 7, 2, 3])])]
  | .five => [
    ((0, .one, [0, 5]), [(.four, [5, 0, 3, 4]), (.threeB, [0, 1, 2])]),
    ((0, .one, [5, 0]), [(.four, [0, 5, 1, 2]), (.threeA, [0, 3, 4])]),
    ((0, .two, [0, 5, 6]), [(.four, [0, 6, 1, 2]), (.four, [5, 0, 3, 4])]),
    ((0, .two, [5, 0, 6]), [(.four, [0, 5, 1, 2]), (.four, [6, 0, 3, 4])]),
    ((0, .two, [5, 6, 0]), [(.four, [0, 6, 1, 2]), (.four, [5, 0, 3, 4])]),
    ((0, .threeA, [0, 5, 6]), [(.five, [0, 3, 4, 5, 6]), (.threeB, [0, 1, 2])]),
    ((0, .threeB, [0, 5, 6]), [(.threeA, [0, 3, 4]), (.five, [0, 5, 6, 1, 2])]),
    ((0, .four, [0, 5, 6, 7]), [(.four, [5, 0, 3, 4]), (.five, [0, 6, 7, 1, 2])]),
    ((0, .four, [5, 0, 6, 7]), [(.four, [0, 5, 1, 2]), (.five, [0, 3, 4, 6, 7])]),
    ((0, .five, [0, 5, 6, 7, 8]), [(.five, [0, 3, 4, 5, 6]), (.five, [0, 7, 8, 1, 2])])]

/-- The condition on a row: on the labels below `m` the blocks `new` have the sum of `old` mutated
at `p`, use the other labels no more than `old`, and use `p` at most twice. -/
def CheckOK (m p : ℕ) (old new : List (Block ℕ)) : Prop :=
  (∀ b ∈ new, b.Valid ∧ ∀ x ∈ b.vert, x < m) ∧
    (∀ i < m, slotSum new i ≤ if i = p then 2 else slotSum old i) ∧
    ∀ i < m, ∀ j < m, blockSum new i j = matrixMutation id (Matrix.of (blockSum old)) p i j

instance (m p : ℕ) (old new : List (Block ℕ)) : Decidable (CheckOK m p old new) := by
  unfold CheckOK matrixMutation
  simp only [Matrix.of_apply]
  infer_instance

/-- The lone block of a kind on its own labels. -/
def singleBlock (t : BlockType) : Block ℕ := ⟨t, List.range t.card⟩

/-- A label list continued at the positions `pos, pos + 1, …`: at the positions of outlets an old
outlet below `o₁` or the next new label, at the others the next new label. -/
def completions (o₁ o₂ : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | fuel + 1, pos, n =>
    (if pos < o₂ then
        (List.range o₁).flatMap fun a => (completions o₁ o₂ fuel (pos + 1) n).map (List.cons a)
      else []) ++
      (completions o₁ o₂ fuel (pos + 1) (n + 1)).map (List.cons n)

/-- The least number above the labels of a list and at least `c`. -/
def labelBound (c : ℕ) (l : List ℕ) : ℕ := l.foldl (fun m x => max m (x + 1)) c

/-- The ways in which a second block of kind `t₂` meets one of kind `t₁` at its outlet `p`. -/
def meetings (t₁ : BlockType) (p : ℕ) (t₂ : BlockType) : List (List ℕ) :=
  (completions t₁.numOutlets t₂.numOutlets t₂.card 0 t₁.card).filter fun l =>
    decide l.Nodup && decide (p ∈ l)

/-- The check of the table for lone blocks. -/
def singleOK (t : BlockType) : Bool :=
  (List.range t.card).all fun p =>
    match (singleTable t).lookup p with
    | none => false
    | some new => decide (CheckOK t.card p [singleBlock t] (labelBlocks new))

/-- The check of the table for two blocks, the first of kind `t₁`. -/
def pairOK (t₁ : BlockType) : Bool :=
  (List.range t₁.numOutlets).all fun p => allKinds.all fun t₂ =>
    (meetings t₁ p t₂).all fun l =>
      match (pairTable t₁).lookup (p, t₂, l) with
      | none => false
      | some new =>
        decide (CheckOK (labelBound t₁.card l) p [singleBlock t₁, ⟨t₂, l⟩] (labelBlocks new))

/-- A block that is neither an arrow nor a triangle loses weight at one of its dead ends. -/
def dropOK (t : BlockType) : Bool :=
  decide (kindWeight t = 0) || (List.range t.card).any fun p =>
    decide (t.numOutlets ≤ p) &&
      match (singleTable t).lookup p with
      | none => false
      | some new => decide ((new.map fun b => kindWeight b.1).sum < kindWeight t)

/-- Every row for a lone block is correct. -/
theorem singleOK_eq_true (t : BlockType) : singleOK t = true := by
  cases t <;> decide +kernel

/-- Every row for two blocks is correct. -/
theorem pairOK_eq_true (t : BlockType) : pairOK t = true := by
  cases t <;> decide +kernel

/-- The blocks of type III, IV and V lose weight under a mutation at a dead end. -/
theorem dropOK_eq_true (t : BlockType) : dropOK t = true := by
  cases t <;> decide +kernel

end Cluster.Quiv
