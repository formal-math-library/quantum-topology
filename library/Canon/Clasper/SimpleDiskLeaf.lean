/-
Simple disk-leaves of claspers, after Habiro, Claspers and finite type invariants of links, §2.2.
-/
import Canon.Clasper.Boxed

/-!
# Simple disk-leaves

A disk-leaf of a clasper for a link is the one kind of constituent that the link may cross.  A
disk-leaf that the link crosses exactly once is called simple.

## Main definitions

* `Clasper.BoxedClasper.IsSimpleDiskLeaf G d`: the disk-leaf number `d` of the clasper `G` for
  `γ` meets `γ` in exactly one point.
-/

open scoped Manifold

namespace Clasper

namespace BoxedClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The disk-leaf number `d` of the clasper `G` for the set `γ` (in the source: a link) is
simple: its intersection with `γ` consists of exactly one point.

See more: habiro-claspers p.11
See more: habiro-claspers p.11
Convention: the disk-leaves of a clasper are numbered. -/
def IsSimpleDiskLeaf (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves) : Prop :=
  ∃ x, G.diskLeaf d ∩ γ = {x}

end BoxedClasper

end Clasper
