/-
The splitting number of a link, after Batson and Seed.
-/
import Canon.Diagram.MixedCrossing
import Canon.Diagram.Presents
import Canon.Diagram.Skein
import Canon.Knot.SplitUnionOfKnots
import Mathlib.Data.ENat.Lattice

/-!
# The splitting number of a link

The splitting number of a link is the least number of crossing changes between different
components, with isotopies allowed in between, after which the link is the split union of its
components.

## Main definitions

* `Knot.Link.IsMixedCrossingChange K K'`: one crossing change between two components leads from
  `K` to `K'`.
* `Knot.Link.splittingNumber K`: the splitting number.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- The link `K'` of the 3-sphere is obtained from the link `K` by one crossing change between
two different components, up to isotopy: some oriented diagram of `K` has a crossing whose two
strands belong to different components, and changing it gives a diagram of `K'`.

See more: batson-seed-link-splitting-spectral p.17
Convention: the relation is on isotopy classes of oriented links; since diagrams do not number their components, it does not depend on the numbering of the components of `K` or of `K'`. -/
def IsMixedCrossingChange
    (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (D : Diagram.PD) (o : D.Orientation) (c : Fin D.numCrossings),
    D.IsMixedCrossing c ∧ D.IsDiagramOfSphere o K ∧
      (D.crossingChange c).IsDiagramOfSphere (o.crossingChange c) K'

/-- The splitting number `sp(K)` of a link of the 3-sphere: the least number `b` such that a
sequence of `b` crossing changes between different components, with isotopies allowed between
them, turns `K` into the split union of its components.

See more: batson-seed-link-splitting-spectral p.17
See more: batson-seed-link-splitting-spectral p.18
Convention: a value in `ℕ∞`, which would be `⊤` if no such sequence existed; the last link is the split union of the components of `K` in some order, as diagrams do not number components. -/
noncomputable def splittingNumber
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∃ f : Fin (b + 1) → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
    f 0 = K ∧ (∀ i : Fin b, IsMixedCrossingChange (f i.castSucc) (f i.succ)) ∧
      ∃ σ : Equiv.Perm (Fin n),
        IsSplitUnionOfKnots (fun i => K.component (σ i)) (f (Fin.last b))), (b : ℕ∞)

end Link

end Knot
