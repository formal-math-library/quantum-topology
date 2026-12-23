/-
The cobordism that closes a cycle of intervals into a circle.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cycle caps

In the normal form of an open-closed cobordism each cycle of the open boundary permutation is
represented by one elementary piece: `q - 1` flat multiplications which fuse the `q` intervals
of the cycle, followed by a cozipper which turns the fused interval into a circle.  Such a
cobordism is an annulus with the circle at one of its ends and, alternating along the other
boundary circle, the `q` intervals and `q` arcs of free boundary.

As in `Canon.Bordism.OpenClosed.Operators`, an open-closed cobordism is an open-closed surface
with enumerated string boundaries, and there is one boundary condition.

## Main definition

* `OpenClosedBorderedSurface.IsCycleCap q S inc out`
-/

open Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory (IsEnumeration)

/-- The open-closed cobordism `S` is `A(q)`, the composite of `q - 1` flat multiplications and a
cozipper, from `q ≥ 1` intervals to one circle: an annulus whose boundary is cut into `2 q + 1`
pieces, namely the outgoing circle `out 0`, the incoming intervals `inc i` and free boundary, such
that a free arc leads from the end of the interval `inc (i + 1)` to the start of the interval
`inc i`, the indices being read modulo `q`.  For `q = 1` this is the cozipper.

See more: lauda-pfeiffer-open-closed-strings p.27
See more: lauda-pfeiffer-open-closed-strings p.27
Convention: the composite is given by the surface that it is, up to diffeomorphism, an annulus up to homeomorphism; incoming intervals have the boundary orientation, so along it the inputs come in descending order (μ has cycle right input, left input, output); one boundary condition. -/
def IsCycleCap (q : ℕ) (S : OpenClosedBorderedSurface.{u} Unit) (inc : Fin q → Fin S.n)
    (out : Fin 1 → Fin S.n) : Prop :=
  0 < q ∧ IsEnumeration S (fun _ => some ((), ())) (fun _ => none) inc out ∧ S.n = 2 * q + 1 ∧
    Nonempty (S.W ≃ₜ Circle × unitInterval) ∧
      ∀ i : Fin q, ∃ (k : Fin S.n) (I I' : Set S.W) (x y x' y' : S.W), S.label k = some () ∧
        S.piece (inc (finRotate q i)) = (I, Sum.inr (x, y)) ∧
          S.piece (inc i) = (I', Sum.inr (x', y')) ∧
            y ∈ (S.piece k).carrier ∧ x' ∈ (S.piece k).carrier

end OpenClosedBorderedSurface

end
