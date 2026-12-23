/-
Closed oriented manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bordism.Empty
import Canon.Bordism.Reverse
import Canon.Bordism.Monoidal
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Closed oriented manifolds in the two parts of the library

`BordismB.ClosedOrientedManifold` and `Canon.ClosedOrientedManifold` bundle the same data, with
the two structures of an orientation.  The bijection between them keeps the carrier, its topology
and its atlas definitionally, and commutes with reversal, disjoint union and the empty manifold.

## Main results

* `BordismB.ClosedOrientedManifold.otherEquiv`: the two types are in bijection.
* `BordismB.ClosedOrientedManifold.isOrientableManifold_other`: the underlying space is orientable
  as a topological manifold.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {m : ℕ}

/-- The same closed manifold, with the orientation read through positive frames. -/
@[reducible]
def toOther (M : ClosedOrientedManifold m) : Canon.ClosedOrientedManifold m where
  carrier := M.carrier
  orientation := M.orientation.toOther

/-- The same closed manifold, with the orientation read as a ray of forms carried by linear
equivalences. -/
@[reducible]
def ofOther (M : Canon.ClosedOrientedManifold m) : ClosedOrientedManifold m where
  carrier := M.carrier
  orientation := Manifold.Orientation.ofOther M.orientation

/-- The round trip from this library changes nothing. -/
@[simp] theorem ofOther_toOther (M : ClosedOrientedManifold m) : ofOther M.toOther = M := rfl

/-- The round trip from the other part of the library changes nothing. -/
@[simp] theorem toOther_ofOther (M : Canon.ClosedOrientedManifold m) : (ofOther M).toOther = M :=
  rfl

/-- The two types of closed oriented manifolds are in bijection. -/
@[simps] def otherEquiv : ClosedOrientedManifold m ≃ Canon.ClosedOrientedManifold m where
  toFun := toOther
  invFun := ofOther
  left_inv := ofOther_toOther
  right_inv := toOther_ofOther

/-- Reversal is the same operation. -/
@[simp] theorem toOther_reverse (M : ClosedOrientedManifold m) :
    M.reverse.toOther = M.toOther.reverse := rfl

/-- Reversal is the same operation, starting from the other part of the library. -/
@[simp] theorem ofOther_reverse (M : Canon.ClosedOrientedManifold m) :
    ofOther M.reverse = (ofOther M).reverse := rfl

/-- The orientation of a disjoint union is the same in both parts of the library. -/
theorem toOther_sum_orientation (M N : ClosedOrientedManifold m) :
    (M.orientation.sum N.orientation).toOther =
      M.orientation.toOther.sum N.orientation.toOther := by
  ext1
  funext x
  cases x <;> rfl

/-- Disjoint union is the same operation. -/
@[simp] theorem toOther_sum (M N : ClosedOrientedManifold m) :
    (M.sum N).toOther = M.toOther.disjointUnion N.toOther := by
  have h := toOther_sum_orientation M N
  exact congrArg (fun o => (⟨M.carrier ⊕ N.carrier, o⟩ : Canon.ClosedOrientedManifold m)) h

/-- Disjoint union is the same operation, starting from the other part of the library. -/
@[simp] theorem ofOther_disjointUnion (M N : Canon.ClosedOrientedManifold m) :
    ofOther (M.disjointUnion N) = (ofOther M).sum (ofOther N) :=
  otherEquiv.injective (toOther_sum (ofOther M) (ofOther N)).symm

/-- The two empty manifolds are one. -/
@[simp] theorem toOther_empty (m : ℕ) :
    (empty m).toOther = Canon.ClosedOrientedManifold.empty m := rfl

/-- The underlying space of a closed oriented manifold is orientable in the topological sense of
the other part of the library. -/
theorem isOrientableManifold_other [NeZero m] (M : ClosedOrientedManifold m) :
    Canon.IsOrientableManifold m M.carrier :=
  haveI : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) M.carrier
  Canon.isOrientableManifold_of_manifoldOrientation M.orientation.toOther

end BordismB.ClosedOrientedManifold
