/-
Quasi-coherent sheaves on the character stack of a path connected space.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Equivalence
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Repack
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The character stack of a path connected space

The quasi-coherent sheaves on the character stack of a path connected space are those on the
quotient of the space of homomorphisms of its fundamental group, at any base point and for any
homeomorphic copy of the space.

## Main results

* `Stack.nonempty_qcoh_equivalence_characterStackQCoh`: the comparison.
-/

open AffineGroup CategoryTheory

universe u v

noncomputable section

namespace FactorizationHomology.Bridge.Stack

/-- A homeomorphism gives an isomorphism of fundamental groups. -/
def fundamentalGroupEquiv {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (h x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    h.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd _

/-- For a path connected space with a homeomorphic copy in the universe of the field, the sheaves
on the character stack are the sheaves on the quotient stack of homomorphisms of the fundamental
group of the copy. -/
theorem nonempty_qcoh_equivalence_characterStackQCoh (k : Type u) [Field k] (H : Type u)
    [CommRing H] [HopfAlgebra k H] {X : Type v} [TopologicalSpace X] [PathConnectedSpace X]
    {Y : Type u} [TopologicalSpace Y] (h : X ≃ₜ Y) (y : Y) :
    Nonempty ((CharacterStack k H X).QCoh ≌
      Canon.CharacterStackQCoh (Canon.affineGroupPoints k H) (FundamentalGroup Y y)) := by
  let : Unique (ZerothHomotopy X) := uniqueOfSubsingleton (Classical.arbitrary _)
  have : PathConnectedSpace Y := h.surjective.pathConnectedSpace h.continuous
  let e : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out ≃* FundamentalGroup Y y := fun c =>
    (fundamentalGroupEquiv h c.out).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ y)
  exact ⟨(equivalencePointsStack e).trans pointsStackEquivalence⟩

end FactorizationHomology.Bridge.Stack
