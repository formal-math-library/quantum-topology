import Canon.AlgebraicTopology.HomotopyHypothesis.Basic.Suspension
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.Basepoint
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.LowTypes
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.Witnesses.Sphere

/-!
# Tests for the suspension functors of homotopy types

* Up to the degree where the target is cut off, the suspension has the homotopy groups of the
  reduced suspension.
* The suspension of the circle has an infinite cyclic second homotopy group, like the sphere.
* The suspension of the point, with a basepoint adjoined, has an infinite cyclic fundamental group,
  like the circle.
* Weak homotopy equivalences are preserved, so the functors are defined on homotopy types.
-/

namespace HomotopyHypothesis.SuspensionTests

open ComplementaryLemmas CategoryTheory PointedTopCat Topology
open scoped Topology.Homotopy

universe u

/-- **The homotopy groups of the suspension** up to the degree `n + k + 2` are those of the reduced
suspension of the CW complex `|Sing X|`. -/
theorem nonempty_pi_suspensionFunctor_mulEquiv (n k : ℕ) (X : ConnectedNType.{u} n (k + 1)) {i : ℕ}
    (hi : i < n + (k + 2)) :
    Nonempty (π_ (i + 1) ((ConnectedNType.suspensionFunctor n k).obj X).obj.right
        ((ConnectedNType.suspensionFunctor n k).obj X).obj.pt ≃*
      π_ (i + 1) (suspension.obj (singularRealization.obj X.obj)).right
        (suspension.obj (singularRealization.obj X.obj)).pt) :=
  nonempty_pi_postnikovTruncation_mulEquiv hi _

/-- **The suspension of the circle** has an infinite cyclic second homotopy group. -/
theorem nonempty_pi_suspensionFunctor_circle :
    Nonempty (π_ 2 ((ConnectedNType.suspensionFunctor 0 0).obj circleType).obj.right
        ((ConnectedNType.suspensionFunctor 0 0).obj circleType).obj.pt ≃* Multiplicative ℤ) :=
  nonempty_pi_suspension_truncation_circle Nat.one_lt_two

/-- The suspension of pointed types preserves weak homotopy equivalences. -/
theorem weakEquivalences_suspensionFunctor_map (n k : ℕ) {X Y : ConnectedNType.{u} n (k + 1)}
    (f : X ⟶ Y) (hf : ConnectedNType.weakEquivalences n (k + 1) f) :
    ConnectedNType.weakEquivalences n (k + 2) ((ConnectedNType.suspensionFunctor n k).map f) :=
  isWeakHomotopyEquiv_suspension_truncation_map _ hf

/-- The homotopy groups of the suspension of an unpointed type up to the degree `n + 1` are those of
the reduced suspension after a basepoint is adjoined. -/
theorem nonempty_pi_suspensionFunctor_mulEquiv_zero (n : ℕ) (X : TopCat.NType.{u} n) {i : ℕ}
    (hi : i < n + 1) :
    Nonempty (π_ (i + 1) ((TopCat.NType.suspensionFunctor n).obj X).obj.right
        ((TopCat.NType.suspensionFunctor n).obj X).obj.pt ≃*
      π_ (i + 1) (suspension.obj (singularRealization.obj (addBasepoint.obj X.obj))).right
        (suspension.obj (singularRealization.obj (addBasepoint.obj X.obj))).pt) :=
  nonempty_pi_postnikovTruncation_mulEquiv hi _

/-- **The suspension of the point** as an unpointed type has an infinite cyclic fundamental group:
it is the circle. -/
theorem nonempty_pi_suspensionFunctor_point (n : ℕ) :
    Nonempty (π_ 1 ((TopCat.NType.suspensionFunctor n).obj (pointType.{u} n)).obj.right
        ((TopCat.NType.suspensionFunctor n).obj (pointType.{u} n)).obj.pt ≃* Multiplicative ℤ) :=
  nonempty_pi_suspension_truncation_point n.succ_pos

/-- The suspension of unpointed types preserves weak homotopy equivalences. -/
theorem weakEquivalences_suspensionFunctor_map_zero (n : ℕ) {X Y : TopCat.NType.{u} n} (f : X ⟶ Y)
    (hf : TopCat.NType.weakEquivalences n f) :
    ConnectedNType.weakEquivalences n 1 ((TopCat.NType.suspensionFunctor n).map f) :=
  isWeakHomotopyEquiv_suspension_truncation_map _ (isWeakHomotopyEquiv_addBasepoint_map hf)

end HomotopyHypothesis.SuspensionTests
