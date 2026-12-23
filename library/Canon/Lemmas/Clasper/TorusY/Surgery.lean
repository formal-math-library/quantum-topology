/-
Surgery on the Y-clasper of the 3-torus changes the manifold: the result has a non-commutative
fundamental group.
-/
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Clasper.TorusY.SurgeryGroup
import Canon.Lemmas.InstantonFloer.TorusCylinderData

/-!
# Surgery on the Y-clasper of the 3-torus

The Y-clasper `Clasper.TorusY.torusY` of the flat 3-torus has its three leaves around the three
circles of the torus.  It is connected and allowable, and surgery on it changes the manifold:
the result has a non-commutative fundamental group
(`Clasper.TorusY.exists_isOrientedDehnSurgery_mul_ne_mul`), while that of the torus is
commutative.

## Main statements

* `Clasper.TorusY.isAllowable_torusY`: the clasper is allowable.
* `Clasper.TorusY.exists_isSurgeryResult_torusY_mul_ne_mul`,
  `Clasper.TorusY.exists_isSurgeryResult_torusY_not_homeomorph`: some result of surgery on the
  Y-clasper of the torus is a closed oriented 3-manifold with a non-commutative fundamental
  group, hence not homeomorphic to the torus.
* `Clasper.TorusY.exists_isYSurgery_one_torus_not_homeomorph`: a `Y₁`-surgery on the torus whose
  result is not homeomorphic to the torus.
-/

open scoped Manifold ContDiff Topology

namespace Clasper.TorusY

/-- The Y-clasper of the torus is allowable: it has no disk-leaf and it has a node. -/
theorem isAllowable_torusY : torusY.IsAllowable :=
  (GraphClasper.isAllowable_iff_of_isConnected isConnected_torusY_carrier).2 ⟨rfl, Nat.one_pos⟩

/-- **Surgery on the Y-clasper of the 3-torus changes the fundamental group**: some result of
the surgery is a closed oriented 3-manifold whose fundamental group, at some point, is not
commutative. -/
theorem exists_isSurgeryResult_torusY_mul_ne_mul :
    ∃ N : BordismB.ClosedOrientedManifold 3, torusY.IsSurgeryResult N.orientation ∧
      ∃ (b : N.carrier) (p q : FundamentalGroup N.carrier b), p * q ≠ q * p := by
  obtain ⟨c, e, L, T, N, hT, hN, h⟩ := exists_isOrientedDehnSurgery_mul_ne_mul
  exact ⟨N, ⟨_, _, isSurgeryTube_torusY, c, e, L, T, hT, hN⟩, h⟩

/-- **Surgery on the Y-clasper of the 3-torus changes the manifold**: some result of the surgery
is a closed oriented 3-manifold which is not homeomorphic to the torus. -/
theorem exists_isSurgeryResult_torusY_not_homeomorph :
    ∃ N : BordismB.ClosedOrientedManifold 3, torusY.IsSurgeryResult N.orientation ∧
      ¬ Nonempty (N.carrier ≃ₜ Manifold.FlatTorus 3) := by
  obtain ⟨N, hN, b, p, q, hpq⟩ := exists_isSurgeryResult_torusY_mul_ne_mul
  exact ⟨N, hN, fun ⟨f⟩ => hpq (FundamentalGroup.mul_comm_of_homeomorph f
    (mul_comm_fundamentalGroup_flatTorus 3) b p q)⟩

/-- **A `Y₁`-surgery which changes the manifold**: the surgery on the Y-clasper of the flat
3-torus is a `Y₁`-surgery from the torus to a closed oriented 3-manifold which is not
homeomorphic to it. -/
theorem exists_isYSurgery_one_torus_not_homeomorph :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsYSurgery 1 InstantonFloer.TorusAxis.closedManifold N ∧
        ¬ Nonempty (N.carrier ≃ₜ Manifold.FlatTorus 3) := by
  obtain ⟨N, hN, h⟩ := exists_isSurgeryResult_torusY_not_homeomorph
  exact ⟨N, ⟨torusY, isConnected_torusY_carrier, isAllowable_torusY, rfl, hN⟩, h⟩

end Clasper.TorusY
