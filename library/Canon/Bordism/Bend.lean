/-
Bending an end of a collared bordism to the other side.
-/
import Canon.Bordism.Reverse
import Canon.Bordism.DisjointUnion
import Canon.Manifold.ElimCollar
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Bending the ends of a bordism

An end `N` of an oriented bordism can be read as an incoming end or as an outgoing end, at the
price of reversing the orientation of `N`: the same oriented manifold `W` with the same collars
is a bordism from `M` to `N`, a bordism from `N̄ ⊔ M` to the empty manifold, a bordism from
the empty manifold to `N ⊔ M̄`, and a bordism from `N̄` to `M̄`.  Applied to a cylinder this
gives the evaluation and coevaluation bordisms that exhibit `M̄` as the dual of `M`.

## Main definitions

* `BordismB.bendOut W`: the bordism `W : M → N` as a bordism `N̄ ⊔ M → ∅`.
* `BordismB.bendIn W`: the bordism `W : M → N` as a bordism `∅ → N ⊔ M̄`.
* `BordismB.mate W`: the bordism `W : M → N` as a bordism `N̄ → M̄`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The collar of the outgoing end preserves orientation when that end is given the reversed
orientation. -/
theorem preserves_outCollar_neg (W : BordismB M N) :
    (halfLine.prod (-N.orientation)).Preserves W.orientation W.outCollar := by
  rw [Manifold.Orientation.prod_neg]
  exact Manifold.Orientation.neg_preserves_iff.2 W.reverses_outCollar

/-- The collar of the incoming end reverses orientation when that end is given the reversed
orientation. -/
theorem reverses_inCollar_neg (W : BordismB M N) :
    (halfLine.prod (-M.orientation)).Reverses W.orientation W.inCollar := by
  rw [Manifold.Orientation.prod_neg]
  exact Manifold.Orientation.neg_reverses_iff.2 W.preserves_inCollar

/-- The boundary of a bordism is the image of the boundary of the half line under the collar
made of its two collars. -/
theorem boundary_eq_image_elimCollar (W : BordismB M N) :
    (𝓡∂ (m + 1)).boundary W.carrier =
      Manifold.elimCollar W.outCollar W.inCollar '' {p | p.1.1 0 = 0} :=
  W.boundary_eq.trans ((Set.union_comm _ _).trans
    (Manifold.image_elimCollar W.outCollar W.inCollar {t | t.1 0 = 0}).symm)

/-- The bordism `W` from `M` to `N` with its outgoing end bent to the incoming side: the same
oriented manifold, as a bordism from `N̄ ⊔ M` to the empty manifold.  The collar of `N`, which
reversed orientation for the orientation of `N`, preserves it for the reversed orientation, so
it is an incoming collar of `N̄`. -/
def bendOut (W : BordismB M N) : BordismB (N.reverse.sum M) (ClosedOrientedManifold.empty m) where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := Manifold.elimCollar W.outCollar W.inCollar
  outCollar := fun p => isEmptyElim p.2
  isLocalDiffeomorph_inCollar :=
    Manifold.isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_outCollar
      W.isLocalDiffeomorph_inCollar
  injective_inCollar :=
    Manifold.injective_elimCollar W.injective_outCollar W.injective_inCollar W.disjoint_range.symm
  preserves_inCollar :=
    Manifold.Orientation.preserves_elimCollar W.preserves_outCollar_neg W.preserves_inCollar
  isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
  injective_outCollar := fun p => isEmptyElim p.2
  reverses_outCollar := fun p => isEmptyElim p.2
  disjoint_range := by
    rw [Set.range_eq_empty
      (fun p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.empty m).carrier =>
        (isEmptyElim p.2 : W.carrier))]
    exact Set.disjoint_empty _
  boundary_eq := W.boundary_eq_image_elimCollar.trans ((Set.union_empty _).symm.trans
    (congrArg (fun s => _ ∪ s) (Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)).symm))

/-- The bordism `W` from `M` to `N` with its incoming end bent to the outgoing side: the same
oriented manifold, as a bordism from the empty manifold to `N ⊔ M̄`.  The collar of `M`, which
preserved orientation for the orientation of `M`, reverses it for the reversed orientation, so
it is an outgoing collar of `M̄`. -/
def bendIn (W : BordismB M N) : BordismB (ClosedOrientedManifold.empty m) (N.sum M.reverse) where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := fun p => isEmptyElim p.2
  outCollar := Manifold.elimCollar W.outCollar W.inCollar
  isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
  injective_inCollar := fun p => isEmptyElim p.2
  preserves_inCollar := fun p => isEmptyElim p.2
  isLocalDiffeomorph_outCollar :=
    Manifold.isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_outCollar
      W.isLocalDiffeomorph_inCollar
  injective_outCollar :=
    Manifold.injective_elimCollar W.injective_outCollar W.injective_inCollar W.disjoint_range.symm
  reverses_outCollar :=
    Manifold.Orientation.reverses_elimCollar W.reverses_outCollar W.reverses_inCollar_neg
  disjoint_range := by
    rw [Set.range_eq_empty
      (fun p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.empty m).carrier =>
        (isEmptyElim p.2 : W.carrier))]
    exact Set.empty_disjoint _
  boundary_eq := W.boundary_eq_image_elimCollar.trans ((Set.empty_union _).symm.trans
    (congrArg (fun s => s ∪ _) (Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)).symm))

/-- The bordism `W` from `M` to `N` read backwards: the same oriented manifold with its two
collars exchanged, a bordism from `N̄` to `M̄`.  In the bordism category it is the morphism dual
to `W`. -/
def mate (W : BordismB M N) : BordismB N.reverse M.reverse where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.outCollar
  outCollar := W.inCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_outCollar
  injective_inCollar := W.injective_outCollar
  preserves_inCollar := W.preserves_outCollar_neg
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_inCollar
  injective_outCollar := W.injective_inCollar
  reverses_outCollar := W.reverses_inCollar_neg
  disjoint_range := W.disjoint_range.symm
  boundary_eq := W.boundary_eq.trans (Set.union_comm _ _)

end BordismB
