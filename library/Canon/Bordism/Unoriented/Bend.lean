/-
Bending an end of an unoriented collared bordism to the other side.
-/
import Canon.Bordism.Unoriented.Monoidal
import Canon.Manifold.ElimCollar
import Canon.Lemmas.Manifold.ElimCollar

/-!
# Bending the ends of an unoriented bordism

An end `N` of a bordism can be read as an incoming end or as an outgoing end.  Without
orientations this costs nothing: the same manifold `W` with the same collars is a bordism from
`M` to `N`, a bordism from `N ⊔ M` to the empty manifold, a bordism from the empty manifold to
`N ⊔ M`, and a bordism from `N` to `M`.  (For oriented bordisms, in `Canon.Bordism.Bend`, the
end which changes sides changes its orientation.)  Applied to a cylinder this gives the
evaluation and coevaluation bordisms that exhibit every closed manifold as its own dual.

## Main definitions

* `Unoriented.BordismB.bendOut W`: the bordism `W : M → N` as a bordism `N ⊔ M → ∅`.
* `Unoriented.BordismB.bendIn W`: the bordism `W : M → N` as a bordism `∅ → N ⊔ M`.
* `Unoriented.BordismB.mate W`: the bordism `W : M → N` as a bordism `N → M`.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- The boundary of a bordism is the image of the boundary of the half line under the collar
made of its two collars. -/
theorem boundary_eq_image_elimCollar (W : BordismB M N) :
    (𝓡∂ (m + 1)).boundary W.carrier =
      Manifold.elimCollar W.outCollar W.inCollar '' {p | p.1.1 0 = 0} :=
  W.boundary_eq.trans ((Set.union_comm _ _).trans
    (Manifold.image_elimCollar W.outCollar W.inCollar {t | t.1 0 = 0}).symm)

/-- The bordism `W` from `M` to `N` with its outgoing end bent to the incoming side: the same
manifold, as a bordism from `N ⊔ M` to the empty manifold.  Its incoming collar is the collar of
`N` on the first summand and the collar of `M` on the second. -/
def bendOut (W : BordismB M N) : BordismB (N.sum M) (ClosedManifold.empty m) where
  carrier := W.carrier
  inCollar := Manifold.elimCollar W.outCollar W.inCollar
  outCollar := fun p => isEmptyElim p.2
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      (Manifold.isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_outCollar
          W.isLocalDiffeomorph_inCollar)
      (fun p => isEmptyElim p.2)
  injective_collar := Manifold.injective_elimCollar
      (Manifold.injective_elimCollar W.injective_outCollar W.injective_inCollar W.disjoint_range.symm)
      (fun p => isEmptyElim p.2)
      (by
        rw [Set.range_eq_empty
          (fun p : EuclideanHalfSpace 1 × (ClosedManifold.empty m).carrier =>
            (isEmptyElim p.2 : W.carrier))]
        exact Set.disjoint_empty _)
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      (W.boundary_eq_image_elimCollar.trans ((Set.union_empty _).symm.trans
        (congrArg (fun s => _ ∪ s) (Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)).symm)))

/-- The bordism `W` from `M` to `N` with its incoming end bent to the outgoing side: the same
manifold, as a bordism from the empty manifold to `N ⊔ M`.  Its outgoing collar is the collar of
`N` on the first summand and the collar of `M` on the second. -/
def bendIn (W : BordismB M N) : BordismB (ClosedManifold.empty m) (N.sum M) where
  carrier := W.carrier
  inCollar := fun p => isEmptyElim p.2
  outCollar := Manifold.elimCollar W.outCollar W.inCollar
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      (fun p => isEmptyElim p.2)
      (Manifold.isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_outCollar
          W.isLocalDiffeomorph_inCollar)
  injective_collar := Manifold.injective_elimCollar
      (fun p => isEmptyElim p.2)
      (Manifold.injective_elimCollar W.injective_outCollar W.injective_inCollar W.disjoint_range.symm)
      (by
        rw [Set.range_eq_empty
          (fun p : EuclideanHalfSpace 1 × (ClosedManifold.empty m).carrier =>
            (isEmptyElim p.2 : W.carrier))]
        exact Set.empty_disjoint _)
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      (W.boundary_eq_image_elimCollar.trans ((Set.empty_union _).symm.trans
        (congrArg (fun s => s ∪ _) (Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)).symm)))

/-- The bordism `W` from `M` to `N` read backwards: the same manifold with its two collars
exchanged, a bordism from `N` to `M`.  In the unoriented bordism category it is the morphism
dual to `W`. -/
def mate (W : BordismB M N) : BordismB N M where
  carrier := W.carrier
  inCollar := W.outCollar
  outCollar := W.inCollar
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      W.isLocalDiffeomorph_outCollar
      W.isLocalDiffeomorph_inCollar
  injective_collar := Manifold.injective_elimCollar
      W.injective_outCollar
      W.injective_inCollar
      W.disjoint_range.symm
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      (W.boundary_eq.trans (Set.union_comm _ _))

end BordismB

end

end Unoriented
