import Canon.Bordism.Higher.EmptyBordism
import Canon.HigherCat.LoopGamma
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Higher.IntervalPair
import Canon.Lemmas.Bordism.Unoriented.Category

/-!
# Empty arrows of the bordisms cut along one direction

Two ordered intervals and the empty manifold are an arrow of the bordisms cut along one
direction, with nothing in it.

## Main definitions

* `HigherBord.LoopedBord.emptyArrow k I`: the empty manifold cut by the intervals `I`.

## Main results

* `HigherBord.mk_sphere_forget_ne_id`: the sphere is not the identity of the empty manifold.
-/

open CategoryTheory Opposite Simplicial HigherCat
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

namespace LoopedBord

/-- The index `(1)` written as `⦋1⦌` in front of the empty index, and as the constant index. -/
def consIndexHom :
    (consFunctor 0).obj (⦋1⦌, zeroIndex 0) ⟶ (fun _ : Fin (1 + 0) => ⦋1⦌) :=
  Fin.cases (𝟙 ⦋1⦌) fun j => j.elim0

/-- The empty manifold cut by the two intervals `I`, an arrow of the bordisms cut along one
direction. -/
def emptyArrow (k : ℕ) (I : IntSimplex 1 0) :
    (((loopGamma 0 (PBordGamma (1 + k) (1 + 0))
      (PBordGamma.empty (1 + k) (1 + 0) 0)).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌ :=
  (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).map consIndexHom.op).app (op ⦋0⦌)
    ⟨(fun _ => I, fun _ => ∅),
      ⟨0, fun _ => ⟨PBordSimplex.empty 0 (1 + k) fun _ => I, rfl, Set.image_empty _⟩⟩,
      fun _ _ _ => Set.disjoint_empty _⟩

end LoopedBord

/-- The sphere, as a bordism from the empty manifold to itself, is not the identity. -/
theorem mk_sphere_forget_ne_id (k : ℕ) :
    (Unoriented.BordismB.Hom.mk (_root_.BordismB.sphere k).forget :
        Unoriented.BordismB.ClosedManifold.empty k ⟶ Unoriented.BordismB.ClosedManifold.empty k) ≠
      𝟙 (Unoriented.BordismB.ClosedManifold.empty k) := by
  intro h
  obtain ⟨ψ, -⟩ := Unoriented.BordismB.Hom.mk_eq_mk_iff.1 h
  have : Nonempty (_root_.BordismB.sphere k).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier k
  exact (Unoriented.BordismB.isEmpty_cylinder_empty k).false (ψ (Classical.arbitrary _))

end HigherBord
