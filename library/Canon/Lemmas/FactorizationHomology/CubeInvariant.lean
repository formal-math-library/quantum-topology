import Canon.Lemmas.FactorizationHomology.ChiralInvariant
import Canon.Lemmas.FactorizationHomology.CubeAtPoint

/-!
# The invariant *contains a cube*

A piece *contains a cube* if the standard cube has an embedding in it.  A piece contains a cube
exactly when it has a point, so the map of this property from `FrOp n` to truth values is a
symmetric monoidal functor.

## Main results

* `FrOp.exists_index_of_isCoCartesianEdge_of_cube`: a member of the target of a coCartesian
  edge that contains a cube contains the image of a member of the source that contains a cube.
* `FrOp.isSymMonFunctor_ofInvariant_cube`: the invariant *contains a cube* is a symmetric
  monoidal functor to truth values.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FrOp

/-- A member of the target of a coCartesian edge of `FrOp n` that contains a cube contains the
image of a member of the source that contains a cube. -/
theorem exists_index_of_isCoCartesianEdge_of_cube {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge (proj.{w} n) ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (j : Fin Y.card) (hj : Nonempty (Emb1 (Sum.inl 1 : Piece n) (Y.piece j))) :
    ∃ i, FrFam.Hom.index f i = some j ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) (X.piece i)) := by
  simp only [Emb1.nonempty_cube_iff] at hj ⊢
  exact exists_index_of_isCoCartesianEdge_of_nonempty f hf j hj

/-- The map of the invariant *contains a cube* is a symmetric monoidal functor to truth
values. -/
theorem isSymMonFunctor_ofInvariant_cube :
    IsSymMonFunctor (proj.{w} n) PropFam.proj
      (ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
        fun _ _ e h => h.map e.comp) :=
  isSymMonFunctor_ofInvariant _ _ fun _ _ f hf j hj =>
    exists_index_of_isCoCartesianEdge_of_cube f hf j hj

end FrOp

end FactorizationHomology
