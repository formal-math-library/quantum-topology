/-
The weights that the state sum of Douglas and Reutter inverts are not zero.
-/
import Canon.Lemmas.DouglasReutter.Dimension.FactorisationWeight
import Canon.Lemmas.DouglasReutter.Moves.Contraction

/-!
# The inverted weights of the state sum of Douglas and Reutter

The state sum divides by the dimension of the prefusion 2-category at every vertex and by the
product `d(X)` at every edge with the simple object `X`. Over an algebraically closed field of
characteristic zero neither of these numbers is zero, so the quotients have their ordinary
meaning.

## Main results

* `Checks.DouglasReutterWeights.dim_ne_zero`: the weight of a vertex.
* `Checks.DouglasReutterWeights.simpleDim_ne_zero`: the weight of an edge.
-/

universe w' w v u

namespace Checks.DouglasReutterWeights

open CategoryTheory Bicategory SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] [CharZero k] (h : M.IsPrefusion k)
  {P : M.PlanarPivotal} (S : Pivotal P)

include h P in
/-- **The weight of a vertex.** In characteristic zero the dimension of a prefusion 2-category
with a planar pivotal structure is not zero. -/
theorem dim_ne_zero : Bicategory.dim B k ≠ 0 := by
  have := h.locallyLinear
  have := h.isFinitePresemisimple
  exact IsFinitePresemisimple.dim_ne_zero P.toPlanarPivotal ⟨M.tensorUnit, h.isSimple_tensorUnit⟩

include h in
omit [IsAlgClosed k] [CharZero k] in
/-- In a prefusion 2-category the component of a simple object has a positive number of classes of
simple objects. -/
theorem numSimpleClassesInComponent_ne_zero (X : {X : B // IsSimple X}) :
    numSimpleClassesInComponent X ≠ 0 := by
  classical
  have := h.locallyLinear
  have := h.isPresemisimple.isLocallySemisimple
  obtain ⟨O⟩ := DouglasReutter.Moves.nonempty_objectFamily h
  obtain ⟨i, hi⟩ := O.exists_equivalence X.1 X.2
  rw [numSimpleClassesInComponent_eq_card (fun i => ⟨O.obj i, O.isSimple i⟩) O.eq_of_equivalence
    (fun X => O.exists_equivalence X.1 X.2) simpleComponents_mk_eq_of_equivalence X]
  exact Finset.card_ne_zero.2 ⟨i, by
    simpa using (simpleComponents_mk_eq_of_equivalence (X := X)
      (Y := ⟨O.obj i, O.isSimple i⟩) hi).symm⟩

/-- **The weight of an edge.** In characteristic zero the product `d(X)` of a simple object `X`
of a prefusion 2-category with a pivotal structure is not zero. -/
theorem simpleDim_ne_zero (X : {X : B // IsSimple X}) : h.simpleDim S X ≠ 0 :=
  mul_ne_zero (mul_ne_zero (h.objDim_ne_zero S X.2)
    (DouglasReutter.Moves.homDim_self_ne_zero h (P := P) X.2))
    (Nat.cast_ne_zero.2 (numSimpleClassesInComponent_ne_zero h X))

end Checks.DouglasReutterWeights
