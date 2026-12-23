/-
The dimension of the dual of a 1-morphism.
-/
import Canon.Lemmas.Bicategory.Semistrict.BackTraceLeft
import Canon.Lemmas.DouglasReutter.Dimension.FactorisationWeight

/-!
# The dimension of a dual 1-morphism

The right planar trace of the identity of a dual 1-morphism is the left planar trace of the
identity of the 1-morphism, so by Proposition 2.2.9 of Douglas and Reutter both 1-morphisms have
the same dimension.

## Main results

* `DouglasReutter.Moves.dim_dual`: the dimension of the dual of a 1-morphism.
-/

universe w' w v u

namespace CategoryTheory.Bicategory.PlanarPivotal

variable {B : Type u} [Bicategory.{w, v} B]

/-- The left trace of the identity of a 1-morphism is the right trace of that of its dual. -/
theorem leftTrace_id_eq_rightTrace_id_dual (P : PlanarPivotal B) {a b : B} (f : a ⟶ b) :
    P.leftTrace (𝟙 f) = P.rightTrace (𝟙 (P.dual f)) := by
  simp [leftTrace, rightTrace, P.adj_unit_congr (P.dual_dual f)]

end CategoryTheory.Bicategory.PlanarPivotal

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- A 1-morphism and its dual have the same dimension. -/
theorem dim_dual {A X : B} (f : A ⟶ X) : h.dim S (P.dual f) = h.dim S f := by
  refine congrArg h.endUnitEquiv ?_
  rw [← S.backTrace_rightTrace, ← P.toPlanarPivotal.leftTrace_id_eq_rightTrace_id_dual,
    S.backTrace_leftTrace]

end DouglasReutter.Moves
