/-
Interactions that satisfy the classical master equation are BF-like theories.
-/
import Canon.FieldTheory.BVBFV.LieTheory

/-!
# Interactions with the classical master equation

## Main results

* `BVBFV.Interaction.exists_toInteraction_eq`
-/

open scoped Manifold ContDiff

namespace BVBFV

/-- **An interaction that satisfies the classical master equation** is that of a BF-like theory. -/
theorem Interaction.exists_toInteraction_eq {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type}
    [Fintype ι] [DecidableEq ι] (I : Interaction n M ι) (h : I.SatisfiesCME) :
    ∃ V : BFLikeTheory n M (1 : ι → ℤ), V.toInteraction = I :=
  ⟨{ Monomial := I.Monomial
     arity := I.arity
     field := I.field
     coeffDegree := I.coeffDegree
     coeff := I.coeff
     degree_eq := fun t => by rw [shiftedDegree_one, I.degree_eq]
     isSmooth := I.isSmooth
     closed := I.closed
     masterEquation := fun w x q v => (masterCoefficient_one I w x v).trans
       (by rw [h w x q v, mul_zero]) }, rfl⟩

end BVBFV
