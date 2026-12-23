import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Round discs with cuts exist

Over any point of the base the fibre is a Euclidean plane, so it has an orthonormal basis, and
with it the tilted disc over the first two coordinates and a cut of its circle.

## Main results

* `CobordismProgram.Oriented.exists_isRoundCut`: cuts of round discs exist.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord

noncomputable section

namespace CobordismProgram.Oriented

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The fibres of a plane bundle have orthonormal bases. -/
theorem nonempty_orthonormalBasis_fibre (x : X) :
    Nonempty (OrthonormalBasis (Fin 2) ℝ (E x)) := by
  let e := (trivializationAt (EuclideanSpace ℝ (Fin 2)) E x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  have : FiniteDimensional ℝ (E x) := e.toLinearEquiv.symm.finiteDimensional
  have h : Module.finrank ℝ (E x) = 2 := by simp [e.toLinearEquiv.finrank_eq]
  exact ⟨(stdOrthonormalBasis ℝ (E x)).reindex (finCongr h)⟩

/-- **Cuts of round discs exist** over a nonempty base. -/
theorem exists_isRoundCut [Nonempty X] : ∃ k T, IsCircleCut E k T :=
  let ⟨e⟩ := nonempty_orthonormalBasis_fibre E (Classical.arbitrary X)
  ⟨modelDisc _ e, modelCut _ e, modelCut_comp _ e, modelCut_hemispheres _ e⟩

end CobordismProgram.Oriented

end
