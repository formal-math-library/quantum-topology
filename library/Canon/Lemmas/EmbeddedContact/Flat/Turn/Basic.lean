/-
First lemmas: turned frames.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Flat.Linearised.Basic
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Turned frames: first lemmas
-/

open Complex Manifold3 Module Set
open SeibergWitten
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}

/-- The rotation by a unit quaternion. -/
theorem mul_transpose_of_norm_eq_one {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    (.of fun k => imVec (q * imQ (Pi.single k 1) * star q) : Matrix (Fin 3) (Fin 3) ℝ) *
      (.of fun k => imVec (q * imQ (Pi.single k 1) * star q))ᵀ = 1 ∧
    (.of fun k => imVec (q * imQ (Pi.single k 1) * star q) : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
  set N := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 with hN
  have h : N = 1 := by
    rw [hN, ← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imVec, Matrix.mul_apply, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals first | ring1 | linear_combination (N + 1) * h
  · simp [imVec, Matrix.det_fin_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (N ^ 2 + N + 1) * h

end EmbeddedContact.Flat
