/-
The real blow-up of a power of a manifold along its diagonal exists.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Diagonal
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Existence
import Canon.Lemmas.Manifold.BoundarylessImmersion

/-!
# Real blow-ups of diagonals

The diagonal of a power of a Hausdorff manifold without boundary is a closed submanifold, so the
real blow-up along it exists.

## Main results

* `Manifold.isSmoothEmbedding_diagonal`: the diagonal is a submanifold.
* `Manifold.RealBlowUp.nonempty_diagonal`: the real blow-up along it.
-/

open Set Module ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff

noncomputable section

universe uE uM uS

namespace Manifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type uM}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {S : Type uS} [Fintype S]

omit [FiniteDimensional ℝ E] in
/-- A power of a model without boundary has no boundary. -/
theorem boundaryless_pi : (ModelWithCorners.pi fun _ : S => I).Boundaryless :=
  ⟨(range_piMap _).trans (by simp [I.range_eq_univ])⟩

/-- **The diagonal of a power of a manifold is a submanifold.** -/
theorem isSmoothEmbedding_diagonal [Nonempty S] :
    IsSmoothEmbedding I (ModelWithCorners.pi fun _ : S => I) ∞ fun (p : M) (_ : S) => p := by
  have := boundaryless_pi (I := I) (S := S)
  obtain ⟨i⟩ := ‹Nonempty S›
  have hd : ContMDiff I (ModelWithCorners.pi fun _ : S => I) ∞ fun (p : M) (_ : S) => p :=
    fun _ => contMDiffAt_pi fun _ => contMDiffAt_id
  refine ⟨Boundaryless.isImmersion_of_injective_mfderiv (by simp) hd fun p => ?_, ?_⟩
  · have h1 := (((contMDiff_pi_apply (fun _ : S => I) i).mdifferentiable (n := ∞) (by simp)
      fun _ => p).hasMFDerivAt.comp p (hd.mdifferentiable (by simp) p).hasMFDerivAt)
    exact Function.LeftInverse.injective fun x => congrArg
      (fun L : TangentSpace I p →L[ℝ] TangentSpace I p => L x) (h1.mfderiv.symm.trans mfderiv_id)
  · exact .of_leftInverse (f := fun x : S → M => x i) (fun _ => rfl) (continuous_apply i)
      hd.continuous

/-- **The real blow-up of a power of a manifold along its diagonal exists.** -/
theorem RealBlowUp.nonempty_diagonal [T2Space M] [Nonempty S] {k : ℕ}
    (hk : Fintype.card S * finrank ℝ E = finrank ℝ E + (k + 1)) :
    Nonempty (RealBlowUp.{max uE uM uS} (ModelWithCorners.pi fun _ : S => I) (polarModel I k) I
      fun (p : M) (_ : S) => p) := by
  have := boundaryless_pi (I := I) (S := S)
  refine nonempty_of_isSmoothEmbedding isSmoothEmbedding_diagonal ?_ ?_
  · exact (Function.LeftInverse.isClosedEmbedding (f := fun x : S → M => x (Classical.arbitrary S))
      (fun _ => rfl) (continuous_apply _) (continuous_pi fun _ => continuous_id)).isClosed_range
  · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hk]

end Manifold

end
