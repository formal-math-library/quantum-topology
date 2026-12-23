/-
The contributions of perturbative Chern-Simons theory are not all zero.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Amplitude
import Canon.Lemmas.StatementNotions.AxelrodSinger.AnomalyConstant
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FramingValue
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuaternionConstants

/-!
# A contribution of perturbative Chern–Simons theory that is not zero

Around an acyclic flat connection over a quotient of the three-sphere the contribution of order one
changes with the metric, as the gravitational Chern–Simons integral does.  So it is not zero for one
of the metrics.

## Main statements

* `Checks.LoopContribution.exists_ne`: two metrics with different contributions.
* `Checks.LoopContribution.exists_ne_zero`: a contribution that is not zero.
-/

open Gauge StatementNotions.Berger StatementNotions.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace Checks.LoopContribution

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- **The contribution of order one depends on the metric**: over a rational homology sphere there
are an acyclic flat connection and two metrics with different contributions. -/
theorem exists_ne :
    ∃ (X : FramedFlatBundle (𝓡 3) S3)
      (g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (r r' : ℝ),
      Manifold3.IsRationalHomologySphere (𝓡 3) X.manifold.carrier ∧
      IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation bilin 1 r ∧
      IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g'
        X.manifold.orientation bilin 1 r' ∧ r ≠ r' := by
  obtain ⟨X, hM, hX, g, g', s, s', hs, hs', hne⟩ :=
    exists_homologySphere_isGravitationalChernSimons_ne
  have : ConnectedSpace X.manifold.carrier := hM.2.2.2.2.1
  obtain ⟨b, hb, hsum⟩ := exists_basis_sum_structureConstant
  choose r hr using fun g => (existsUnique_isLoopContribution X bilin_props hX g le_rfl).exists
  refine ⟨X, g, g', r g, r g', hM, hr g, hr g', fun h => hne ?_⟩
  have h1 := loopContribution_one_sub hb X (hr g) (hr g') hs hs'
  rw [hsum, h, sub_self] at h1
  linarith

/-- **A contribution that is not zero.** -/
theorem exists_ne_zero :
    ∃ (X : FramedFlatBundle (𝓡 3) S3)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (r : ℝ),
      IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation bilin 1 r ∧ r ≠ 0 := by
  obtain ⟨X, g, g', r, r', -, hr, hr', h⟩ := exists_ne
  by_cases h0 : r = 0
  · exact ⟨X, g', r', hr', fun h' => h (h0.trans h'.symm)⟩
  · exact ⟨X, g, r, hr, h0⟩

end Checks.LoopContribution
