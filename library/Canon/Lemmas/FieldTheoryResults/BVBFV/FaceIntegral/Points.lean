/-
Points that come together, and products of forms at a face.
-/
import Canon.Lemmas.Supplements.BVBFV.RelativePositions
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingPair
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseValue
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.FaceIntegral.Limit

/-!
# Points that come together

## Main results

* `FieldTheoryResults.BVBFV.eventually_hasMFDerivAt_collapsingPoints`: points near an interior point move with
  the derivative of the chart there.
* `FieldTheoryResults.BVBFV.wedgeAt_append_of_forall`: a product of two forms on vectors that the second one
  does not see, followed by others.
-/

open Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements

/-- A product of two forms on vectors that the second one does not see, followed by others. -/
theorem wedgeAt_append_of_forall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q : ℕ}
    (α : V [⋀^Fin p]→L[ℝ] ℝ) (β : V [⋀^Fin q]→L[ℝ] ℝ) (v : Fin p → V) (w : Fin q → V)
    (hβ : ∀ k (z : Fin q → V) i, z i = v k → β z = 0) :
    Manifold.wedgeAt α β (Fin.append v w) = α v * β w := by
  obtain ⟨α', hα, h⟩ : ∃ α' : V [⋀^Fin (0 + p)]→L[ℝ] ℝ,
      (∀ z, α' z = α (z ∘ Fin.cast (Nat.zero_add p).symm)) ∧
      Manifold.wedgeAt β α' (Fin.append w v ∘ Fin.cast (Nat.add_assoc q 0 p).symm) =
        Manifold.wedgeAt β α (Fin.append w v) := by
    have key : ∀ {p' : ℕ} (h : p' = p), ∃ α' : V [⋀^Fin p']→L[ℝ] ℝ,
        (∀ z, α' z = α (z ∘ Fin.cast h.symm)) ∧ Manifold.wedgeAt β α'
          (Fin.append w v ∘ Fin.cast (congrArg (q + ·) h)) =
            Manifold.wedgeAt β α (Fin.append w v) := by
      rintro _ rfl
      exact ⟨α, fun _ => rfl, rfl⟩
    exact key (Nat.zero_add p)
  rw [Manifold.WedgeAlgebra.wedgeAt_comm]
  refine (congrArg (_ • ·) (QuantisationTheory.BVBFV.apply_append_swap
    (Manifold.wedgeAt β α) w v)).trans ?_
  rw [← h]
  refine (congrArg (fun r : ℝ => (-1 : ℝ) ^ (p * q) • ((-1 : ℝ) ^ (q * p) * r))
    (wedgeAt_append_frame (q := 0) β α' w v hβ)).trans ?_
  rw [wedgeAt_degree_zero_right, frameContraction_apply, hα, smul_eq_mul, ← mul_assoc, mul_comm q p,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_comm]
  refine congrArg (α · * _) (funext fun i => ?_)
  rw [Function.comp_apply, show Fin.cast (Nat.zero_add p).symm i = Fin.natAdd 0 i from
    Fin.ext (by simp), Fin.append_right]

variable {n j : ℕ} {P : PolarisedManifold n} {x : P.M}

/-- Points near an interior point move with the derivative of the chart there. -/
theorem eventually_hasMFDerivAt_collapsingPoints (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (u : RelativePositions n j) (a : Fin (j + 2)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasMFDerivAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j) (𝓡∂ (n + 1))
      (fun z => collapsingPoints x t z a) (0, u)
      ((tangentCoordChange (𝓡∂ (n + 1)) x (collapsingPoints x t (0, u) a)
        (collapsingPoints x t (0, u) a)).comp (ContinuousLinearMap.fst ℝ _ _ +
          t • (relativePoint a).comp (ContinuousLinearMap.snd ℝ _ _))) := by
  have hnhds : (extChartAt (𝓡∂ (n + 1)) x).target ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x) :=
    mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 hx)
  let L := fun t : ℝ => ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (RelativePositions n j) + t • (relativePoint a).comp (ContinuousLinearMap.snd ℝ _ _)
  let g := fun (t : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j) =>
    extChartAt (𝓡∂ (n + 1)) x x + L t z
  have hg : ∀ t z, HasFDerivAt (g t) (L t) z := fun t z => (L t).hasFDerivAt.const_add _
  have ht : Tendsto (fun t => g t (0, u)) (𝓝 0) (𝓝 (extChartAt (𝓡∂ (n + 1)) x x)) :=
    (by fun_prop : Continuous fun t => g t (0, u)).tendsto' 0 _ (by simp [g, L])
  filter_upwards [ht.eventually (interior_mem_nhds.2 hnhds)] with t h
  have h1 := mfderiv_eq_of_eventuallyEq (I := 𝓡∂ (n + 1)) (x₀ := x)
    (f := fun z => collapsingPoints x t z a) (hg t (0, u)).differentiableAt
    ((hg t _).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 h))
    (Eventually.of_forall fun z => by simp [collapsingPoints, g, L, add_assoc])
  rw [(hg t _).fderiv] at h1
  exact h1.2 ▸ h1.1.hasMFDerivAt

end FieldTheoryResults.BVBFV
