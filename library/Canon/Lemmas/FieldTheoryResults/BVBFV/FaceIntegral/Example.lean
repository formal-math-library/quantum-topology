/-
Examples of products with an edge on the interval.
-/
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.FieldTheoryResults.BVBFV.FaceIntegral.Angle

/-!
# Products with an edge on the interval

* `FieldTheoryResults.BVBFV.exists_edgeExample`: forms on one and on two points of the interval, with either
  orientation, whose integrals are not zero.
-/

open Manifold Manifold.IntervalForms
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV BulkFaceExample Supplements QuantisationTheory.BVBFV
open _root_.BVBFV.IntervalModel

/-- The signs of the charts of both intervals. -/
theorem exists_isBoundary_interval {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (o : Orientation (𝓡∂ (0 + 1)) (interval ∅).M) (o' : Orientation (𝓡 0) (interval ∅).N)
      (h : o'.IsBoundary (interval ∅).incl o), integral (𝓡∂ (0 + 1)) o dt = s ∧
      ∀ x, (𝓡∂ (0 + 1)).IsInteriorPoint x → chartSign (orientedInterval h) x = s := by
  have h1 : ∀ x, (𝓡∂ (0 + 1)).IsInteriorPoint x → chartSign (interval ∅) x = 1 := fun x hx =>
    IntervalPropagator.chartSign_eq_one hx
  rcases hs with rfl | rfl
  · exact ⟨_, _, (interval ∅).isBoundary, integral_dt, h1⟩
  · refine ⟨_, _, (interval ∅).isBoundary.reverse, (integral_orientation_neg _ _).trans
      (congrArg Neg.neg integral_dt), fun x hx => Eq.trans ?_ (congrArg Neg.neg (h1 x hx))⟩
    let b := (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0 + 1)).symm)
    have hb : (fun i => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (0 + 1)))) = ⇑b := by
      funext i
      simp [b]
    exact ((congrArg _ hb).trans (frameSign_neg_basis _ b)).trans
      (congrArg (fun v => -frameSign ((interval ∅).orientation.toFun x) v) hb.symm)

/-- **Forms on one and on two points** of an interval with charts of either sign, with integrals
other than zero. -/
theorem exists_edgeExample {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (P : PolarisedManifold 0) (η : P.PairForm 0), IsSmoothOnTwoPoints P η ∧
      (∀ x, (𝓡∂ (0 + 1)).IsInteriorPoint x → IsNormalisedAt η x) ∧
      (∀ x, (𝓡∂ (0 + 1)).IsInteriorPoint x → chartSign P x = s) ∧
      (∃ ψ : (Fin (0 + 1) → P.M) → (Fin 0 → P.N) →
        ConfigurationVector 0 (0 + 1) 0 [⋀^Fin ((0 + 1) * (0 + 1) + 0 * 0)]→L[ℝ] ℝ,
        (configurationIntegral P.orientation P.boundaryOrientation fun x y w => (ψ x y w : ℂ)) ≠
          0) ∧
      ∃ ψ : (Fin (1 + 1) → P.M) → (Fin 0 → P.N) →
        ConfigurationVector 0 (1 + 1) 0 [⋀^Fin ((1 + 1) * (0 + 1) + 0 * 0)]→L[ℝ] ℝ,
        (configurationIntegral P.orientation P.boundaryOrientation fun x y w => (ψ x y w : ℂ)) ≠
          0 := by
  obtain ⟨o, o', h, hI, hc⟩ := exists_isBoundary_interval hs
  obtain ⟨W⟩ := nonempty_residualSpace (orientedInterval h)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨_, _, W.smooth_propagator, W.propagator_sphere, hc, ⟨fun x _ => pointDt x 0, ?_⟩,
    fun x _ => (Manifold.wedgeAt (pointDt x 0) (pointDt x 1) :
      ConfigurationVector 0 (1 + 1) 0 [⋀^Fin (1 + 1)]→L[ℝ] ℝ), ?_⟩
  · refine ne_of_eq_of_ne (configurationIntegral_dt h) ?_
    rw [hI]
    exact_mod_cast hs0
  · refine ne_of_eq_of_ne (configurationIntegral_dt_dt h) ?_
    rw [hI]
    exact_mod_cast mul_ne_zero TwoVertexThree.pairSign_ne_zero (pow_ne_zero 2 hs0)

end FieldTheoryResults.BVBFV
