/-
Gauge fixings with constant coefficients on `ℝⁿ`.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Adjoint
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.BallField

/-!
# Flat gauge fixings

A gauge fixing of a classical theory on `ℝⁿ` is flat here when the differential and the gauge fixing
operator are of first order with constant coefficients and their commutator is the Laplacian
`-∑ ∂_i²`.  The potentials over balls then commute with both operators, with their transposes and
with the coevaluation.

## Main definitions and results

* `BVTheory.GaugeFixing.IsFlat`: flat gauge fixings.
* `BVTheory.GaugeFixing.IsFlat.laplacian_ballPotential`: the potentials invert the Laplacian up to
  the means.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ}

/-- Potentials commute with linear maps of the values. -/
theorem clm_ballPotential {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {u : Rn n → V} (hu : Continuous u)
    (r : ℝ) (L : V →L[ℝ] W) :
    ballPotential r (fun x => L (u x)) = fun x => L (ballPotential r u x) := by
  rw [ballPotential, superpose_clm isCompact_cylinder continuous_cylinderWeight
    (contDiff_cylinderTranslate r).continuous hu]
  simp [ballPotential, funext_iff]

/-- Potentials commute with operators of first order with constant coefficients. -/
theorem ballPotential_firstOrder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {u : Rn n → V} (hu : ContDiff ℝ ∞ u) (r : ℝ) (L : Fin n → V →L[ℝ] V) :
    ballPotential r (firstOrder L (.id ℝ V) u) = firstOrder L (.id ℝ V) (ballPotential r u) := by
  have e : firstOrder L (.id ℝ V) u = ∑ i, fun x => L i (partialDeriv i u x) := by
    funext x
    rw [firstOrder_apply _ _ hu, Finset.sum_apply]
    rfl
  have hc : ∀ i, Continuous (partialDeriv i u) := fun i => (contDiff_partialDeriv hu i).continuous
  have hLc : ∀ i, Continuous fun x => L i (partialDeriv i u x) := fun i =>
    (L i).continuous.comp (hc i)
  funext x
  rw [e, ballPotential_sum r _ fun i _ => hLc i,
    firstOrder_apply _ _ (contDiff_ballPotential hu r), Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_ballPotential (hc i), partialDeriv_ballPotential hu]
  rfl

/-- A map that commutes with an operator and is its own transpose commutes with the transpose of
the operator. -/
theorem IsTransposePair.comm_right {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsSmoothPositiveDensity n μ)
    {B : FieldBundle n M} {A A' N : FieldOp B} (hA : IsTransposePair μ A A')
    (hN : IsTransposePair μ N N)
    (h : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin B.size → ℝ) ∞ u → A (N u) = N (A u))
    {v : M → Fin B.size → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin B.size → ℝ) ∞ v) :
    A' (N v) = N (A' v) := by
  refine eq_of_forall_test_integral_eq hμ (hA.right.contMDiff_apply (hN.left.contMDiff_apply hv))
    (hN.left.contMDiff_apply (hA.right.contMDiff_apply hv)) fun u hu huc => ?_
  obtain ⟨C, hC, hout⟩ := hA.left.exists_output _ huc
  obtain ⟨C', hC', hout'⟩ := hN.left.exists_output _ huc
  rw [← hA.exists_integral_eq huc u _ hu subset_rfl (hN.left.contMDiff_apply hv),
    ← hN.exists_integral_eq huc u _ hu subset_rfl (hA.right.contMDiff_apply hv),
    ← hN.exists_integral_eq hC _ v (hA.left.contMDiff_apply hu) ?_ hv, ← h u hu,
    ← hA.exists_integral_eq hC' _ v (hN.left.contMDiff_apply hu) ?_ hv]
  · exact closure_minimal (fun y hy => by_contra fun hn => hy (hout' u hu subset_rfl y hn))
      hC'.isClosed
  · exact closure_minimal (fun y hy => by_contra fun hn => hy (hout u hu subset_rfl y hn))
      hC.isClosed

/-- A gauge fixing on `ℝⁿ` is **flat** when the differential and the gauge fixing operator are of
first order with constant coefficients and the Laplacian is `-∑ ∂_i²`. -/
structure GaugeFixing.IsFlat {T : ClassicalTheory n (Rn n)} (G : GaugeFixing T) : Prop where
  density_eq : T.density = volume
  proj_eq : ∀ x, T.bundle.proj x = 1
  coevaluation_eq : ∀ x, T.coevaluation x = T.coevaluation 0
  exists_differential_eq : ∃ L : Fin n → (Fin T.bundle.size → ℝ) →L[ℝ] Fin T.bundle.size → ℝ,
    ∀ u, ContDiff ℝ ∞ u → T.differential u = firstOrder L (.id ℝ _) u
  exists_op_eq : ∃ L : Fin n → (Fin T.bundle.size → ℝ) →L[ℝ] Fin T.bundle.size → ℝ,
    ∀ u, ContDiff ℝ ∞ u → G.op u = firstOrder L (.id ℝ _) u
  laplacian_eq : ∀ u, ContDiff ℝ ∞ u → G.laplacian u = -∑ i, partialDeriv i (partialDeriv i u)

namespace GaugeFixing.IsFlat

variable {T : ClassicalTheory n (Rn n)} {G : GaugeFixing T} (h : G.IsFlat) (r : ℝ)
  {u : Rn n → Fin T.bundle.size → ℝ}
include h

/-- The potentials are their own transposes. -/
theorem isTransposePair_ballPotential : IsTransposePair T.density
    (ballPotential r : FieldOp T.bundle) (ballPotential r : FieldOp T.bundle) :=
  h.density_eq ▸ BVTheory.isTransposePair_ballPotential h.proj_eq r

/-- The potentials commute with the differential. -/
theorem differential_ballPotential (hu : ContDiff ℝ ∞ u) :
    T.differential (ballPotential r u) = ballPotential r (T.differential u) := by
  obtain ⟨L, hL⟩ := h.exists_differential_eq
  rw [hL u hu, hL _ (contDiff_ballPotential hu r), ballPotential_firstOrder hu]

/-- The potentials commute with the gauge fixing operator. -/
theorem op_ballPotential (hu : ContDiff ℝ ∞ u) :
    G.op (ballPotential r u) = ballPotential r (G.op u) := by
  obtain ⟨L, hL⟩ := h.exists_op_eq
  rw [hL u hu, hL _ (contDiff_ballPotential hu r), ballPotential_firstOrder hu]

/-- The coevaluation as a linear map of the values. -/
theorem coevaluationMap_eq (u : Rn n → Fin T.bundle.size → ℝ) : coevaluationMap T u =
    fun x => (T.coevaluation 0).mulVecLin.toContinuousLinearMap (u x) := by
  funext x a
  simp [coevaluationMap, Matrix.mulVec, dotProduct, h.coevaluation_eq x]

/-- The potentials commute with the coevaluation. -/
theorem coevaluationMap_ballPotential (hu : ContDiff ℝ ∞ u) :
    coevaluationMap T (ballPotential r u) = ballPotential r (coevaluationMap T u) := by
  rw [h.coevaluationMap_eq, h.coevaluationMap_eq, clm_ballPotential hu.continuous]

/-- **The potentials invert the Laplacian up to the means.** -/
theorem laplacian_ballPotential (hu : ContDiff ℝ ∞ u) :
    G.laplacian (ballPotential r u) = u - ballMean r u := by
  rw [h.laplacian_eq _ (contDiff_ballPotential hu r), BVTheory.laplacian_ballPotential hu, neg_sub]

end GaugeFixing.IsFlat

end BVTheory
