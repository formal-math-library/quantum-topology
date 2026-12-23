/-
What the defining properties of a propagator say to the theory of kernels on the boundary.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.ResidualKernel
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Propagators as kernels

* `BVBFV.IsSmoothOnTwoPoints.contDiffWithinAt`: smoothness at pairs of distinct points.
* `BVBFV.IsSmoothOnTwoPoints.exists_continuousOn_extension`: the extension to the blown-up
  diagonal at an interior point, in the coordinates `(p, r, w) ↦ (p, p + r w)`.
* `BVBFV.IsPropagator.pullback_snd_eq_zero`, `BVBFV.IsPropagator.pullback_fst_eq_zero`: the
  boundary conditions as vanishing pull-backs.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- Smoothness on the two-point space gives smoothness at pairs of distinct points. -/
theorem IsSmoothOnTwoPoints.contDiffWithinAt {q : ℕ} {η : P.PairForm q}
    (h : IsSmoothOnTwoPoints P η) (z : P.M × P.M) (hz : z.1 ≠ z.2) :
    ContDiffWithinAt ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z) :=
  contDiffWithinAt_of_forall_contDiffOn h.1 z hz

/-- Near an interior point a form smooth on the two-point space extends continuously to the
blown-up diagonal in the coordinates `(p, r, w) ↦ (p, p + r w)`. -/
theorem IsSmoothOnTwoPoints.exists_continuousOn_extension {q : ℕ} {η : P.PairForm q}
    (h : IsSmoothOnTwoPoints P η) {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ δ > 0, closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ⊆
        interior (extChartAt (𝓡∂ (n + 1)) x).target ∧
      ∃ F : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) →
          (EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)))
            [⋀^Fin q]→L[ℝ] ℝ,
        ContinuousOn F {c | c.1 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ∧
          c.1 + c.2.1 • c.2.2 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ∧
          0 ≤ c.2.1 ∧ c.2.2 ≠ 0} ∧
        ∀ c, c.1 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ →
          c.1 + c.2.1 • c.2.2 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ →
          0 < c.2.1 → c.2.2 ≠ 0 →
          F c = (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) η
            (c.1, c.1 + c.2.1 • c.2.2)).compContinuousLinearMap
              (fderiv ℝ (fun c : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ×
                EuclideanSpace ℝ (Fin (n + 1)) => (c.1, c.1 + c.2.1 • c.2.2)) c) := by
  set e := extChartAt (𝓡∂ (n + 1)) x
  have hnhds : interior e.target ∈ 𝓝 (e x) :=
    isOpen_interior.mem_nhds ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hx)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  obtain ⟨G, hG, hGη⟩ := h.2 x
  have hpos : ∀ p ∈ closedBall (e x) δ, 0 < p 0 := fun p hp => by
    have := interior_mono (extChartAt_target_subset_range x) (hball hp)
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at this
  -- the affine map into the coordinates of the definition, boundary point zero and scale one
  set L : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      NearbyPair n :=
    (0 : _ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod ((0 : _ →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ _))
  set A : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) → NearbyPair n :=
    fun c => (0, 1, c)
  have hA : ∀ c, HasFDerivAt A L c := fun c =>
    (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) c).prodMk
      ((hasFDerivAt_const (1 : ℝ) c).prodMk (hasFDerivAt_id c))
  have hzero : (WithLp.toLp 2 (Fin.cons 0 fun i => (0 : EuclideanSpace ℝ (Fin n)) i) :
      EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hcomp : (fun c : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      (c.1, c.1 + c.2.1 • c.2.2)) = nearbyPairMap ∘ A := by
    funext c
    simp only [Function.comp_apply, nearbyPairMap, A]
    rw [hzero, zero_add, zero_add, one_smul, one_smul]
  have hdom : ∀ c : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)),
      c.1 ∈ closedBall (e x) δ → c.1 + c.2.1 • c.2.2 ∈ closedBall (e x) δ → 0 ≤ c.2.1 →
      c.2.2 ≠ 0 → A c ∈ nearbyPairDomain P x := fun c h1 h2 h3 h4 => by
    have hc := congrFun hcomp c
    refine ⟨zero_le_one, h3, h4, (hpos _ h1).le, (hpos _ h2).le, Or.inl (hpos _ h1), ?_, ?_⟩
    · rw [show nearbyPairMap (A c) = (c.1, c.1 + c.2.1 • c.2.2) from hc.symm]
      exact interior_subset (hball h1)
    · rw [show nearbyPairMap (A c) = (c.1, c.1 + c.2.1 • c.2.2) from hc.symm]
      exact interior_subset (hball h2)
  have hpull : Continuous fun T : NearbyPair n [⋀^Fin q]→L[ℝ] ℝ =>
      T.compContinuousLinearMap L :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM L).continuous
  refine ⟨δ, hδ, hball, fun c => (G (A c)).compContinuousLinearMap L,
    hpull.comp_continuousOn (hG.continuousOn.comp (by fun_prop)
      fun c hc => hdom c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2), fun c h1 h2 h3 h4 => ?_⟩
  have hh : Differentiable ℝ fun c : NearbyPair n =>
      (WithLp.toLp 2 (Fin.cons 0 fun i => c.1 i) : EuclideanSpace ℝ (Fin (n + 1))) := by
    refine differentiable_euclidean.2 fun i => Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp; fun_prop
  have hd : DifferentiableAt ℝ (nearbyPairMap (n := n)) (A c) := by
    unfold nearbyPairMap
    fun_prop
  show (G (A c)).compContinuousLinearMap L = _
  rw [hGη _ (hdom c h1 h2 h3.le h4) zero_lt_one h3, hcomp, fderiv_comp c hd (hA c).differentiableAt,
    (hA c).fderiv, ← show nearbyPairMap (A c) = (c.1, c.1 + c.2.1 • c.2.2) from
      (congrFun hcomp c).symm]
  rfl

section Vanishing

variable {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
  {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η : P.PairForm n}

/-- The boundary condition in the second point, as a vanishing pull-back. -/
theorem IsPropagator.pullback_snd_eq_zero (h : IsPropagator P repA repB η) (x : P.M) {y : P.N}
    (hy : y ∈ P.bPart) (hxy : x ≠ P.incl y) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) η (x, y) = 0 := by
  ext v
  rw [pullback_apply, mfderiv_prodMap mdifferentiableAt_id
    (P.smooth_incl.mdifferentiableAt (by simp))]
  rw [mfderiv_id]
  exact h.2.2.1 y hy x hxy (fun i => (v i).2) fun i => (v i).1

/-- The boundary condition in the first point, as a vanishing pull-back. -/
theorem IsPropagator.pullback_fst_eq_zero (h : IsPropagator P repA repB η) {z : P.N}
    (hz : z ∈ P.aPart) (x : P.M) (hzx : P.incl z ≠ x) :
    pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) η (z, x) = 0 := by
  ext v
  rw [pullback_apply, mfderiv_prodMap (P.smooth_incl.mdifferentiableAt (by simp))
    mdifferentiableAt_id]
  rw [mfderiv_id]
  exact h.2.1 z hz x hzx (fun i => (v i).1) fun i => (v i).2

end Vanishing

end BVBFV
