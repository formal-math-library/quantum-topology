/-
Propagators with the listed properties of the source.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.OffDiagonal.Change

/-!
# Propagators off the diagonal

The source asks of a propagator that it is smooth at pairs of distinct points, not that it extends
smoothly over the diagonal, and its Hodge propagator need not do so.  In abelian BF theory this
makes no difference: such a propagator has the same integrals on the boundary, and so the same
state, as one that extends.

## Main definitions

* `BVBFV.IsPropagatorOffDiagonal`: the properties that the source lists.

## Main results

* `BVBFV.GaugeFixing.isPropagatorOffDiagonal`: the propagator of a gauge fixing has them.
* `BVBFV.IsPropagatorOffDiagonal.exists_gaugeFixing`: **no further states.**
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Sphere

variable {n : ℕ} {P : PolarisedManifold n}

/-- The integrals over small spheres of a difference. -/
theorem tendsto_integral_spherePair_sub_offDiagonal {η η' : P.PairForm n}
    (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
        (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z))
    (hη' : ∀ z : P.M × P.M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η')
        (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z)) {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) {L : ℝ}
    (h : Tendsto (fun r => chartSign P y * integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η)) (𝓝[>] 0) (𝓝 L))
    (h' : Tendsto (fun r => chartSign P y * integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η')) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => chartSign P y * integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) (η - η')))
      (𝓝[>] 0) (𝓝 0) := by
  have h2 := h.sub h'
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy] with r hr
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set g := spherePair P y r
  have hs : ∀ {η : P.PairForm n}, (∀ z : P.M × P.M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB II z η) (range II) (extChartAt II z z)) →
        IsSmoothForm (𝓡 n) (pullback (𝓡 n) II g η) := fun hη =>
    isSmoothForm_of_forall_contDiffWithinAt fun u =>
      contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun u' => hr.1 u')
        (hη _ (hr.2 u))
  have hd : ∀ u, pullback (𝓡 n) II g η u = pullback (𝓡 n) II g (η - η') u +
      pullback (𝓡 n) II g η' u := fun u => by
    ext w
    simp [pullback_apply]
  have hB : IsSmoothForm (𝓡 n) (pullback (𝓡 n) II g (η - η')) := by
    have := (hs hη).sub (hs hη')
    convert this using 1
    funext u
    rw [Pi.sub_apply, hd u, add_sub_cancel_right]
  have hadd := integral_add_of_continuousInCharts (I := 𝓡 n) (sphereOrientation n)
    hB.continuousInCharts (hs hη').continuousInCharts finrank_euclideanSpace_fin.symm
  rw [show pullback (𝓡 n) II g η = fun u => pullback (𝓡 n) II g (η - η') u +
    pullback (𝓡 n) II g η' u from funext hd, hadd]
  ring

end Sphere

/-- The form `η` has the **properties that the source lists for the propagator** of abelian BF
theory on `M`, for representatives `repA` and `repB`:

* it is smooth at the pairs of distinct points;
* it restricts to zero where the first point is on `∂₁M` or the second is on `∂₂M`;
* its differential is the sum of products of representatives of dual bases;
* its integral over a small sphere is `1` if the first point varies and `(-1) ^ d` if the second
  does, in the limit.

See more: cmr-perturbative-quantum-gauge p.37
See more: cmr-perturbative-quantum-gauge p.39 -/
structure IsPropagatorOffDiagonal {n : ℕ} (P : PolarisedManifold n)
    (repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p)
    (repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p) (η : P.PairForm n) : Prop where
  /-- It is smooth off the diagonal. -/
  smooth : ∀ z : P.M × P.M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
    (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η) (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z)
  /-- The condition in the first point. -/
  fst : ∀ z ∈ P.aPart, ∀ x, P.incl z ≠ x → pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl id) η (z, x) = 0
  /-- The condition in the second point. -/
  snd : ∀ x, ∀ y ∈ P.bPart, x ≠ P.incl y → pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P.incl) η (x, y) = 0
  /-- The differential. -/
  differential : ∃ (r : Fin (n + 2) → ℕ)
    (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
    (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))),
    (∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0) ∧
      ∀ z : P.M × P.M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z =
        crossForm (fun p i => repA _ (eA p i)) (fun p i => repB _ (eB p i)) z
  /-- The spheres of first points. -/
  sphere : ∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y → Tendsto (fun r => chartSign P y *
    integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (spherePair P y r) η)) (𝓝[>] 0) (𝓝 1)
  /-- The spheres of second points. -/
  sphere' : ∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y → Tendsto (fun r => chartSign P y *
    integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (spherePair P y r) (transposeForm η))) (𝓝[>] 0) (𝓝 ((-1) ^ (n + 1)))

/-- The propagator of a gauge fixing has these properties. -/
theorem GaugeFixing.isPropagatorOffDiagonal {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) :
    IsPropagatorOffDiagonal P G.repA G.repB G.propagator where
  smooth := G.isPropagator.1.contDiffWithinAt
  fst _ hz x hx := G.isPropagator.pullback_fst_eq_zero hz x hx
  snd x _ hy hx := G.isPropagator.pullback_snd_eq_zero x hy hx
  differential := G.isPropagator.exists_bases
  sphere := G.isPropagator.2.2.2.2
  sphere' y hy := by
    have h := tendsto_integral_spherePair_transposeForm G.isPropagator.1 hy
      (G.isPropagator.2.2.2.2 y hy)
    rwa [mul_one] at h

section Difference

variable {n : ℕ} {P : PolarisedManifold n} {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
  {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η η' : P.PairForm n}

/-- The transpose is smooth off the diagonal. -/
theorem IsPropagatorOffDiagonal.smooth_transposeForm (h : IsPropagatorOffDiagonal P repA repB η)
    (z : P.M × P.M) (hz : z.1 ≠ z.2) : ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z (transposeForm η))
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z) :=
  contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z' => contMDiff_swap z')
    (h.smooth z.swap hz.symm)

/-- It is a smooth form on the pairs of distinct points. -/
theorem IsPropagatorOffDiagonal.mem_smoothFormsOn (h : IsPropagatorOffDiagonal P repA repB η) :
    η ∈ smoothFormsOn (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) unrestricted
      {q : P.M × P.M | q.1 ≠ q.2} n :=
  fun q hq => ⟨h.smooth q hq, trivial⟩

/-- Two such propagators for the same representatives differ by a closed kernel. -/
theorem IsPropagatorOffDiagonal.isClosedKernel_sub (hA : ∀ p x, P.classA p (repA p x) = x)
    (hB : ∀ p x, P.classB p (repB p x) = x) (h : IsPropagatorOffDiagonal P repA repB η)
    (h' : IsPropagatorOffDiagonal P repA repB η') : IsClosedKernel P (η - η') where
  smooth z hz := (Submodule.sub_mem _ h.mem_smoothFormsOn h'.mem_smoothFormsOn z hz).1
  closed z hz := by
    obtain ⟨r, eA, eB, hd, hdη⟩ := h.differential
    obtain ⟨r', eA', eB', hd', hdη'⟩ := h'.differential
    refine (extDeriv_sub_apply h.mem_smoothFormsOn h'.mem_smoothFormsOn hz).trans ?_
    rw [hdη z hz, hdη' z hz, crossForm_eq_of_dual hA hB eA eB hd eA' eB' hd', sub_self]
  fst z hz x hx := by
    rw [Manifold.pullback_sub, Pi.sub_apply, h.fst z hz x hx, h'.fst z hz x hx, sub_zero]
  snd x y hy hx := by
    rw [Manifold.pullback_sub, Pi.sub_apply, h.snd x y hy hx, h'.snd x y hy hx, sub_zero]
  sphere y hy := tendsto_integral_spherePair_sub_offDiagonal h.smooth h'.smooth hy
    (h.sphere y hy) (h'.sphere y hy)
  sphere' y hy := by
    rw [transposeForm_sub]
    exact tendsto_integral_spherePair_sub_offDiagonal h.smooth_transposeForm
      h'.smooth_transposeForm hy (h.sphere' y hy) (h'.sphere' y hy)

end Difference

/-- **A propagator that need not extend over the diagonal gives no new state** of abelian BF theory:
a gauge fixing with the same representatives has the same integrals `∫ π₁*𝔹 ∧ η ∧ π₂*𝔸` over
`∂₂M × ∂₁M`, and the effective action depends on the propagator through these integrals alone. -/
theorem IsPropagatorOffDiagonal.exists_gaugeFixing {m : ℕ} {Q : PolarisedManifold (m + 1)}
    {repA : ∀ p, Q.cohomologyA p →ₗ[ℝ] Q.closedA p} {repB : ∀ p, Q.cohomologyB p →ₗ[ℝ] Q.closedB p}
    (hA : ∀ p x, Q.classA p (repA p x) = x) (hB : ∀ p x, Q.classB p (repB p x) = x)
    {η : Q.PairForm (m + 1)} (h : IsPropagatorOffDiagonal Q repA repB η) :
    ∃ G : GaugeFixing Q, G.repA = repA ∧ G.repB = repB ∧
      ∀ {p q : ℕ} (β : formsOn Q Q.bPart p) (α : formsOn Q Q.aPart q),
        boundaryKernelIntegral G.propagator β.1 α.1 = boundaryKernelIntegral η β.1 α.1 := by
  obtain ⟨G, rfl, rfl⟩ := exists_gaugeFixing_repA_repB hA hB
  obtain ⟨G', hA', hB', hG'⟩ := G.exists_boundaryPart_eq_add
    (h.isClosedKernel_sub hA hB G.isPropagatorOffDiagonal)
  have e : boundaryPart G'.propagator = boundaryPart η := by
    rw [hG', ← boundaryPart_add, add_sub_cancel]
  refine ⟨G', hA', hB', fun β α => ?_⟩
  rw [boundaryKernelIntegral_eq_boundaryPart _ (formsOn_bPart_apply β) α.2.2,
    boundaryKernelIntegral_eq_boundaryPart _ (formsOn_bPart_apply β) α.2.2, e]

end BVBFV
