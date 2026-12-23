/-
Coordinates of a fibred three-manifold at a crossing of the shadows of two curves.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.BandPerturbation
import Canon.Lemmas.Skein.CoverTube

/-!
# Coordinates at a crossing

Let `ψ` be a fibre chart of a map `p : M → F` over the base chart `e`, and let `a`, `b` be two
smooth curves in `M` which at the parameter `0` pass through two points of the image of `ψ` on
the same fibre of `p`.  Suppose that the determinant, in the chart `e`, of the velocities at `0`
of the shadows of `a` and `b` and the difference of the heights of `a 0` and `b 0` in `ψ` are
both positive or both negative.  The result, `Skein.Fibred.IsFibreChart.exists_vertexChart`,
gives a smooth map `Ψ : ℝ³ → M` which sends vertical lines into fibres of `p`, preserves
orientation at the points of the third axis, and near the origin sends the line `(τ, 0, 1)` to
the curve `a` and the line `(0, τ, 0)` to the curve `b`.

These are the coordinates which the definition of a framed link of a marked diagram asks for at
every vertex; the hypothesis on the signs says that the upper branch passes over the lower one
as the marked corner prescribes.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein.Fibred

open Reidemeister Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

namespace IsFibreChart

/-- **Coordinates at a crossing.**  Let `a` and `b` be smooth curves in `M` which at the
parameter `0` pass through points of the image of the fibre chart `ψ` on the same fibre of `p`,
and suppose that the determinant of the velocities at `0` of their shadows read in the base
chart and the difference of the heights of `a 0` and `b 0` in `ψ` have the same sign.  Then
there is a smooth map `Ψ : ℝ³ → M` which sends vertical lines into fibres of `p`, preserves
orientation at the points of the third axis, and near the origin sends the line `(τ, 0, 1)` to
`a τ` and the line `(0, τ, 0)` to `b τ`. -/
theorem exists_vertexChart (h : IsFibreChart o p e ψ) {a b : ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ) I ∞ a) (hb : ContMDiff 𝓘(ℝ, ℝ) I ∞ b)
    (ha0 : a 0 ∈ range ψ) (hb0 : b 0 ∈ range ψ) (hab : p (a 0) = p (b 0))
    (hd : 0 < planeDet (deriv (fun τ => e (p (a τ))) 0) (deriv (fun τ => e (p (b τ))) 0) *
      (chartHeight ψ (a 0) - chartHeight ψ (b 0))) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ ∧
      (∀ q, p (Ψ q) = p (Ψ !₂[q 0, q 1, 0])) ∧
      (∀ z, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[0, 0, z]) ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), Ψ !₂[τ, 0, 1] = a τ ∧ Ψ !₂[0, τ, 0] = b τ := by
  -- a cut-off of the parameters of the two curves
  have hopen : IsOpen {τ : ℝ | a τ ∈ range ψ ∧ b τ ∈ range ψ} :=
    (h.isOpen_range.preimage ha.continuous).inter (h.isOpen_range.preimage hb.continuous)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 ⟨ha0, hb0⟩
  obtain ⟨κ, hκsm, hκlt, hκid⟩ := Skein.exists_contDiff_retract_ball (P := ℝ) hδ
  have hκmem : ∀ x, a (κ x) ∈ range ψ ∧ b (κ x) ∈ range ψ := fun x =>
    hball (by rw [Metric.mem_ball, dist_zero_right]; exact hκlt x)
  have hκ0 : κ 0 = 0 := hκid 0 (by rw [norm_zero]; positivity)
  have hκnear : ∀ᶠ τ in 𝓝 (0 : ℝ), κ τ = τ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 3)] with τ hτ
    exact hκid τ (by simpa [Metric.mem_closedBall, dist_zero_right] using hτ)
  -- the two curves read in the fibre chart
  set A : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => fibreInv ψ (a (κ x)) with hA
  set B : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => fibreInv ψ (b (κ x)) with hB
  have hAsm : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun x =>
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fibreInv ψ) (f := fun x => a (κ x)) x
      (h.contMDiffAt_fibreInv (hκmem x).1) ((ha.comp hκsm.contMDiff) x))
  have hBsm : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.2 fun x =>
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fibreInv ψ) (f := fun x => b (κ x)) x
      (h.contMDiffAt_fibreInv (hκmem x).2) ((hb.comp hκsm.contMDiff) x))
  have hA0 : A 0 = fibreInv ψ (a 0) := by simp only [hA, hκ0]
  have hB0 : B 0 = fibreInv ψ (b 0) := by simp only [hB, hκ0]
  have hψA : ∀ x, ψ (A x) = a (κ x) := fun x => h.apply_fibreInv (hκmem x).1
  have hψB : ∀ x, ψ (B x) = b (κ x) := fun x => h.apply_fibreInv (hκmem x).2
  -- the two points over the crossing differ by a vertical vector
  set Δ : ℝ := chartHeight ψ (a 0) - chartHeight ψ (b 0) with hΔ
  have hshadow : shadowL (A 0) = shadowL (B 0) := by
    rw [hA0, hB0, ← h.chart_proj_fibreInv ha0, ← h.chart_proj_fibreInv hb0, hab]
  have hheight : A 0 2 - B 0 2 = Δ := by
    rw [hΔ, h.chartHeight_eq ha0, h.chartHeight_eq hb0, hA0, hB0]
  have hAB : A 0 = B 0 + heightLift Δ := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hshadow
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hshadow
    simp only [shadowL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk] at h0 h1
    ext i
    fin_cases i
    · simpa [heightLift, ContinuousLinearMap.toSpanSingleton_apply] using h0
    · simpa [heightLift, ContinuousLinearMap.toSpanSingleton_apply] using h1
    · simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply, ← hheight]
  -- the coordinates in the fibre chart
  set Ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => A (q 0) + B (q 1) - B 0 + heightLift (Δ * (q 2 - 1)) with hΩ
  have hcoord : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hΩsm : ContDiff ℝ ∞ Ω :=
    (((hAsm.comp (hcoord 0)).add (hBsm.comp (hcoord 1))).sub contDiff_const).add
      (heightLift.contDiff.comp (contDiff_const.mul ((hcoord 2).sub contDiff_const)))
  have hΩ1 : ∀ τ : ℝ, Ω !₂[τ, 0, 1] = A τ := fun τ => by
    simp [hΩ]
  have hΩ0 : ∀ τ : ℝ, Ω !₂[0, τ, 0] = B τ := fun τ => by
    have e1 : Ω !₂[0, τ, 0] = A 0 + B τ - B 0 + heightLift (Δ * (0 - 1)) := rfl
    rw [e1, hAB, zero_sub, mul_neg, mul_one, map_neg]
    abel
  refine ⟨fun q => ψ (Ω q), h.contMDiff.comp (contMDiff_iff_contDiff.2 hΩsm), fun q => ?_,
    fun z => ?_, ?_⟩
  · rw [h.proj, h.proj]
    simp [hΩ, heightLift, ContinuousLinearMap.toSpanSingleton_apply]
  · -- orientation along the third axis
    set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, z] with hq₀
    have hAd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => A (q 0))
        ((fderiv ℝ A 0).comp (EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q₀ := by
      have h1 : HasFDerivAt A (fderiv ℝ A 0) ((EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀) := by
        have : (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀ = 0 := by
          simp [hq₀]
        rw [this]
        exact ((hAsm.differentiable (by simp)) 0).hasFDerivAt
      exact h1.comp q₀ (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have hBd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => B (q 1))
        ((fderiv ℝ B 0).comp (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q₀ := by
      have h1 : HasFDerivAt B (fderiv ℝ B 0) ((EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀) := by
        have : (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀ = 0 := by
          simp [hq₀]
        rw [this]
        exact ((hBsm.differentiable (by simp)) 0).hasFDerivAt
      exact h1.comp q₀ (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have hzd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => Δ * (q 2 - 1))
        (Δ • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q₀ :=
      (((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := q₀)).sub_const 1).const_mul Δ
    have hhd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => heightLift (Δ * (q 2 - 1)))
        (heightLift.comp (Δ • (EuclideanSpace.proj (2 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) q₀ :=
      heightLift.hasFDerivAt.comp q₀ hzd
    have hΩd : HasFDerivAt Ω
        ((fderiv ℝ A 0).comp (EuclideanSpace.proj (0 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          (fderiv ℝ B 0).comp (EuclideanSpace.proj (1 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          heightLift.comp (Δ • (EuclideanSpace.proj (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) q₀ :=
      ((hAd.add hBd).sub_const (B 0)).add hhd
    set w₀ : EuclideanSpace ℝ (Fin 3) := fderiv ℝ A 0 1 with hw₀
    set w₁ : EuclideanSpace ℝ (Fin 3) := fderiv ℝ B 0 1 with hw₁
    -- the shadows of the two horizontal columns are the velocities of the shadows
    have hs0 : shadowL w₀ = deriv (fun τ => e (p (a τ))) 0 := by
      rw [(h.deriv_chart_shadow (ha 0) ha0).2, hw₀, fderiv_apply_one_eq_deriv]
      congr 1
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [hκnear] with τ hτ
      simp only [hA, hτ]
    have hs1 : shadowL w₁ = deriv (fun τ => e (p (b τ))) 0 := by
      rw [(h.deriv_chart_shadow (hb 0) hb0).2, hw₁, fderiv_apply_one_eq_deriv]
      congr 1
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [hκnear] with τ hτ
      simp only [hB, hτ]
    have hdw : 0 < (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0) * Δ := by
      have e1 : w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0 = planeDet (shadowL w₀) (shadowL w₁) := by
        simp [planeDet, shadowL]
      rw [e1, hs0, hs1]
      exact hd
    have hcols : (fun j => fderiv ℝ Ω q₀ (EuclideanSpace.single j (1 : ℝ))) =
        ![w₀, w₁, heightLift Δ] := by
      rw [hΩd.fderiv]
      funext j
      fin_cases j
      · simp [hw₀]
      · simp [hw₁]
      · simp
        rw [← map_smul, smul_eq_mul, mul_one]
    have hΩpres : (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.euclidean 3) Ω q₀ := by
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hcols,
        Skein.basisFun_det_eq_inner_cross, Knot.inner_eq_three]
      have e0 : heightLift Δ 0 = 0 := by
        simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply]
      have e1 : heightLift Δ 1 = 0 := by
        simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply]
      have e2 : heightLift Δ 2 = Δ := by
        simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply]
      have e3 : (Knot.cross w₀ w₁) 2 = w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0 := by
        simp [Knot.cross]
      rw [e0, e1, e2, e3]
      linarith
    exact Manifold.Orientation.PreservesAt.comp (h.preserves (Ω q₀)) hΩpres
      (h.contMDiff.mdifferentiableAt (by simp))
      ((hΩsm.differentiable (by simp)) q₀).mdifferentiableAt
  · filter_upwards [hκnear] with τ hτ
    constructor
    · show ψ (Ω !₂[τ, 0, 1]) = a τ
      rw [hΩ1, hψA, hτ]
    · show ψ (Ω !₂[0, τ, 0]) = b τ
      rw [hΩ0, hψB, hτ]

end IsFibreChart

end Skein.Fibred
