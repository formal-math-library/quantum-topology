/-
Countably many charts of the space of flow lines.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GenericParameters
import Canon.Lemmas.Analysis.SemilinearFlow.Orders
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedBack
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedFamily
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Charts of the space of flow lines

The circle acts on a semilinear equation.  The values at time zero of the regular flow lines between
hyperbolic points are covered by countably many smooth maps of spaces of finite dimension, whose
values are values of flow lines and whose derivatives are values of variations of flow lines.  The
maps are smooth in all orders.

## Main results

* `SemilinearFlow.IsFlowLine.exists_chart`: a chart near one flow line.
* `SemilinearFlow.exists_countable_charts`: countably many charts.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (countable_of_eigenvalues)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
  (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
  {J : H →L[ℝ] H} (hJ : IsCircleAction b lam J) {R : H →L[ℝ] H} {ρ : ι → ℝ}
  (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
  (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|)) {U V : Set H} (hU : IsOpen U) (hV : IsOpen V)
  {N : ℕ → H → H} (hN : ∀ n, ContDiffOn ℝ ∞ (N n) {x | (R ^ n) x ∈ U})
  (hNR : ∀ n x, (R ^ n) (R x) ∈ U → R (N (n + 1) x) = N n (R x))
  (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N 0 (rotate J θ x) = rotate J θ (N 0 x))
include hfin hJ hR hc hρ hU hV hN hNR hNJ

/-- **A chart** near one regular flow line. -/
theorem IsFlowLine.exists_chart {x x' : H} {y₀ : ℝ →ᵇ H} (hy₀ : IsFlowLine b lam (N 0) x x' y₀)
    (hyU : ∀ t, y₀ t ∈ U) (hyV : y₀ 0 ∈ V) (hx : x ∈ U) (hx' : x' ∈ U)
    (h : IsHyperbolicAt b lam J (N 0) x) (h' : IsHyperbolicAt b lam J (N 0) x')
    (hs : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J (N 0) y₀ f v) :
    ∃ (k : ℕ) (Z : (Fin k → ℝ) → H),
      ((∀ n, ∃ Z' : (Fin k → ℝ) → H, ContDiff ℝ ∞ Z' ∧ ∀ s, (R ^ n) (Z' s) = Z s) ∧
        ∀ s, Z s ∈ V ∧ ∃ x ∈ U, ∃ x' ∈ U, ∃ y, IsFlowLine b lam (N 0) x x' y ∧ (∀ t, y t ∈ U) ∧
          y 0 = Z s) ∧
      ∀ᶠ y : ℝ →ᵇ H in 𝓝 y₀, ∀ x x', IsFlowLine b lam (N 0) x x' y → (∀ t, y t ∈ U) →
        ∃ s, Z s = y 0 ∧ ∀ w, ∃ (v : ℝ → H) (l l' : ℝ), Continuous v ∧
          IsSolution b lam (fun t => -fderiv ℝ (N 0) (y t) (v t)) v ∧
          Tendsto v atBot (𝓝 (l • J x)) ∧ Tendsto v atTop (𝓝 (l' • J x')) ∧
          v 0 = fderiv ℝ Z s w := by
  have hN₀ : ContDiffOn ℝ ∞ (N 0) U := by simpa using hN 0
  obtain ⟨T, hT, δ, hδ, k, Z, hZ₀, hZc, hZs, hcov⟩ :=
    hy₀.exists_turnedFamily hfin hJ hU hN₀ hNJ hyU hx hx' h h' hs
  obtain ⟨r₁, hr₁, hrc⟩ := Metric.eventually_nhds_iff.1 hZc
  obtain ⟨r₂, hr₂, hrs⟩ := Metric.eventually_nhds_iff.1 (hZs.and (hZ₀.eventually (hV.mem_nhds hyV)))
  obtain ⟨r, hr, hrr₁, hrr₂, hrT⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ T :=
    ⟨min r₁ (min r₂ T), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  replace hrs {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ ball 0 r) :=
    hrs (y := s) (lt_of_lt_of_le hs hrr₂)
  -- the ball of parameters as a whole space
  set β : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) := fun s =>
    OpenPartialHomeomorph.univBall 0 r ((EuclideanSpace.equiv (Fin k) ℝ).symm s)
  have hβ : ContDiff ℝ ∞ β :=
    OpenPartialHomeomorph.contDiff_univBall.comp (EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff
  have hβr (s : Fin k → ℝ) : β s ∈ ball 0 r := by
    rw [← OpenPartialHomeomorph.univBall_target 0 hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have hβs {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ ball 0 r) : ∃ s', β s' = s := by
    rw [← OpenPartialHomeomorph.univBall_target 0 hr] at hs
    exact ⟨EuclideanSpace.equiv (Fin k) ℝ ((OpenPartialHomeomorph.univBall 0 r).symm s),
      (congrArg (OpenPartialHomeomorph.univBall 0 r)
        (ContinuousLinearEquiv.symm_apply_apply _ _)).trans (OpenPartialHomeomorph.right_inv _ hs)⟩
  refine ⟨k, fun s => Z (β s) 0, ⟨fun n => ?_, fun s => ?_⟩, ?_⟩
  · have h1 {p : EuclideanSpace ℝ (Fin k) × ℝ} (hp : p ∈ ball 0 r ×ˢ ball 0 r) :
        ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ => Z p.1 p.2) p :=
      hrc (max_lt (lt_of_lt_of_le hp.1 hrr₁) (lt_of_lt_of_le hp.2 hrr₁))
    obtain ⟨z', hz', hRz'⟩ := exists_contDiffOn_order hR hc hρ (N := fun n _ => N n)
      (fun n => (hN n).comp contDiffOn_snd fun p hp => hp) (fun n _ => hNR n)
      (isOpen_ball.prod isOpen_ball) (fun p hp => (h1 hp).contDiffWithinAt)
      (fun p hp => (hrs hp.1).1.2.1 p.2) (fun j p hp => by
        have h2 := (hrs hp.1).1.2.2.1 j p.2
        have h3 : |p.2| < r := by simpa using hp.2
        beta_reduce at h2
        rwa [brake_of_abs_le (h3.le.trans hrT), turnTerm, inner_zero_left, zero_smul,
          add_zero] at h2) n
    exact ⟨fun s => z' (β s, 0), hz'.comp_contDiff (hβ.prodMk contDiff_const) fun s =>
      ⟨hβr s, mem_ball_self hr⟩, fun s => hRz' (β s, 0) ⟨hβr s, mem_ball_self hr⟩⟩
  · obtain ⟨⟨-, hzU, hzs, hzx', hzx, -⟩, hzV⟩ := hrs (hβr s)
    exact ⟨hzV, exists_isFlowLine_of_turned hJ hδ hfin hNJ hx hx' hzU hzs hzx' hzx⟩
  · filter_upwards [hcov _ (ball_mem_nhds 0 hr)] with y hy p p' hyp hyU
    obtain ⟨s, hs, φ, hφ0, hφ, hφd⟩ := hy hyp.isSolution hyU
    obtain ⟨s, rfl⟩ := hβs hs
    obtain ⟨⟨hZd, hzU, hzs, hzx', hzx, hzu⟩, -⟩ := hrs hs
    refine ⟨s, by simp [hφ, hφ0], fun w => ?_⟩
    obtain ⟨v, l, l', hvc, hv, hl, hl', hv0⟩ := exists_variation_of_turned hfin hJ hU hN₀ hNJ hx hx'
      h h' hδ hzU hzx' hzx (hzu (fderiv ℝ β s w)) hyp hyU hφ0 hφ hφd
    have h1 := (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).hasFDerivAt.comp s
      ((hZd.differentiableAt (by simp)).hasFDerivAt.comp s
        (hβ.differentiable (by simp) s).hasFDerivAt)
    exact ⟨v, l, l', hvc, hv, hl, hl', hv0.trans
      (congrArg (fun L : (Fin k → ℝ) →L[ℝ] H => L w) h1.fderiv).symm⟩

/-- **Countably many charts** of the space of flow lines. -/
theorem exists_countable_charts :
    ∃ T : Set (Σ k, (Fin k → ℝ) → H), T.Countable ∧
      (∀ Z ∈ T, (∀ n, ∃ Z' : (Fin Z.1 → ℝ) → H, ContDiff ℝ ∞ Z' ∧ ∀ s, (R ^ n) (Z' s) = Z.2 s) ∧
        ∀ s, Z.2 s ∈ V ∧ ∃ x ∈ U, ∃ x' ∈ U, ∃ y, IsFlowLine b lam (N 0) x x' y ∧ (∀ t, y t ∈ U) ∧
          y 0 = Z.2 s) ∧
      ∀ x ∈ U, ∀ x' ∈ U, ∀ y, IsFlowLine b lam (N 0) x x' y → (∀ t, y t ∈ U) → y 0 ∈ V →
        IsHyperbolicAt b lam J (N 0) x → IsHyperbolicAt b lam J (N 0) x' →
        (∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J (N 0) y f v) →
        ∃ Z ∈ T, ∃ s θ, Z.2 s = rotate J θ (y 0) ∧ ∀ w, ∃ v : ℝ → H, ∃ l l' : ℝ, Continuous v ∧
          IsSolution b lam (fun t => -fderiv ℝ (N 0) (y t) (v t)) v ∧
          Tendsto v atBot (𝓝 (l • J x)) ∧ Tendsto v atTop (𝓝 (l' • J x')) ∧
          rotate J θ (v 0) = fderiv ℝ Z.2 s w := by
  have := countable_of_eigenvalues hfin
  have := separableSpace_of_countable b
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  -- the regular flow lines
  let S : Set (ℝ →ᵇ H) := {y | ∃ x ∈ U, ∃ x' ∈ U, IsFlowLine b lam (N 0) x x' y ∧ (∀ t, y t ∈ U) ∧
    y 0 ∈ V ∧ IsHyperbolicAt b lam J (N 0) x ∧ IsHyperbolicAt b lam J (N 0) x' ∧
      ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J (N 0) y f v}
  have : SecondCountableTopology S := by
    refine (isSeparable_setOf_tendsto.mono ?_).secondCountableTopology
    rintro y ⟨x, _, x', _, h, -⟩
    exact ⟨x, x', h.tendsto_atBot, h.tendsto_atTop⟩
  have h1 (y : S) := y.2
  choose x hx x' hx' hy hyU hyV h h' hs using h1
  choose k Z hZ hcov using fun y : S => (hy y).exists_chart hfin hJ hR hc hρ hU hV hN hNR hNJ
    (hyU y) (hyV y) (hx y) (hx' y) (h y) (h' y) (hs y)
  obtain ⟨C, hC, hCS⟩ := countable_cover_nhds fun y : S =>
    continuousAt_subtype_val.eventually (hcov y)
  refine ⟨(fun y => ⟨k y, Z y⟩) '' C, hC.image _, ?_, fun x hx x' hx' y hy hyU hyV h h' hs => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hZ y
  · obtain ⟨K, -, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    let y₁ : S := ⟨.ofNormedAddCommGroup y hy.continuous M fun t => hM _ (hyK t),
      x, hx, x', hx', hy, hyU, hyV, h, h', hs⟩
    obtain ⟨y₀, hy₀, hy₁⟩ := mem_iUnion₂.1 (hCS ▸ mem_univ y₁)
    obtain ⟨s, hs, hv⟩ := hy₁ x x' hy hyU
    refine ⟨_, mem_image_of_mem _ hy₀, s, 0, ?_⟩
    simp only [rotate_zero, ContinuousLinearMap.id_apply]
    exact ⟨hs, hv⟩

end SemilinearFlow
