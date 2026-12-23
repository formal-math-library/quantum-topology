/-
Charts of the space of flow lines, as families of whole lines.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.Analysis.SemilinearFlow.ForcedCurves
import Canon.Lemmas.Analysis.SemilinearFlow.Orders
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedKernel
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedNeighbours

/-!
# Charts by families of flow lines

The circle acts on a semilinear equation.  The solutions near a regular flow line between hyperbolic
points form a family, up to rotations, which is smooth in the parameters and the time in all orders.
Its derivatives are the bounded solutions of the linearised equation, up to motions along the
circles.

## Main result

* `SemilinearFlow.IsFlowLine.exists_lineChart`: **families of flow lines**.
-/

open Filter Function Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth IsSolution)
open FurtherProofs.InstantonKnot (IsEigenvalueAt)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- **Primitives in time** are smooth in the parameter and the time. -/
theorem contDiff_timePrimitive.{v} {E V : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E × ℝ → V}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun p : E × ℝ => ∫ t in (0 : ℝ)..p.2, f (p.1, t) := by
  have h1 := ParametricInterval.contDiffOn_integral (a := 0) (b := 1) isOpen_univ
    (f := fun q : (E × ℝ) × ℝ => q.1.2 • f (q.1.1, q.1.2 * q.2)) (by fun_prop)
  refine contDiffOn_univ.1 (h1.congr fun p _ => ?_)
  simpa using (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun s => f (p.1, s)) p.2).symm

/-- A ball as the image of a space. -/
private theorem exists_ballMap (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ β : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k), ContDiff ℝ ∞ β ∧ β 0 = 0 ∧
      (∀ s, β s ∈ ball 0 r) ∧ (∀ s, Bijective (fderiv ℝ β s)) ∧ ∀ W ∈ 𝓝 0, β '' W ∈ 𝓝 0 := by
  set L := (EuclideanSpace.equiv (Fin k) ℝ).symm
  set B := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin k)) r
  have hB : ContDiff ℝ ∞ B := OpenPartialHomeomorph.contDiff_univBall
  have hB0 : B 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 r
  have hBr (s) : B s ∈ ball 0 r := by
    rw [← OpenPartialHomeomorph.univBall_target 0 hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  refine ⟨fun s => B (L s), hB.comp L.contDiff, by simp [hB0], fun s => hBr _, fun s => ?_,
    fun W hW => ?_⟩
  · have h1 : HasFDerivAt (fun s => B (L s)) (fderiv ℝ B (L s) ∘L (L : _ →L[ℝ] _)) s :=
      (hB.differentiable (by simp) _).hasFDerivAt.comp s L.hasFDerivAt
    rw [h1.fderiv]
    have h2 : Injective (fderiv ℝ B (L s)) := by
      have h3 := ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
        (isOpen_ball.mem_nhds (hBr (L s)))).differentiableAt (by simp)
      have h4 := (h3.hasFDerivAt.comp (L s) (hB.differentiable (by simp) _).hasFDerivAt).unique
        ((hasFDerivAt_id (L s)).congr_of_eventuallyEq
          (.of_forall fun s => B.left_inv (by simp [B])))
      exact LeftInverse.injective (g := fderiv ℝ B.symm (B (L s))) fun v =>
        congrArg (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) => L v) h4
    exact (show Bijective (fderiv ℝ B (L s)) from
      ⟨h2, LinearMap.injective_iff_surjective.1 h2⟩).comp L.bijective
  · have h1 : L '' W ∈ 𝓝 0 := by
      have h2 := L.toHomeomorph.isOpenMap.image_mem_nhds hW
      rwa [show L.toHomeomorph 0 = 0 from map_zero L] at h2
    have h2 := B.image_mem_nhds (x := 0) (by simp [B]) h1
    rwa [hB0, image_image] at h2

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H}

/-- The derivative of a rotated family. -/
theorem IsCircleAction.hasFDerivAt_rotate (hJ : IsCircleAction b lam J) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : E → ℝ} {θ' : E →L[ℝ] ℝ} {z : E → H}
    {z' : E →L[ℝ] H} {s : E} (hθ : HasFDerivAt θ θ' s) (hz : HasFDerivAt z z' s) :
    HasFDerivAt (fun s => rotate J (θ s) (z s))
      (rotate J (θ s) ∘L z' + θ'.smulRight (J (rotate J (θ s) (z s)))) s := by
  have h1 := ((hz.add (hθ.sin.smul (J.hasFDerivAt.comp s hz))).add
    ((hθ.cos.const_sub 1).smul ((J ∘L J).hasFDerivAt.comp s hz)))
  refine (h1.congr_of_eventuallyEq (.of_forall fun s => rotate_apply _ _)).congr_fderiv ?_
  ext v
  simp [rotate_apply, hJ.apply_apply_apply]
  module

variable [CompleteSpace H]

/-- **Smooth families of turned flow lines** near a regular flow line `y`. -/
private theorem IsFlowLine.exists_turnedChart
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hJ : IsCircleAction b lam J)
    {U : Set H} (hU : IsOpen U) {N : H → H} (hN : ContDiffOn ℝ ∞ N U)
    (hUJ : ∀ x ∈ U, J x ≠ 0) {x x' : H} {y : ℝ →ᵇ H} (hy : IsFlowLine b lam N x x' y)
    (hyj : ∀ j, IsBddSmooth j y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    (h : IsHyperbolicAt b lam J N x) (h' : IsHyperbolicAt b lam J N x')
    (hs : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J N y f v) {r : ℝ} (hr : 0 < r) :
    ∃ a > 0, ∃ (k : ℕ) (Z : (Fin k → ℝ) → ℝ →ᵇ H), Z 0 = y ∧
      (ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => Z p.1 p.2) ∧
      (∀ s, IsSolution b lam (fun t => -turnTerm J N (J (y t)) (Z s t)) (Z s) ∧
        (∀ t, Z s t ∈ U ∧ a ≤ ⟪J (y t), J (Z s t)⟫ ∧ ‖Z s t - y t‖ ≤ r ∧ |⟪J (y t), Z s t⟫| ≤ r) ∧
        (∀ v, ∃ u : ℝ →ᵇ H, IsSolution b lam
          (fun t => -turnDeriv J N (J (y t)) (Z s t) (u t)) u ∧
            ∀ t, fderiv ℝ (fun s => Z s t) s v = u t) ∧
        ∀ u : ℝ →ᵇ H, IsSolution b lam (fun t => -turnDeriv J N (J (y t)) (Z s t) (u t)) u →
          ∃! v, ∀ t, fderiv ℝ (fun s => Z s t) s v = u t) ∧
      ∀ W ∈ 𝓝 (0 : Fin k → ℝ), ∀ᶠ z : ℝ →ᵇ H in 𝓝 y,
        IsSolution b lam (fun t => -turnTerm J N (J (y t)) (z t)) z → ∃ s ∈ W, Z s = z := by
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  -- the equation which turns its solutions
  set f : H × H → H := fun p => turnTerm J N (J p.1) p.2
  have hO : IsOpen (univ ×ˢ U : Set (H × H)) := isOpen_univ.prod hU
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ U) := by
    refine (hN.comp contDiffOn_snd fun p hp => hp.2).add (ContDiff.contDiffOn ?_)
    exact ((J.contDiff.comp contDiff_fst).inner ℝ contDiff_snd).smul (J.contDiff.comp contDiff_snd)
  have hfd {e z : H} (hz : z ∈ U) (u : H) :
      fderiv ℝ f (e, z) (0, u) = turnDeriv J N (J e) z u := by
    rw [fderiv_pair (f := fun e => turnTerm J N (J e)) ((hf.contDiffAt
      (hO.mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simp)), map_zero, zero_add,
      (hasFDerivAt_turnTerm _ ((hN.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds hz))).fderiv]
  have hL {z : H} (hz : z ∈ U) := hJ.continuousAt_linearTerm hU hN hz
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := linearTerm J N)
    fun z hz => (hL (hKU hz)).continuousWithinAt
  obtain ⟨k, Z, P, hZ₀, hP, hZP, hZs⟩ := exists_family hfin hO hf hyj (z₀ := y) (by
      simpa [f, turnTerm, hJ.inner_self] using hy.isSolution) hy.tendsto_atBot hy.tendsto_atTop
    (hK.prod hK) (fun p hp => ⟨mem_univ _, hKU hp.2⟩) (fun t => ⟨hyK t, hyK t⟩)
    (B := .ofNormedAddCommGroup (fun t => linearTerm J N (y t))
      (continuous_iff_continuousAt.2 fun t => (hL (hyU t)).comp y.continuous.continuousAt) C
        fun t => hC _ (hyK t))
    (fun t u => by rw [hfd (hyU t), hJ.turnDeriv_self]; rfl)
    ((hL hx).tendsto.comp hy.tendsto_atBot) ((hL hx').tendsto.comp hy.tendsto_atTop) h.2.2 h'.2.2 hs
  -- the members near `y`
  obtain ⟨a, ha, hKa⟩ := exists_le_norm_apply hK fun x hx => hUJ x (hKU hx)
  have hnear : ∀ᶠ z : ℝ →ᵇ H in 𝓝 y, ∀ t, z t ∈ U ∧ a ^ 2 / 2 ≤ ⟪J (y t), J (z t)⟫ ∧
      ‖z t - y t‖ ≤ r ∧ |⟪J (y t), z t⟫| ≤ r := by
    set M := ‖J‖ * ‖y‖ with hM
    have hM0 : 0 ≤ M := by positivity
    have hJy (t : ℝ) : ‖J (y t)‖ ≤ M := J.le_opNorm_of_le (y.norm_coe_le_norm t)
    filter_upwards [eventually_superpose_apply hU hN hK hKU hyK, closedBall_mem_nhds y
      (ε := min r (min (r / (M + 1)) (a ^ 2 / 2 / (M * ‖J‖ + 1)))) (by positivity)] with z hzU hz t
    have h1 : ‖z t - y t‖ ≤ min r (min (r / (M + 1)) (a ^ 2 / 2 / (M * ‖J‖ + 1))) := by
      rw [← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist t).trans hz
    have h2 := (le_div_iff₀ (by positivity)).1
      (h1.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 := (le_div_iff₀ (by positivity)).1
      (h1.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h4 := norm_nonneg (z t - y t)
    refine ⟨(hzU t).1, ?_, h1.trans (min_le_left _ _), ?_⟩
    · have h5 : ⟪J (y t), J (z t)⟫ = ‖J (y t)‖ ^ 2 + ⟪J (y t), J (z t - y t)⟫ := by
        rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq]
        ring
      have h6 := neg_le_of_abs_le ((abs_real_inner_le_norm (J (y t)) (J (z t - y t))).trans
        (mul_le_mul (hJy t) (J.le_opNorm _) (norm_nonneg _) hM0))
      have h7 := pow_le_pow_left₀ ha.le (hKa _ (hyK t)) 2
      rw [h5]
      nlinarith
    · have h5 : ⟪J (y t), z t⟫ = ⟪J (y t), z t - y t⟫ := by
        rw [inner_sub_right, hJ.inner_self, sub_zero]
      rw [h5]
      have h6 := (abs_real_inner_le_norm (J (y t)) (z t - y t)).trans
        (mul_le_mul_of_nonneg_right (hJy t) h4)
      nlinarith
  have hZ : Tendsto Z (𝓝 0) (𝓝 y) := hZ₀ ▸ hZs.self_of_nhds.2.1.continuousAt
  obtain ⟨δ, hδ, hZδ⟩ := Metric.eventually_nhds_iff_ball.1 (hZs.and (hZ.eventually hnear))
  obtain ⟨β, hβ, hβ0, hβδ, hβb, hβW⟩ := exists_ballMap k hδ
  have hd (s : Fin k → ℝ) (v) (t : ℝ) : fderiv ℝ (fun s => Z (β s) t) s v =
      fderiv ℝ Z (β s) (fderiv ℝ β s v) t := by
    have h1 := (BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp s
      (((hZδ _ (hβδ s)).1.2.1.differentiableAt (by simp)).hasFDerivAt.comp s
        (hβ.differentiable (by simp) s).hasFDerivAt)
    exact congrArg (fun L : (Fin k → ℝ) →L[ℝ] H => L v) h1.fderiv
  refine ⟨a ^ 2 / 2, by positivity, k, fun s => Z (β s), (congrArg Z hβ0).trans hZ₀, ?_,
    fun s => ?_, fun W hW => ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun p => ((hZδ _ (hβδ p.1)).1.2.2.1 p.2).comp
      (f := fun p : (Fin k → ℝ) × ℝ => (β p.1, p.2)) p (by fun_prop)
  · obtain ⟨⟨h1, h2, -, h3, h4⟩, h5⟩ := hZδ _ (hβδ s)
    simp only [hfd (h5 _).1] at h3 h4
    refine ⟨h1, h5, fun v => ⟨_, h3 (fderiv ℝ β s v), hd s v⟩, fun u hu => ?_⟩
    obtain ⟨v, hv, hvu⟩ := h4 u hu
    obtain ⟨v, rfl⟩ := (hβb s).2 v
    refine ⟨v, fun t => by rw [hd, hv], fun v' hv' =>
      (hβb s).1 (hvu _ (DFunLike.ext _ _ fun t => ?_))⟩
    rw [← hd, hv']
  · filter_upwards [hZP, hP.eventually (hβW W hW)] with z hz ⟨s, hs, hsz⟩ h
    exact ⟨s, hs, by rw [hsz, hz h]⟩

/-- **Smooth families of flow lines** near a regular flow line `y`: they contain the solutions near
`y` up to rotations, and their derivatives are the bounded solutions of the linearised equation, up
to motions along the circles. -/
theorem IsFlowLine.exists_lineChart (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hJ : IsCircleAction b lam J) {R : H →L[ℝ] H} {ρ : ι → ℝ}
    (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|)) {U : Set H} (hU : IsOpen U) {N : ℕ → H → H}
    (hN : ∀ n, ContDiffOn ℝ ∞ (N n) {x | (R ^ n) x ∈ U})
    (hNR : ∀ n x, (R ^ n) (R x) ∈ U → R (N (n + 1) x) = N n (R x))
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N 0 (rotate J θ x) = rotate J θ (N 0 x))
    (hUJ : ∀ x ∈ U, J x ≠ 0) {x x' : H} {y : ℝ →ᵇ H} (hy : IsFlowLine b lam (N 0) x x' y)
    (hyj : ∀ j, IsBddSmooth j y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    (h : IsHyperbolicAt b lam J (N 0) x) (h' : IsHyperbolicAt b lam J (N 0) x')
    (hs : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J (N 0) y f v) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (Y : (Fin k → ℝ) → ℝ →ᵇ H), Y 0 = y ∧
      (∀ n, ∃ Y' : (Fin k → ℝ) × ℝ → H, ContDiff ℝ ∞ Y' ∧ ∀ s t, (R ^ n) (Y' (s, t)) = Y s t) ∧
      (∀ s, IsSolution b lam (fun t => -N 0 (Y s t)) (Y s) ∧ (∀ t, Y s t ∈ U) ∧
        (∃ α : ℝ → ℝ, (∀ t t', |α t - α t'| ≤ r * |t - t'|) ∧
          ∀ t, ‖rotate J (α t) (Y s t) - y t‖ ≤ r) ∧
        (∀ v, ∃ (w : ℝ →ᵇ H) (τ : ℝ → ℝ), IsLinearSolution b lam J (N 0) (Y s) (fun _ => 0) w ∧
          ∀ t, fderiv ℝ (fun s => Y s t) s v = w t + τ t • J (Y s t)) ∧
        ∀ w : ℝ →ᵇ H, IsLinearSolution b lam J (N 0) (Y s) (fun _ => 0) w →
          ∃! v, ∃ τ : ℝ → ℝ, ∀ t, fderiv ℝ (fun s => Y s t) s v = w t + τ t • J (Y s t)) ∧
      ∀ W ∈ 𝓝 (0 : Fin k → ℝ), ∃ r > 0, ∀ z : ℝ →ᵇ H, IsSolution b lam (fun t => -N 0 (z t)) z →
        (∀ t, ∃ α, ‖rotate J α (z t) - y t‖ ≤ r) → ∃ s ∈ W, ∃ θ, ∀ t, Y s t = rotate J θ (z t) := by
  have hN₀ : ContDiffOn ℝ ∞ (N 0) U := by simpa using hN 0
  obtain ⟨a, ha, k, Z, hZ₀, hZ, hZs, hZW⟩ :=
    hy.exists_turnedChart hfin hJ hU hN₀ hUJ hyj hyU hx hx' h h' hs hr
  -- the angles which turn the members back
  set e : ℝ →ᵇ H := J.compLeftContinuousBounded ℝ y
  have hyc : ContDiff ℝ ∞ y := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => Z 0 t :=
      hZ.comp (f := fun t : ℝ => ((0 : Fin k → ℝ), t)) (by fun_prop)
    rwa [hZ₀] at h1
  set g : (Fin k → ℝ) × ℝ → ℝ := fun p => ⟪J (y p.2), Z p.1 p.2⟫
  have hg : ContDiff ℝ ∞ g := (J.contDiff.comp (hyc.comp contDiff_snd)).inner ℝ hZ
  set θ : (Fin k → ℝ) × ℝ → ℝ := fun p => ∫ t in (0 : ℝ)..p.2, g (p.1, t)
  have hθ : ContDiff ℝ ∞ θ := contDiff_timePrimitive hg
  have hgc (s : Fin k → ℝ) : Continuous fun t => g (s, t) := hg.continuous.comp (by fun_prop)
  have hθd (s : Fin k → ℝ) (t : ℝ) : HasDerivAt (fun t => θ (s, t)) ⟪e t, Z s t⟫ t :=
    ((hgc s).integral_hasStrictDerivAt 0 t).hasDerivAt
  choose Y hY using fun s => hJ.exists_rotatePath
    (hθ.continuous.comp (f := fun t => (s, t)) (by fun_prop)) (Z s)
  simp only [Function.comp_apply] at hY
  have hYs (s : Fin k → ℝ) : IsSolution b lam (fun t => -N 0 (Y s t)) (Y s) := by
    have h1 := hJ.isSolution_unturn hfin hNJ (e := e) (hZs s).1 (fun t => ((hZs s).2.1 t).1) (hθd s)
    simpa only [← hY] using h1
  have hYU (s : Fin k → ℝ) (t : ℝ) : Y s t ∈ U := by
    rw [hY]
    exact (hNJ _ _ ((hZs s).2.1 t).1).1
  have hYc : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => Y p.1 p.2 := by
    simp only [hY, rotate_apply]
    fun_prop
  -- the derivatives
  have hYd (s v : Fin k → ℝ) (t : ℝ) : fderiv ℝ (fun s => Y s t) s v =
      rotate J (θ (s, t)) (fderiv ℝ (fun s => Z s t) s v) +
        fderiv ℝ (fun s => θ (s, t)) s v • J (Y s t) := by
    simp only [hY]
    have h1 : Differentiable ℝ fun s => θ (s, t) :=
      (hθ.comp (f := fun s => (s, t)) (by fun_prop)).differentiable (by simp)
    have h2 : Differentiable ℝ fun s => Z s t :=
      (hZ.comp (f := fun s => (s, t)) (by fun_prop)).differentiable (by simp)
    rw [(hJ.hasFDerivAt_rotate (h1 s).hasFDerivAt (h2 s).hasFDerivAt).fderiv]
    rfl
  have hYθ (s : Fin k → ℝ) : Y s = fun t => rotate J (θ (s, t)) (Z s t) := funext (hY s)
  refine ⟨k, Y, DFunLike.ext _ _ fun t => ?_, fun n => ?_, fun s => ⟨hYs s, hYU s,
    ⟨fun t => -θ (s, t), fun t t' => ?_, fun t => ?_⟩, fun v => ?_, fun w hw => ?_⟩, fun W hW => ?_⟩
  · have h1 : θ (0, t) = 0 := by simp [θ, g, hZ₀, hJ.inner_self]
    rw [hY, h1, rotate_zero, hZ₀]
    rfl
  · obtain ⟨Y', hY', hRY'⟩ := exists_contDiffOn_order hR hc hρ (N := fun n _ => N n)
      (fun n => (hN n).comp contDiffOn_snd fun p hp => hp) (fun n _ => hNR n) isOpen_univ
      (z := fun p => Y p.1 p.2) hYc.contDiffOn (fun p _ => hYU p.1 p.2)
      (fun j p _ => hYs p.1 j p.2) n
    exact ⟨Y', contDiffOn_univ.1 hY', fun s t => hRY' (s, t) (mem_univ _)⟩
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t') (b := t)
      (f := fun t => g (s, t)) fun t _ => ((hZs s).2.1 t).2.2.2
    have h2 : -θ (s, t) - -θ (s, t') = -∫ t in t'..t, g (s, t) := by
      rw [← intervalIntegral.integral_interval_sub_left ((hgc s).intervalIntegrable 0 t)
        ((hgc s).intervalIntegrable 0 t')]
      ring
    rw [h2, abs_neg]
    exact h1
  · rw [hY, hJ.rotate_neg_rotate]
    exact ((hZs s).2.1 t).2.2.1
  · obtain ⟨u, hu, hvu⟩ := (hZs s).2.2.1 v
    obtain ⟨w, τ, hw, hτ⟩ := hJ.exists_isLinearSolution_of_turned hfin hU hN₀ hNJ (e := e) (hZs s).1
      (fun t => ((hZs s).2.1 t).1) (hθd s) ha (fun t => ((hZs s).2.1 t).2.1) hu
    refine ⟨w, fun t => τ t + fderiv ℝ (fun s => θ (s, t)) s v, by rwa [hYθ], fun t => ?_⟩
    rw [hYd, hvu, hτ, ← hY]
    module
  · rw [hYθ] at hw
    obtain ⟨u, ⟨hu, τ, hτ⟩, huu⟩ := hJ.existsUnique_turned hfin hU hN₀ hNJ (e := e) (hZs s).1
      (fun t => ((hZs s).2.1 t).1) (hθd s) ha (fun t => ((hZs s).2.1 t).2.1) hw
    obtain ⟨v, hv, hvu⟩ := (hZs s).2.2.2 u hu
    refine ⟨v, ⟨fun t => τ t + fderiv ℝ (fun s => θ (s, t)) s v, fun t => ?_⟩, ?_⟩
    · rw [hYd, hv, hτ, ← hY]
      module
    · rintro v' ⟨τ', hτ'⟩
      obtain ⟨u', hu', hvu'⟩ := (hZs s).2.2.1 v'
      refine hvu v' fun t => ?_
      rw [hvu', huu u' ⟨hu', fun t => τ' t - fderiv ℝ (fun s => θ (s, t)) s v', fun t => ?_⟩]
      have h1 := hτ' t
      rw [hYd, hvu'] at h1
      rw [eq_sub_of_add_eq h1, ← hY]
      module
  · obtain ⟨r', hr', h1⟩ := hy.exists_turned_mem hfin hJ hU hN₀.continuousOn hUJ hNJ hyU hx hx'
      (hZW W hW)
    refine ⟨r', hr', fun z hz hzy => ?_⟩
    obtain ⟨hzU, y₁, hy₁, φ, hφ⟩ := h1 z hz hzy
    have h2 := hJ.isSolution_turn hfin hNJ (e := e) hz hzU (θ := φ) fun t => by
      rw [← (hφ t).1]
      exact (hφ t).2
    simp only [← (hφ _).1] at h2
    obtain ⟨s, hs, rfl⟩ := hy₁ h2
    have h3 (t : ℝ) : HasDerivAt (fun t => θ (s, t) + φ t) 0 t :=
      ((hθd s t).add (hφ t).2).congr_deriv (add_neg_cancel _)
    refine ⟨s, hs, θ (s, 0) + φ 0, fun t => ?_⟩
    rw [hY, (hφ t).1, hJ.rotate_rotate, is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt)
      (fun t => (h3 t).deriv) t 0]

end SemilinearFlow
