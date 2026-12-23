/-
The velocity fields of a family of critical connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutPieces
import Canon.InstantonFloer.Closed.Proofs.Casson.PrimitiveFields
import Canon.InstantonFloer.Closed.Proofs.Casson.SideVelocity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# Velocity fields

For a smooth family of connections, a path of parameters and directions moving continuously,
minus the derivatives of the family in the directions are global forms, linear in the direction
and continuous in parameter and point together.  Where the connections on the lines in the
directions solve the perturbed flatness equation of one perturbation, the Hessian kills them; on
a side with the free tuple as parameter their periods on the free loops are everything.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_velocityFields`: the fields.
* `FarTopology.InstantonClosed.Casson.formHessian_velocity_eq_zero`: they solve the linearised
  equation.
* `FarTopology.InstantonClosed.Casson.period_velocity_line`: periods at an agreeing connection.
* `FarTopology.InstantonClosed.Casson.velocity_unitaryMatrix_eq`: the velocity of a curve of
  values.
* `FarTopology.InstantonClosed.Casson.exists_period_eq`: they take all periods.
-/

open Set Filter Topology Matrix InstantonFloer.Closed Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {W₀ : Set W}

/-- The derivative in the parameter of a smooth family of functions is continuous in the
parameter and the point together. -/
theorem continuousOn_fderiv_parameter (hW₀ : IsOpen W₀) {F : W × M → ℍ[ℝ]}
    (hF : ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ F (W₀ ×ˢ univ)) :
    ContinuousOn (fun p : W × M => fderiv ℝ (fun w => F (w, p.2)) p.1) (W₀ ×ˢ univ) := by
  rintro ⟨w₀, x₀⟩ ⟨hw₀, -⟩
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
  set G : W × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun p => F (p.1, φ.symm p.2)
  have hop : IsOpen (W₀ ×ˢ φ.target) := hW₀.prod φ.open_target
  have hG : ContDiffOn ℝ ∞ G (W₀ ×ˢ φ.target) := by
    have h : ContMDiffOn (𝓘(ℝ, W).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, ℍ[ℝ]) ∞ G
        (W₀ ×ˢ φ.target) :=
      hF.comp (contMDiffOn_fst.prodMk
        ((contMDiffOn_chart_symm (x := x₀)).comp contMDiffOn_snd fun p hp => hp.2))
        fun p hp => ⟨hp.1, trivial⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  have hval : ∀ p ∈ W₀ ×ˢ φ.source, fderiv ℝ (fun w => F (w, p.2)) p.1 =
      (fderiv ℝ G (p.1, φ p.2)).comp (ContinuousLinearMap.inl ℝ W _) := by
    rintro ⟨w, x⟩ ⟨hw, hx⟩
    have hd := ((hG.contDiffAt (hop.mem_nhds ⟨hw, φ.map_source hx⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp w
      ((hasFDerivAt_id (𝕜 := ℝ) w).prodMk (hasFDerivAt_const (φ x) w))
    refine (HasFDerivAt.fderiv (hd.congr_of_eventuallyEq (Eventually.of_forall fun w' => ?_))).trans
      rfl
    simp [G, φ.left_inv hx]
  have hc : ContinuousOn (fun p : W × M =>
      (fderiv ℝ G (p.1, φ p.2)).comp (ContinuousLinearMap.inl ℝ W (EuclideanSpace ℝ (Fin 3))))
      (W₀ ×ˢ φ.source) :=
    ((hG.continuousOn_fderiv_of_isOpen hop (by simp)).comp
      (continuousOn_fst.prodMk (φ.continuousOn.comp continuousOn_snd fun p hp => hp.2))
      fun p hp => ⟨hp.1, φ.map_source hp.2⟩).clm_comp continuousOn_const
  exact ((hc.congr hval).continuousAt ((hW₀.prod φ.open_source).mem_nhds
    ⟨hw₀, mem_chart_source _ x₀⟩)).continuousWithinAt

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A line, reparametrised to stay in an open set. -/
theorem exists_line_mem (hW₀ : IsOpen W₀) {w₀ : W} (hw₀ : w₀ ∈ W₀) (ξ : W) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ c 0 = 0 ∧ HasDerivAt c 1 0 ∧ ∀ r, w₀ + c r • ξ ∈ W₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW₀ w₀ hw₀
  set δ : ℝ := ε / (‖ξ‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨fun r => δ * Real.sin (r / δ), contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_id.div_const _)), by simp, ?_, fun r => hball ?_⟩
  · simpa [hδ.ne'] using (((hasDerivAt_id (0 : ℝ)).div_const δ).sin).const_mul δ
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
    calc δ * |Real.sin (r / δ)| * ‖ξ‖ ≤ δ * 1 * ‖ξ‖ := by gcongr; exact Real.abs_sin_le_one _
      _ < δ * (‖ξ‖ + 1) := by linarith [mul_one δ]
      _ = ε := div_mul_cancel₀ _ (by positivity)

variable {A : W → Form M} (hW₀ : IsOpen W₀) (hA : ∀ w ∈ W₀, IsConnection (A w))
  (hs : ∀ c, ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : W × M => A q.1 c q.2)
    (W₀ ×ˢ univ))
include hW₀ hA hs

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] hA in
/-- Minus the derivative of a family in a direction is minus the velocity of a path on the line,
inside the open set. -/
theorem exists_velocityPath {w₀ : W} (hw₀ : w₀ ∈ W₀) (ξ : W) :
    ∃ c : ℝ → ℝ, c 0 = 0 ∧ HasDerivAt c 1 0 ∧ (∀ r, w₀ + c r • ξ ∈ W₀) ∧
      IsSmoothPath (fun r => A (w₀ + c r • ξ)) ∧
      (fun a x => -fderiv ℝ (fun w => A w a x) w₀ ξ : Form M) =
        (-1 : ℝ) • formVelocity (fun r => A (w₀ + c r • ξ)) 0 := by
  obtain ⟨c, hc, hc0, hcd, hmem⟩ := exists_line_mem hW₀ hw₀ ξ
  have hγs : ContDiff ℝ ∞ fun r => w₀ + c r • ξ := contDiff_const.add (hc.smul contDiff_const)
  have hγd : HasDerivAt (fun r => w₀ + c r • ξ) ξ 0 := by
    simpa using (hcd.smul_const ξ).const_add w₀
  refine ⟨c, hc0, hcd, hmem, fun a => (hs a).comp_contMDiff
    ((hγs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) fun q => ⟨hmem _, trivial⟩, ?_⟩
  funext a x
  have hd : DifferentiableAt ℝ (fun w => A w a x) w₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => A w a x) w₀ :=
      ((hs a).contMDiffAt ((hW₀.prod isOpen_univ).mem_nhds ⟨hw₀, trivial⟩)).comp w₀
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact h1.contDiffAt.differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγd (by simp [hc0])
  show -fderiv ℝ (fun w => A w a x) w₀ ξ =
    (-1 : ℝ) • _root_.deriv (fun r => A (w₀ + c r • ξ) a x) 0
  rw [neg_one_smul]
  exact congrArg Neg.neg h.deriv.symm

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {Q : Type*} [TopologicalSpace Q]
  {F : Type*} [AddCommGroup F] [Module ℝ F] {θ : Q → W}

variable (e) in
omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The velocity fields**: minus the derivatives of the family along a path of parameters in
linearly given directions. -/
theorem exists_velocityFields (hθ : Continuous θ) (hθ₀ : ∀ q, θ q ∈ W₀) {L : Q → F →ₗ[ℝ] W}
    (hL : ∀ f, Continuous fun q => L q f) :
    ∃ vel : Q → F →ₗ[ℝ] formFields e,
      (∀ q f, (toPair (vel q f).1).2 = fun a x => -fderiv ℝ (fun w => A w a x) (θ q) (L q f)) ∧
      ∀ f, Continuous fun p : Q × M => (vel p.1 f).1 p.2 := by
  set b : Q → F → Form M := fun q f a x => -fderiv ℝ (fun w => A w a x) (θ q) (L q f)
  have hb : ∀ q f, IsConnection (b q f) := fun q f => by
    obtain ⟨c, -, -, hmem, hpath, heq⟩ := exists_velocityPath hW₀ hs (hθ₀ q) (L q f)
    rw [show b q f = _ from heq]
    exact (isConnection_formVelocity hpath (fun r => hA _ (hmem r)) 0).smul _
  let vel : Q → F →ₗ[ℝ] formFields e := fun q =>
    { toFun := fun f => toFormFields e _ (hb q f)
      map_add' := fun f g => Subtype.ext <| toPair_injective <| by
        simp only [Submodule.coe_add, map_add, toPair_toFormFields, Prod.mk_add_mk, add_zero]
        exact Prod.ext rfl (funext fun a => funext fun x => by simp [b, map_add, add_comm])
      map_smul' := fun r f => Subtype.ext <| toPair_injective <| by
        simp only [SetLike.val_smul, map_smul, toPair_toFormFields, Prod.smul_mk, smul_zero,
          RingHom.id_apply]
        exact Prod.ext rfl (funext fun a => funext fun x => by simp [b]) }
  have hvel : ∀ q f, toPair (vel q f).1 = (0, b q f) := fun q f => toPair_toFormFields _ (hb q f)
  refine ⟨vel, fun q f => congrArg Prod.snd (hvel q f), fun f => ?_⟩
  refine continuous_value_of_toPair (v := fun q => (vel q f).1) ?_ fun a => ?_
  · simp only [hvel]
    exact continuous_const
  · simp only [hvel, b]
    exact (((continuousOn_fderiv_parameter hW₀ (hs a)).comp_continuous
      ((hθ.comp continuous_fst).prodMk continuous_snd) fun p => ⟨hθ₀ _, trivial⟩).clm_apply
      ((hL f).comp continuous_fst)).neg

variable {P : PerturbationFamily e} {π : P.Element}

omit [T2Space M] in
/-- **The linearised equation.**  Where the connections on the line solve the perturbed equation,
the Hessian kills minus the derivative of the family. -/
theorem formHessian_velocity_eq_zero {w₀ : W} (hw₀ : w₀ ∈ W₀) {ξ : W} {v : formFields e}
    (hv : (toPair v.1).2 = fun a x => -fderiv ℝ (fun w => A w a x) w₀ ξ) {x : M}
    (hcrit : ∀ r : ℝ, w₀ + r • ξ ∈ W₀ → ∀ a,
      starCurvature e (A (w₀ + r • ξ)) a x + P.gradient π (A (w₀ + r • ξ)) a x = 0) :
    (formHessian P π (hA w₀ hw₀) v).1 x = 0 := by
  obtain ⟨c, hc0, -, hmem, hpath, heq⟩ := exists_velocityPath hW₀ hs hw₀ ξ
  set B := fun r => A (w₀ + c r • ξ)
  have hB : ∀ r, IsConnection (B r) := fun r => hA _ (hmem r)
  have hB0 : B 0 = A w₀ := by simp [B, hc0]
  have hb := isConnection_formVelocity hpath hB 0
  refine (formFields_apply_eq_iff (v := (0 : formFields e))).2 fun a => ?_
  have h := ((hasDerivAt_starCurvature (e := e) hpath 0 a x).add
    (hasDerivAt_gradient_path (P := P) (π := π) hpath hB 0 a x)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (Eventually.of_forall fun r => hcrit _ (hmem r) a))
  rw [hB0] at h
  have h0 : (toPair v.1).1 = 0 := mem_formFields.1 v.2
  have hz : covDeriv e (A w₀) (0 : M → ℍ[ℝ]) a x = 0 := by
    have hd : e.deriv a (0 : M → ℍ[ℝ]) x = 0 := by
      simp only [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const]
      rfl
    rw [covDeriv, hd]
    simp [Ring.lie_def]
  rw [toPair_formHessian]
  simp only [hessian, extendedHessian, h0, hv.trans heq, Prod.snd_add, Pi.add_apply, hz]
  have hzero : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => rfl⟩
  have h1 := starCovCurl_add_smul (e := e) (A := A w₀) (b := (0 : Form M)) hzero hb (-1) a x
  rw [zero_add] at h1
  have h2 : starCovCurl e (A w₀) (0 : Form M) a x = 0 := by
    simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact sub_zero _
  rw [h1, h2, gradientDeriv_smul P π (hA w₀ hw₀) hb (-1)]
  simp only [zero_add, Pi.smul_apply, ← smul_add, h, smul_zero]
  simp

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] hW₀ in
/-- A family moved by a constant to pass through a given connection, unchanged where that agrees
with it. -/
theorem exists_shiftedFamily {w₀ : W} (hw₀ : w₀ ∈ W₀) {A₁ : Form M} (hA₁ : IsConnection A₁)
    {S : Set M} (hAA : ∀ x ∈ S, ∀ a, A₁ a x = A w₀ a x) :
    ∃ A' : W → Form M, (∀ w ∈ W₀, IsConnection (A' w)) ∧
      (∀ c, ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : W × M => A' q.1 c q.2)
        (W₀ ×ˢ univ)) ∧
      A' w₀ = A₁ ∧ (∀ w, ∀ x ∈ S, ∀ a, A' w a x = A w a x) ∧
      ∀ a x, fderiv ℝ (fun w => A' w a x) w₀ = fderiv ℝ (fun w => A w a x) w₀ := by
  have hd : IsConnection (A₁ + (-1 : ℝ) • A w₀) := hA₁.add ((hA w₀ hw₀).smul _)
  refine ⟨fun w => A w + (A₁ + (-1 : ℝ) • A w₀), fun w hw => (hA w hw).add hd, fun c => ?_, ?_,
    fun w x hx a => ?_, fun a x => ?_⟩
  · exact (hs c).add ((hd c).1.comp contMDiff_snd).contMDiffOn
  · simp
  · simp [hAA x hx a]
  · simp only [Pi.add_apply]
    exact fderiv_add_const _

variable {U : Set M} {A₁ : Form M} (hA₁ : IsConnection A₁) {w₀ : W} (hw₀ : w₀ ∈ W₀) {ξ : W}
include hA₁ hw₀

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **Periods and closedness.**  Where a connection agrees with the family at a parameter and the
connections on the line are flat, minus the derivative in the direction of the line is closed, and
its periods on loops are the differential of a smooth map applied to the velocity of a tuple, when
the map carries the tuple to that of the transports along the loops. -/
theorem period_velocity_line {ι κ : Type*} [Fintype κ] [DecidableEq κ] {X : Type}
    [TopologicalSpace X]
    (hU : IsOpen U) (hAA : ∀ x ∈ U, ∀ a, A₁ a x = A w₀ a x)
    (hflat : ∀ r : ℝ, w₀ + r • ξ ∈ W₀ → ∀ x ∈ U, ∀ a, starCurvature e (A (w₀ + r • ξ)) a x = 0)
    {j : X → M} (hj : Continuous j) (hjU : ∀ x, j x ∈ U) {x₀ : X} (p : ι → Path x₀ x₀)
    {φ : SUTwoTuple κ → SUTwoTuple ι} (hφ : Canon.CassonHeegaard.IsSmoothFamily fun _ : ℝ => φ)
    {t : ℝ → SUTwoTuple κ} (ht : HasTangents t)
    (heq : ∀ r : ℝ, w₀ + r • ξ ∈ W₀ → ∀ τ, IsFlatTransport e (A (w₀ + r • ξ)) j τ →
      ∀ i, unitaryMatrix (τ.toFun (p i))⁻¹ = φ (t r) i) :
    let b : Form M := fun a x => -fderiv ℝ (fun w => A w a x) w₀ ξ
    (∀ x ∈ U, ∀ a, starCovCurl e A₁ b a x = 0) ∧
      ∀ τ, IsFlatTransport e A₁ j τ → ∀ i, period e A₁ b ((p i).map hj) =
        star (τ.toFun (p i) : ℍ[ℝ]) *
          imQuaternion (fun l => (differentialMatrix φ (t 0) *ᵥ velocity t) (i, l)) *
          (τ.toFun (p i) : ℍ[ℝ]) := by
  intro b
  obtain ⟨A', hA', hs', hA'0, hA'U, hd⟩ := exists_shiftedFamily hA hs hw₀ hA₁ hAA
  obtain ⟨c, hc0, hcd, hmem, hpath, heqv⟩ := exists_velocityPath hW₀ hs' hw₀ ξ
  set B := fun r => A' (w₀ + c r • ξ)
  have hBU : ∀ r, ∀ x ∈ U, ∀ a, B r a x = A (w₀ + c r • ξ) a x := fun r => hA'U _
  have hBflat : ∀ r, ∀ x ∈ U, ∀ a, starCurvature e (B r) a x = 0 := fun r x hx a => by
    rw [starCurvature_congr_germ e (fun a' => eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      hBU r y hy a') a]
    exact hflat _ (hmem r) x hx a
  have hB : ∀ r, IsConnection (B r) := fun r => hA' _ (hmem r)
  have hB0 : B 0 = A₁ := by simp [B, hc0, hA'0]
  have hb : b = (-1 : ℝ) • formVelocity B 0 := by
    rw [← heqv]
    funext a x
    simp only [b, hd]
  have hv := isConnection_formVelocity hpath hB 0
  refine ⟨fun x hx a => ?_, fun τ hτ i => ?_⟩
  · have h1 := starCovCurl_add_smul (e := e) (A := A₁) (b := (0 : Form M))
      (fun _ => ⟨contMDiff_const, fun _ => rfl⟩) hv (-1) a x
    rw [zero_add] at h1
    rw [hb, h1, ← hB0, starCovCurl_formVelocity_eq_zero hpath hBflat hx a, smul_zero, add_zero]
    simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact sub_zero _
  · choose σ hσ using fun r => exists_isFlatTransport_of_flat (e := e) (hB r) hj fun x =>
      eventually_of_mem (hU.mem_nhds (hjU x)) (hBflat r)
    have hσ0 : σ 0 = τ := (hσ 0).unique (hB 0) hj
      (fun x => eventually_of_mem (hU.mem_nhds (hjU x)) (hBflat 0)) (by rwa [hB0])
    have htan : ∀ k, ∃ D, HasTangent (fun r => t (c r) k) D := fun k => by
      obtain ⟨D, hD⟩ := ht k
      refine ⟨D, fun p q => ?_⟩
      simpa only [one_smul, Function.comp_def] using!
        HasDerivAt.scomp_of_eq (0 : ℝ) (hD p q) hcd hc0.symm
    have hvel : velocity (fun r => t (c r)) = velocity t := by
      choose D hD using ht
      funext ⟨k, l⟩
      rw [velocity_eq (c := fun r => t (c r)) (fun k p q => by
        simpa only [one_smul, Function.comp_def] using!
          HasDerivAt.scomp_of_eq (0 : ℝ) (hD k p q) hcd hc0.symm),
        velocity_eq hD]
      simp [hc0]
    have h := period_velocity_comp hB hpath hU hBflat hj hjU hσ p hφ (a := fun r => t (c r)) htan
      (Eventually.of_forall fun r => heq _ (hmem r) (σ r) ((hσ r).congr (hB r) hj
        (fun x => eventually_of_mem (hU.mem_nhds (hjU x)) (hBflat r)) (hA _ (hmem r))
        fun x => eventually_of_mem (hU.mem_nhds (hjU x)) fun y hy a => (hBU r y hy a).symm)) i
    simpa only [← hb, hB0, hσ0, hvel, hc0] using h

omit [T2Space M] in
/-- **The linearised equation at a connection agreeing with the family.** -/
theorem formHessian_velocity_eq_zero_of_eqOn {π : P.Element} (hU : IsOpen U)
    (hAA : ∀ x ∈ U, ∀ a, A₁ a x = A w₀ a x) {v : formFields e}
    (hv : (toPair v.1).2 = fun a x => -fderiv ℝ (fun w => A w a x) w₀ ξ) {x : M} (hx : x ∈ U)
    (hcrit : ∀ r : ℝ, w₀ + r • ξ ∈ W₀ → ∀ a,
      starCurvature e (A (w₀ + r • ξ)) a x + P.gradient π (A (w₀ + r • ξ)) a x = 0)
    (hgrad : ∀ B B', IsConnection B → IsConnection B' → (∀ y ∈ U, ∀ a, B a y = B' a y) →
      ∀ a, P.gradient π B a x = P.gradient π B' a x) :
    (formHessian P π hA₁ v).1 x = 0 := by
  obtain ⟨A', hA', hs', rfl, hA'U, hd⟩ := exists_shiftedFamily hA hs hw₀ hA₁ hAA
  refine formHessian_velocity_eq_zero hW₀ hA' hs' hw₀ (hv.trans (funext fun a => funext fun y => by
    rw [hd])) fun r hr a => ?_
  rw [starCurvature_congr_germ e (fun a' => eventually_of_mem (hU.mem_nhds hx) fun y hy =>
    hA'U _ y hy a') a, hgrad _ _ (hA' _ hr) (hA _ hr) (hA'U _) a]
  exact hcrit r hr a

omit hW₀ hA hs hA₁ hw₀ in
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The velocity of a curve of values in `SU(2)` left translated to the start. -/
theorem velocity_unitaryMatrix_eq {ι : Type*} {u : ℝ → ι → unitary ℍ[ℝ]} {η : ι → ℍ[ℝ]}
    (hη : ∀ i, (η i).re = 0)
    (hd : ∀ i, HasDerivAt (fun r => (u r i : ℍ[ℝ])) ((u 0 i : ℍ[ℝ]) * η i) 0) (i : ι) :
    imQuaternion (fun l => velocity (fun r i => unitaryMatrix (u r i)) (i, l)) = η i := by
  have h : (fun l => velocity (fun r i => unitaryMatrix (u r i)) (i, l)) =
      Canon.CharacterVariety.toCoords (Quaternion.toMatrix (η i)) := by
    funext l
    rw [velocity_eq fun i => hasTangent_unitaryMatrix (hd i), coe_unitaryMatrix,
      ← Quaternion.toMatrix_star, ← map_mul, ← mul_assoc, (Unitary.mem_iff.1 (u 0 i).2).1, one_mul]
  rw [h, imQuaternion_toCoords_toMatrix (hη i)]

omit hW₀ hA hs hA₁ hw₀ in
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **All periods.**  Every tuple of imaginary quaternions is that of the periods of some velocity
of a free tuple. -/
theorem exists_period_eq {ι : Type*} (T : ι → unitary ℍ[ℝ]) {η : ι → ℍ[ℝ]}
    (hη : ∀ i, (η i).re = 0) :
    ∃ f : ι × Fin 3 → ℝ, ∀ i,
      star (T i : ℍ[ℝ]) * imQuaternion (fun l => f (i, l)) * (T i : ℍ[ℝ]) = η i := by
  refine ⟨fun p => Canon.CharacterVariety.toCoords
    (Quaternion.toMatrix ((T p.1 : ℍ[ℝ]) * η p.1 * star (T p.1 : ℍ[ℝ]))) p.2, fun i => ?_⟩
  have hone : (T i : ℍ[ℝ]) * star (T i : ℍ[ℝ]) = 1 ∧ star (T i : ℍ[ℝ]) * (T i : ℍ[ℝ]) = 1 :=
    ⟨(Unitary.mem_iff.1 (T i).2).2, (Unitary.mem_iff.1 (T i).2).1⟩
  have hre : ((T i : ℍ[ℝ]) * η i * star (T i : ℍ[ℝ])).re = 0 := by
    have h := re_star_mul_mul (p := star (T i : ℍ[ℝ])) (by rw [star_star]; exact hone.1) (η i)
    rw [star_star] at h
    rw [h, hη]
  rw [imQuaternion_toCoords_toMatrix hre]
  simp only [← mul_assoc, hone.2, one_mul]
  rw [mul_assoc (η i), hone.2, mul_one]

end FarTopology.InstantonClosed.Casson

end
