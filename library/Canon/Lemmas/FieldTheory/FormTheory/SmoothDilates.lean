/-
Dilates of a quantum observable depend smoothly on the factor.
-/
import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Push
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.SmoothFamilies
import Canon.Lemmas.FieldTheory.FormTheory.QuantumDilation

/-!
# Dilates depend smoothly on the factor

The dilates of a quantum observable of a free theory of forms, with support over one compact set,
depend smoothly on the factor under all bounded linear forms.  The derivative is given at one scale
by the Lie derivative along the Euler field and the contraction with the derivative of the
propagators in the scale.

## Main definitions

* `BVTheory.PairedForms.eulerSeries`: the derivative at the scale of radius one.

## Main results

* `BVTheory.PairedForms.hasDerivAt_dual_dilate`
-/

open scoped Manifold ContDiff Topology
open FurtherTheory.BVExamples Real Set Filter

noncomputable section

namespace BVTheory.PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N)) {p : ℤ} {O O' : QuantumSeries X.gaugeFixing}

/-- The derivative of the dilates of a series of coefficients at the scale of radius one. -/
def eulerSeries (Y : Series X.fields) : Series X.fields := fun i m => onSmooth fun w =>
  Y i m (eulerKernel X.weight w) + hbarShift (fun _ => contract (∑ j, applyAt 1
    (X.contraction fun x => -x) j (X.regularised 0))) Y i m w

variable {X}

/-- The coefficients of dilates are smooth in the factor. -/
theorem contDiff_dilate_apply (hO : X.quantisation.IsObservable univ p O.family) {Q : Type}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {τ : Q → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (a : ℕ × ℕ) (Φ : Parametrix X.gaugeFixing) {w : Kernel X.fields a.2}
    (hw : IsTestKernel w) : ContDiff ℝ ∞ fun q => X.dilate (τ q) O a Φ w := by
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (X.scale 0) Φ
  have h1 (q : Q) : (X.dilate (τ q) O).family Φ = expContract P fun i =>
      dilateJet X.weight (exp (τ q)) (expContract (X.propagator 0 (-τ q))
        (O.family (X.scale 0)) i) := by
    obtain ⟨h2, h3⟩ := dilate_spec hO (τ q)
    rw [X.gaugeFixing.family_eq_expContract rfl h2 hP, h3, family_scale hO 0 (-τ q)]
  have h2 (i : ℕ) : IsSmoothJetFamily fun _ : Q => O.family (X.scale 0) i :=
    isSmoothJetFamily_const (hO.isDistribution _ i) fun k =>
      (hO.hasCompactSupportIn _ i k).isCompact_distSupport
  have h3 (i : ℕ) := (IsSmoothJetFamily.expContract (P := fun q => X.propagator 0 (-τ q))
    (X.contDiff_propagator 0 hτ.neg) h2 i).dilateJet (contDiff_exp.comp hτ) X.weight
  have h4 := IsSmoothJetFamily.expContract (P := fun _ : Q => P) ((isSmoothKernel_iff_contDiff.1
    hP.isContractionKernel.isSmoothKernel).comp contDiff_snd) h3 a.1
  exact (funext fun q => congrFun (congrFun (congrFun (h1 q) a.1) a.2) w : (fun q =>
    X.dilate (τ q) O a Φ w) = _) ▸ h4.contDiff hw.1

/-- The derivative of the coefficients of dilates at the scale that the factor makes of the scale of
radius one. -/
theorem hasDerivAt_dilate_apply (hO : X.quantisation.IsObservable univ p O.family) (l₀ : ℝ) (i : ℕ)
    {m : ℕ} {w : Kernel X.fields m} (hw : IsSmoothKernel w) :
    HasDerivAt (fun l => (X.dilate l O).family (X.scale l₀) i m w)
      (dilateJet X.weight (exp l₀) (X.eulerSeries (O.family (X.scale 0)) i) m w) l₀ := by
  have h1 (l : ℝ) : (X.dilate l O).family (X.scale l₀) i m w =
      expContract (X.propagator 0 (l₀ - l)) (O.family (X.scale 0)) i m
        (dilateKernel X.weight (exp l) w) := by
    rw [family_dilate hO, dilateJet_apply _ _ hw, family_scale hO 0]
  have h2 (y : Fin m → Rn n) : HasDerivAt (fun l => dilateKernel X.weight (exp l) w y)
      (eulerKernel X.weight (dilateKernel X.weight (exp l₀) w) y) l₀ := by
    refine ((hasDerivAt_dilateKernel hw (exp_pos l₀).ne' y).scomp l₀
      (hasDerivAt_exp l₀)).congr_deriv ?_
    rw [eulerKernel_dilateKernel hw (exp_pos l₀).ne', smul_inv_smul₀ (exp_pos l₀).ne']
  have h3 (x : Fin 2 → Rn n) : HasDerivAt (fun l => X.propagator 0 (l₀ - l) x)
      ((∑ j, applyAt 1 (X.contraction fun x => -x) j (X.regularised 0)) x) l₀ := by
    refine ((X.hasDerivAt_propagator 0 (l₀ - l₀) x).scomp l₀
      ((hasDerivAt_id l₀).const_sub l₀)).congr_deriv ?_
    rw [sub_self, neg_one_smul, neg_neg]
  simp only [h1]
  refine (hasDerivAt_expContract (X.contDiff_propagator 0 (contDiff_const.sub contDiff_id))
    (contDiff_dilateKernel contDiff_exp (σ := fun _ => w)
      ((isSmoothKernel_iff_contDiff.1 hw).comp contDiff_snd))
    (by simp) h3 h2 (hO.isClassicalObservable _) i).congr_deriv ?_
  rw [dilateJet_apply _ _ hw, eulerSeries, onSmooth_apply _ (hw.dilateKernel _ _)]

/-- The factors near one factor take a neighbourhood of a compact set into an open set. -/
theorem exists_forall_exp_smul_mem {C V : Set (Rn n)} (hC : IsCompact C) (hV : IsOpen V) {l₀ : ℝ}
    (h : ∀ y ∈ C, exp l₀ • y ∈ V) : ∃ δ > 0, ∃ U, IsOpen U ∧ C ⊆ U ∧
      ∀ l ∈ Metric.closedBall l₀ δ, ∀ y ∈ U, exp l • y ∈ V := by
  obtain ⟨A, U, hA, hU, hlA, hCU, hAU⟩ := generalized_tube_lemma (isCompact_singleton (x := l₀)) hC
    (hV.preimage (show Continuous fun q : ℝ × Rn n => exp q.1 • q.2 by fun_prop)) (by
      rintro ⟨_, y⟩ ⟨rfl, hy⟩
      exact h y hy)
  obtain ⟨δ, hδ, hδA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hA.mem_nhds (hlA rfl))
  exact ⟨δ, hδ, U, hU, hCU, fun l hl y hy => hAU (mk_mem_prod (hδA hl) hy)⟩

variable {C V : Set (Rn n)} (hC : IsCompact C)
  (hO : ∀ U, IsOpen U → C ⊆ U → X.quantisation.IsObservable U p O.family) (hV : IsOpen V) {l₀ : ℝ}
  (hl : ∀ y ∈ C, exp l₀ • y ∈ V)
include hC hO hV hl

/-- **Dilates depend smoothly on the factor**, near factors that keep the support in an open set. -/
theorem exists_contDiff_dual_dilate : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ᶠ l in 𝓝 l₀, θ l = l) ∧
    (∀ l, X.quantisation.IsObservable V p (X.dilate (θ l) O).family) ∧
    ∀ ψ ∈ X.quantisation.observablesDual V p, ContDiff ℝ ∞ fun l => ψ (X.dilate (θ l) O) := by
  obtain ⟨δ, hδ, U, hU, hCU, hUV⟩ := exists_forall_exp_smul_mem hC hV hl
  obtain ⟨θ, hθ, hθ0, hθδ⟩ := AdditionalLemmas.NormalDiscs.exists_contDiff_eq_self_near_zero ℝ hδ
  have hθ' : ContDiff ℝ ∞ fun l => l₀ + θ (l - l₀) := by fun_prop
  have hmem (l : ℝ) : l₀ + θ (l - l₀) ∈ Metric.closedBall l₀ δ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (hθδ (l - l₀)).le
  have hOU := hO U hU hCU
  have hobs (l : ℝ) := isObservable_dilate hOU hV (hUV _ (hmem l))
  refine ⟨_, hθ', ?_, hobs, fun ψ hψ => ?_⟩
  · have h1 : Tendsto (fun l => l - l₀) (𝓝 l₀) (𝓝 0) := by
      simpa using (continuous_sub_right l₀).tendsto l₀
    filter_upwards [h1.eventually hθ0] with l h2
    rw [h2, add_sub_cancel]
  · have hOuniv := hOU.mono isOpen_univ (subset_univ U)
    have hs := hasSupportsOverCompacts_dilate hV (B := {O}) (fun _ h => h ▸ hOuniv)
      (X.quantisation.hasSupportsOverCompacts_singleton
        (exists_difference_supported exists_isPropagatorDifference)
        (fun _ => X.gaugeFixing.exists_isWithin) hU hOU) (isCompact_closedBall l₀ δ) hUV
    have hτ : ContDiff ℝ ∞ fun t : Rn 1 => l₀ + θ (t 0 - l₀) := by fun_prop
    have h1 := (X.quantisation.contDiff_observablesDual_iff hV
      (O := fun t : Rn 1 => X.dilate (l₀ + θ (t 0 - l₀)) O) fun t => hobs (t 0)).2
        ⟨fun a Φ w hw => contDiff_dilate_apply hOuniv hτ a Φ hw,
          fun K hK => ⟨fun a Φ w hw => ?_, fun a => ?_⟩⟩ ψ hψ
    · simpa [Function.comp_def] using h1.comp
        (show ContDiff ℝ ∞ fun l : ℝ => l • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by fun_prop)
    · obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn
        (contDiff_dilate_apply hOuniv hτ a Φ hw).continuous.continuousOn
      exact ⟨c, forall_mem_image.2 hc⟩
    · obtain ⟨C', hCV, hC', W, K', hW, hK', h⟩ := hs a
      exact ⟨C', hCV, hC', W, K', hW, hK', forall_mem_image.2 fun t _ =>
        h _ ⟨_, hmem (t 0), O, rfl, rfl⟩⟩

/-- **The derivative of the dilates** under bounded linear forms. -/
theorem hasDerivAt_dual_dilate (hO' : X.quantisation.IsObservable univ p O'.family)
    (h : O'.family (X.scale 0) = X.eulerSeries (O.family (X.scale 0))) {ψ : QuantumSeries _ → ℝ}
    (hψ : ψ ∈ X.quantisation.observablesDual V p) :
    ContDiffAt ℝ ∞ (fun l => ψ (X.dilate l O)) l₀ ∧
      HasDerivAt (fun l => ψ (X.dilate l O)) (ψ (X.dilate l₀ O')) l₀ := by
  obtain ⟨θ, -, hθ, hobs, hs⟩ := exists_contDiff_dual_dilate hC hO hV hl
  have e (φ : QuantumSeries X.gaugeFixing → ℝ) :
      (fun l => φ (X.dilate l O)) =ᶠ[𝓝 l₀] fun l => φ (X.dilate (θ l) O) :=
    hθ.mono fun _ h => congrArg (fun k => φ (X.dilate k O)) h.symm
  refine ⟨(hs ψ hψ).contDiffAt.congr_of_eventuallyEq (e ψ), ?_⟩
  have hP := fun Φ Ψ : Parametrix X.gaugeFixing => exists_isPropagatorDifference Φ Ψ
  have hW := fun (W : Set (Fin 2 → Rn n)) => X.gaugeFixing.exists_isWithin (W := W)
  obtain ⟨R, hR, hRd⟩ := ConvenientCurves.exists_deriv
    (X.quantisation.isConvenientOn_observablesDual (p := p) hP hW hV) hobs
    (fun φ => hs φ.1 φ.2) l₀
  have hOuniv := hO univ isOpen_univ (subset_univ C)
  have key := hR.ext_of_eventually hP (dilate_spec hO' l₀).1 (Φ := fun _ => X.scale l₀)
    fun i m => .of_forall fun _ w hw => ?_
  · have h1 : R = X.dilate l₀ O' := funext fun a => funext fun Ψ =>
      congrFun (congrFun (congrFun key Ψ) a.1) a.2
    rw [← h1]
    exact ((((hs ψ hψ).differentiable (by simp)) l₀).hasDerivAt.congr_of_eventuallyEq
      (e ψ)).congr_deriv (hRd ⟨ψ, hψ⟩).symm
  · let q := ObservableProbe.single V (i, m) (X.scale l₀) w hw
    have h1 := hRd ⟨q.eval, X.quantisation.observableProbe_eval_mem_dual hP hW hV q⟩
    have h2 (l : ℝ) : q.eval (X.dilate l O) = (X.dilate l O).family (X.scale l₀) i m w :=
      ObservableProbe.eval_single (i, m) _ hw ((dilate_spec hOuniv l).1.isDistribution _ i m)
    refine (ObservableProbe.eval_single (i, m) _ hw (hR.isDistribution _ i m)).symm.trans
      (h1.trans ((e q.eval).deriv_eq.symm.trans ?_))
    simp only [h2]
    rw [(hasDerivAt_dilate_apply hOuniv l₀ i hw.1).deriv, family_dilate hO', sub_self, h]

end BVTheory.PairedForms
