import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.Gronwall

/-!
# Flows of families of compactly supported fields

A family of fields on a vector space, smooth along fibres over any space of parameters and equal
to one constant outside one compact set, has a flow which is smooth along fibres in time and
point together.  The derivatives of the flow are continuous in the parameter by induction on the
order: the first one is, locally in time, part of the flow of a family of the same kind on a
larger space, the variational equation cut off in the linear maps.

## Main definitions

* `CobordismLow.DimensionTwo.IsTameFieldFamily`: the families of fields.
* `CobordismLow.DimensionTwo.IsTameFieldFamily.flow`: the flow.

## Main results

* `CobordismLow.DimensionTwo.IsTameFieldFamily.isSmoothAlongFibres_flow`: its smoothness.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology NNReal

noncomputable section

namespace CobordismLow.DimensionTwo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P]

/-- A family of fields smooth along fibres which is the constant `c` outside one compact set. -/
structure IsTameFieldFamily (V : E × P → E) (c : E) : Prop where
  /-- The fields are smooth along fibres. -/
  smooth : IsSmoothAlongFibres V univ
  /-- They are constant outside a compact set of points. -/
  exists_compact : ∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ p, V (x, p) = c

namespace IsTameFieldFamily

variable {V : E × P → E} {c : E} (h : IsTameFieldFamily V c)
include h

omit [FiniteDimensional ℝ E] in
/-- A tame family is continuous. -/
theorem continuous : Continuous V :=
  continuousOn_univ.1 h.smooth.continuousOn

omit [FiniteDimensional ℝ E] in
/-- Each field of a tame family is smooth. -/
theorem contDiff_field (p : P) : ContDiff ℝ ∞ fun x => V (x, p) :=
  contDiff_iff_contDiffAt.2 fun x => h.smooth.1 (x, p) (mem_univ _)

omit [FiniteDimensional ℝ E] in
/-- Near each parameter the fields have a common Lipschitz constant and a common bound. -/
theorem exists_uniform_bounds (p₀ : P) :
    ∃ U ∈ 𝓝 p₀, ∃ K L : ℝ≥0, ∀ p ∈ U,
      LipschitzWith K (fun x => V (x, p)) ∧ ∀ x, ‖V (x, p)‖ ≤ L := by
  obtain ⟨K, hK, hV⟩ := h.exists_compact
  have hd : Continuous (fibreDeriv V) :=
    continuousOn_univ.1 (h.smooth.fibreDeriv isOpen_univ).continuousOn
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ K, ‖fibreDeriv V (x, p₀)‖ + ‖V (x, p₀)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖fibreDeriv V (x, p₀)‖ + ‖V (x, p₀)‖)
      ((hd.norm.add h.continuous.norm).comp (.prodMk_left p₀)).continuousOn
    exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ‖fibreDeriv V (x, p)‖ + ‖V (x, p)‖ < C + 1 :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      (((hd.norm.add h.continuous.norm).comp continuous_swap).continuousAt
        (x := (p₀, x))).eventually
          (Iio_mem_nhds (show _ < C + 1 from (hC x hx).trans_lt (lt_add_one C)))
  refine ⟨_, hev, Real.toNNReal (C + 1), Real.toNNReal (C + 1) + ‖c‖₊,
    fun p hp => ⟨?_, fun x => ?_⟩⟩
  · refine lipschitzWith_of_nnnorm_fderiv_le ((h.contDiff_field p).differentiable (by simp))
      fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    by_cases hx : x ∈ K
    · have := hp x hx
      exact le_trans (by change ‖fibreDeriv V (x, p)‖ ≤ C + 1; linarith [norm_nonneg (V (x, p))])
        (Real.le_coe_toNNReal _)
    · have : (fun y => V (y, p)) =ᶠ[𝓝 x] fun _ => c :=
        eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hV y hy p
      simp [this.fderiv_eq]
  · rw [NNReal.coe_add, coe_nnnorm]
    by_cases hx : x ∈ K
    · have := hp x hx
      linarith [norm_nonneg (fibreDeriv V (x, p)), norm_nonneg c, Real.le_coe_toNNReal (C + 1)]
    · simp [hV x hx p]

/-- Each field of a tame family has a smooth flow for all times. -/
theorem exists_flow (p : P) : ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun z : ℝ × E => Φ z.1 z.2) ∧
    (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ∀ x t, HasDerivAt (fun u => Φ u x) (V (Φ t x, p)) t := by
  obtain ⟨U, hU, K, L, hb⟩ := h.exists_uniform_bounds p
  exact Canon.exists_smoothFlow (hb p (mem_of_mem_nhds hU)).1 (hb p (mem_of_mem_nhds hU)).2
    (h.contDiff_field p)

/-- The flow of a tame family: the place at time `t` of the point `x` in the field at `p`. -/
def flow (z : (ℝ × E) × P) : E :=
  (h.exists_flow z.2).choose z.1.1 z.1.2

/-- The flow starts at the point. -/
@[simp]
theorem flow_zero (x : E) (p : P) : h.flow ((0, x), p) = x :=
  (h.exists_flow p).choose_spec.2.1 x

/-- The flow is smooth at each parameter. -/
theorem contDiff_flow (p : P) : ContDiff ℝ ∞ fun z : ℝ × E => h.flow (z, p) :=
  (h.exists_flow p).choose_spec.1

/-- The velocity of the flow is the field. -/
theorem hasDerivAt_flow (x : E) (p : P) (t : ℝ) :
    HasDerivAt (fun u => h.flow ((u, x), p)) (V (h.flow ((t, x), p), p)) t :=
  (h.exists_flow p).choose_spec.2.2.2 x t

/-- A curve with the field as velocity between two times around zero is an orbit there. -/
theorem eq_flow_of_hasDerivAt {p : P} {γ : ℝ → E} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (V (γ t, p)) t) {t : ℝ} (ht : t ∈ Icc a b) :
    γ t = h.flow ((t, γ 0), p) := by
  obtain ⟨U, hU, K, L, hbd⟩ := h.exists_uniform_bounds p
  exact (Canon.eqOn_flow (Φ := fun u x => h.flow ((u, x), p)) (hbd p (mem_of_mem_nhds hU)).1
    (fun x => h.flow_zero x p) (fun x u => h.hasDerivAt_flow x p u) ha hb hγ ht).symm

/-- The flow is continuous in time, point and parameter together. -/
theorem continuous_flow : Continuous h.flow := by
  refine continuous_iff_continuousAt.2 fun ⟨⟨t₀, x₀⟩, p₀⟩ => ?_
  obtain ⟨U, hU, K, L, hbd⟩ := h.exists_uniform_bounds p₀
  set T := |t₀| + 1
  have hT : 0 ≤ T := by positivity
  -- two orbits from nearby data are near over a bounded span of time
  have key : ∀ p ∈ U, ∀ (ε : ℝ) (x : E),
      (∀ u ∈ Icc (-T) T, dist (V (h.flow ((u, x₀), p₀), p₀)) (V (h.flow ((u, x₀), p₀), p)) ≤ ε) →
      ∀ u ∈ Icc (-T) T, dist (h.flow ((u, x), p)) (h.flow ((u, x₀), p₀)) ≤
        gronwallBound (dist x x₀) K ε |u| := by
    intro p hp ε x hε u hu
    rcases le_total 0 u with hu0 | hu0
    · have := dist_le_of_approx_trajectories_ODE (v := fun _ y => V (y, p))
        (f := fun s => h.flow ((s, x), p)) (g := fun s => h.flow ((s, x₀), p₀))
        (f' := fun s => V (h.flow ((s, x), p), p)) (g' := fun s => V (h.flow ((s, x₀), p₀), p₀))
        (a := 0) (b := T) (εf := 0) (εg := ε) (fun _ => (hbd p hp).1)
        (fun s _ => (h.hasDerivAt_flow x p s).continuousAt.continuousWithinAt)
        (fun s _ => (h.hasDerivAt_flow x p s).hasDerivWithinAt) (fun s _ => by simp)
        (fun s _ => (h.hasDerivAt_flow x₀ p₀ s).continuousAt.continuousWithinAt)
        (fun s _ => (h.hasDerivAt_flow x₀ p₀ s).hasDerivWithinAt)
        (fun s hs => hε s ⟨by linarith [hs.1], hs.2.le⟩) (δ := dist x x₀) (by simp)
        u ⟨hu0, hu.2⟩
      simpa [abs_of_nonneg hu0] using this
    · have hneg : ∀ (y : E) (q : P) (s : ℝ), HasDerivAt (fun r => h.flow ((-r, y), q))
          (-V (h.flow ((-s, y), q), q)) s := fun y q s => by
        simpa [Function.comp_def] using
          (h.hasDerivAt_flow y q (-s)).scomp s (hasDerivAt_neg s)
      have := dist_le_of_approx_trajectories_ODE (v := fun _ y => -V (y, p))
        (f := fun s => h.flow ((-s, x), p)) (g := fun s => h.flow ((-s, x₀), p₀))
        (f' := fun s => -V (h.flow ((-s, x), p), p))
        (g' := fun s => -V (h.flow ((-s, x₀), p₀), p₀))
        (a := 0) (b := T) (εf := 0) (εg := ε) (fun _ => (hbd p hp).1.neg)
        (fun s _ => (hneg x p s).continuousAt.continuousWithinAt)
        (fun s _ => (hneg x p s).hasDerivWithinAt) (fun s _ => by simp)
        (fun s _ => (hneg x₀ p₀ s).continuousAt.continuousWithinAt)
        (fun s _ => (hneg x₀ p₀ s).hasDerivWithinAt)
        (fun s hs => by
          rw [dist_neg_neg]
          exact hε (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (δ := dist x x₀) (by simp)
        (-u) ⟨neg_nonneg.2 hu0, by linarith [hu.1]⟩
      simpa [abs_of_nonpos hu0] using this
  refine Metric.continuousAt_iff'.2 fun η hη => ?_
  -- the bound is small for small data
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ > 0, gronwallBound δ K δ T < η / 2 := by
    have hc : Continuous fun δ : ℝ => gronwallBound δ K δ T := by
      by_cases hK : (K : ℝ) = 0
      · simp only [hK, gronwallBound_K0]; fun_prop
      · simp only [gronwallBound_of_K_ne_0 hK]; fun_prop
    have h0 : gronwallBound 0 K 0 T < η / 2 := by rw [gronwallBound_ε0_δ0]; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.eventually (Iio_mem_nhds h0))
    refine ⟨δ / 2, by positivity, hball ?_⟩
    simp [abs_of_pos hδ, hδ]
  have hcurve : Continuous fun u => h.flow ((u, x₀), p₀) :=
    continuous_iff_continuousAt.2 fun u => (h.hasDerivAt_flow x₀ p₀ u).continuousAt
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ u ∈ Icc (-T) T,
      dist (V (h.flow ((u, x₀), p₀), p₀)) (V (h.flow ((u, x₀), p₀), p)) < δ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    refine ((h.continuous.comp ((hcurve.comp continuous_snd).prodMk continuous_const)).dist
      (h.continuous.comp ((hcurve.comp continuous_snd).prodMk continuous_fst))).continuousAt
        (x := (p₀, u)) |>.eventually (Iio_mem_nhds ?_)
    simpa using hδ
  have h1 : ∀ᶠ z : (ℝ × E) × P in 𝓝 ((t₀, x₀), p₀), z.2 ∈ U ∧
      (∀ u ∈ Icc (-T) T,
        dist (V (h.flow ((u, x₀), p₀), p₀)) (V (h.flow ((u, x₀), p₀), z.2)) < δ) ∧
      z.1.1 ∈ Icc (-T) T ∧ dist z.1.2 x₀ < δ ∧
        dist (h.flow ((z.1.1, x₀), p₀)) (h.flow ((t₀, x₀), p₀)) < η / 2 := by
    refine ((continuousAt_snd (p := ((t₀, x₀), p₀))).eventually hU).and
      (((continuousAt_snd (p := ((t₀, x₀), p₀))).eventually hev).and
      (?_ : ∀ᶠ z : (ℝ × E) × P in 𝓝 ((t₀, x₀), p₀), _))
    have hfst : ContinuousAt (fun z : (ℝ × E) × P => z.1.1) ((t₀, x₀), p₀) := by fun_prop
    have hsnd : ContinuousAt (fun z : (ℝ × E) × P => dist z.1.2 x₀) ((t₀, x₀), p₀) := by fun_prop
    refine (hfst.eventually (Icc_mem_nhds ?_ ?_)).and ((hsnd.eventually (Iio_mem_nhds ?_)).and
      ((hcurve.continuousAt.comp hfst).eventually (Metric.ball_mem_nhds _ (half_pos hη))))
    · change -T < t₀
      linarith [neg_abs_le t₀]
    · change t₀ < T
      linarith [le_abs_self t₀]
    · simpa using hδ
  filter_upwards [h1] with z ⟨hzU, hzε, hzt, hzx, hz2⟩
  have hb := key z.2 hzU δ z.1.2 (fun u hu => (hzε u hu).le) z.1.1 hzt
  have hle : gronwallBound (dist z.1.2 x₀) K δ |z.1.1| ≤ gronwallBound δ K δ T := by
    refine (gronwallBound_mono dist_nonneg hδ.le K.coe_nonneg (abs_le.2 hzt)).trans ?_
    by_cases hK : (K : ℝ) = 0
    · simp [hK, gronwallBound_K0, hzx.le]
    · simp only [gronwallBound_of_K_ne_0 hK]
      linarith [mul_le_mul_of_nonneg_right hzx.le (Real.exp_pos ((K : ℝ) * T)).le]
  calc dist (h.flow z) (h.flow ((t₀, x₀), p₀))
      ≤ dist (h.flow z) (h.flow ((z.1.1, x₀), p₀)) +
          dist (h.flow ((z.1.1, x₀), p₀)) (h.flow ((t₀, x₀), p₀)) := dist_triangle _ _ _
    _ < η := by linarith [show dist (h.flow z) (h.flow ((z.1.1, x₀), p₀)) ≤ _ from hb]

/-- The derivative of the flow in the point. -/
def flowDeriv (z : (ℝ × E) × P) : E →L[ℝ] E :=
  (fibreDeriv h.flow z).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- The variational equation. -/
theorem hasDerivAt_flowDeriv (x : E) (p : P) (t : ℝ) :
    HasDerivAt (fun u => h.flowDeriv ((u, x), p))
      ((fibreDeriv V (h.flow ((t, x), p), p)).comp (h.flowDeriv ((t, x), p))) t := by
  set F : ℝ × E → E := fun z => h.flow (z, p)
  have hF : ContDiff ℝ ∞ F := h.contDiff_flow p
  have hdF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have htime : ∀ w : ℝ × E, fderiv ℝ F w ((1 : ℝ), (0 : E)) = V (F w, p) := fun w => by
    have h₁ := ((hF.differentiable (by simp) w).hasFDerivAt).comp_hasDerivAt w.1
      ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
    exact h₁.unique (h.hasDerivAt_flow w.2 p w.1)
  have hcurve : HasDerivAt (fun u => fderiv ℝ F (u, x))
      (fderiv ℝ (fderiv ℝ F) (t, x) ((1 : ℝ), (0 : E))) t :=
    (hdF (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hA := hcurve.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))
  rw [ContinuousLinearMap.comp_zero, add_zero] at hA
  refine hA.congr_deriv ?_
  ext v
  change fderiv ℝ (fderiv ℝ F) (t, x) ((1 : ℝ), (0 : E)) ((0 : ℝ), v) =
    fibreDeriv V (F (t, x), p) (fderiv ℝ F (t, x) ((0 : ℝ), v))
  rw [(hF.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq]
  have h₁ : HasFDerivAt (fun w => fderiv ℝ F w ((1 : ℝ), (0 : E)))
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp (fderiv ℝ (fderiv ℝ F) (t, x)))
      (t, x) :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp (t, x) (hdF _).hasFDerivAt
  rw [funext htime] at h₁
  exact (DFunLike.congr_fun (h₁.unique
    ((h.smooth.hasFDerivAt (q := (F (t, x), p)) (mem_univ _)).comp (t, x)
    (g := fun y => V (y, p)) (hF.differentiable (by simp) (t, x)).hasFDerivAt)) ((0 : ℝ), v))

/-- The derivative of the flow in the point starts at the identity. -/
theorem flowDeriv_zero (x : E) (p : P) :
    h.flowDeriv ((0, x), p) = ContinuousLinearMap.id ℝ E := by
  have h₁ : HasFDerivAt (fun y => h.flow ((0, y), p)) (h.flowDeriv ((0, x), p)) x :=
    ((h.contDiff_flow p).differentiable (by simp) (0, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const 0 x).prodMk (hasFDerivAt_id x))
  exact h₁.unique ((hasFDerivAt_id x).congr_of_eventuallyEq
    (Eventually.of_forall fun y => h.flow_zero y p))

end IsTameFieldFamily

/-- The variational equation of a family of fields, cut off where `χ` vanishes. -/
def variationField (V : E × P → E) (c : E) (χ : (E →L[ℝ] E) → ℝ) (q : (E × (E →L[ℝ] E)) × P) :
    E × (E →L[ℝ] E) :=
  (c + χ q.1.2 • (V (q.1.1, q.2) - c), χ q.1.2 • (fibreDeriv V (q.1.1, q.2)).comp q.1.2)

namespace IsTameFieldFamily

variable {V : E × P → E} {c : E} (h : IsTameFieldFamily V c)
include h

omit [FiniteDimensional ℝ E] in
/-- The cut off variational equation is again tame. -/
theorem variationField {χ : (E →L[ℝ] E) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    IsTameFieldFamily (variationField V c χ) ((c, 0) : E × (E →L[ℝ] E)) := by
  constructor
  · have hfst : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E × P → F),
        IsSmoothAlongFibres g univ →
        IsSmoothAlongFibres (fun q : (E × (E →L[ℝ] E)) × P => g (q.1.1, q.2)) univ :=
      fun g hg => hg.comp_right isOpen_univ (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
    have hpair := (hfst V h.smooth).prodMk ((hfst _ (h.smooth.fibreDeriv isOpen_univ)).prodMk
      (IsSmoothAlongFibres.of_contDiff (P := P) (U := (univ : Set ((E × (E →L[ℝ] E)) × P)))
        (g := fun y => y.2) contDiff_snd))
    refine IsSmoothAlongFibres.comp_contDiff (g := fun y : E × (E →L[ℝ] E) × (E →L[ℝ] E) =>
      (c + χ y.2.2 • (y.1 - c), χ y.2.2 • y.2.1.comp y.2.2)) ?_ hpair isOpen_univ
    have hsnd : ContDiff ℝ ∞ fun y : E × (E →L[ℝ] E) × (E →L[ℝ] E) => y.2.2 :=
      contDiff_snd.comp contDiff_snd
    exact (contDiff_const.add ((hχ.comp hsnd).smul (contDiff_fst.sub contDiff_const))).prodMk
      ((hχ.comp hsnd).smul ((contDiff_fst.comp contDiff_snd).clm_comp hsnd))
  · obtain ⟨K, hK, hV⟩ := h.exists_compact
    refine ⟨K ×ˢ tsupport χ, hK.prod hχc, fun y hy p => ?_⟩
    rcases not_and_or.1 hy with hy | hy
    · have hd : fibreDeriv V (y.1, p) = 0 := by
        have : (fun z => V (z, p)) =ᶠ[𝓝 y.1] fun _ => c :=
          eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hy) fun z hz => hV z hz p
        simp [fibreDeriv, this.fderiv_eq]
      simp [DimensionTwo.variationField, hV _ hy, hd]
    · simp [DimensionTwo.variationField, image_eq_zero_of_notMem_tsupport hy]

/-- Locally in time, the flow with its derivative is the flow of the cut off variational
equation. -/
theorem exists_variation (z₀ : (ℝ × E) × P) :
    ∃ (χ : (E →L[ℝ] E) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ),
      ∀ᶠ z in 𝓝 z₀, (h.flow z, h.flowDeriv z) =
        (h.variationField hχ hχc).flow ((z.1.1, (z.1.2, ContinuousLinearMap.id ℝ E)), z.2) := by
  obtain ⟨⟨t₀, x₀⟩, p₀⟩ := z₀
  set T := |t₀| + 1
  have hT : 0 < T := by positivity
  have hAc : Continuous fun u => h.flowDeriv ((u, x₀), p₀) :=
    continuous_iff_continuousAt.2 fun u => (h.hasDerivAt_flowDeriv x₀ p₀ u).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).bddAbove_image
    (f := fun u => ‖h.flowDeriv ((u, x₀), p₀)‖) hAc.norm.continuousOn
  set r := max M 0 + 1
  have hr : 0 < r := by linarith [le_max_right M 0]
  let bump : ContDiffBump (0 : E →L[ℝ] E) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  refine ⟨bump, bump.contDiff, bump.hasCompactSupport, ?_⟩
  set hW := h.variationField bump.contDiff bump.hasCompactSupport
  have hone : ∀ A : E →L[ℝ] E, ‖A‖ ≤ r + 1 → bump A = 1 := fun A hA =>
    bump.one_of_mem_closedBall (by simpa using hA)
  -- the true curve solves the cut off equation while its linear part is small
  have hsame : ∀ x p a b, a ≤ 0 → 0 ≤ b →
      (∀ u ∈ Icc a b, ‖h.flowDeriv ((u, x), p)‖ ≤ r + 1) → ∀ u ∈ Icc a b,
      (h.flow ((u, x), p), h.flowDeriv ((u, x), p)) =
        hW.flow ((u, (x, ContinuousLinearMap.id ℝ E)), p) := fun x p a b ha hb hsmall u hu => by
    have := hW.eq_flow_of_hasDerivAt (p := p)
      (γ := fun u => (h.flow ((u, x), p), h.flowDeriv ((u, x), p))) ha hb (fun s hs => by
        refine ((h.hasDerivAt_flow x p s).prodMk (h.hasDerivAt_flowDeriv x p s)).congr_deriv ?_
        simp [DimensionTwo.variationField, hone _ (hsmall s hs)]) hu
    simpa [h.flow_zero, h.flowDeriv_zero] using this
  have hbase := hsame x₀ p₀ (-T) T (by linarith) hT.le fun u hu => by
    linarith [hM (mem_image_of_mem _ hu), le_max_left M 0]
  have hev : ∀ᶠ z : E × P in 𝓝 (x₀, p₀), ∀ u ∈ Icc (-T) T,
      ‖(hW.flow ((u, (z.1, ContinuousLinearMap.id ℝ E)), z.2)).2‖ < r + 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    refine ((continuous_norm.comp (continuous_snd.comp (hW.continuous_flow.comp
      ((continuous_snd.prodMk ((continuous_fst.comp continuous_fst).prodMk continuous_const)).prodMk
        (continuous_snd.comp continuous_fst))))).continuousAt
          (x := ((x₀, p₀), u))).eventually (Iio_mem_nhds ?_)
    change ‖(hW.flow ((u, (x₀, ContinuousLinearMap.id ℝ E)), p₀)).2‖ < r + 1
    rw [← hbase u hu]
    linarith [hM (mem_image_of_mem _ hu), le_max_left M 0]
  have hxp : Tendsto (fun z : (ℝ × E) × P => (z.1.2, z.2)) (𝓝 ((t₀, x₀), p₀)) (𝓝 (x₀, p₀)) :=
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
  have ht : ∀ᶠ z : (ℝ × E) × P in 𝓝 ((t₀, x₀), p₀), z.1.1 ∈ Ioo (-T) T :=
    (continuous_fst.comp continuous_fst).continuousAt.eventually
      (Ioo_mem_nhds (by change -T < t₀; linarith [neg_abs_le t₀])
        (by change t₀ < T; linarith [le_abs_self t₀]))
  filter_upwards [hxp.eventually hev, ht] with ⟨⟨t, x⟩, p⟩ hsmall htT
  set γ := fun u => hW.flow ((u, (x, ContinuousLinearMap.id ℝ E)), p)
  have hγ : ∀ u ∈ Icc (-T) T, bump (γ u).2 = 1 := fun u hu => hone _ (hsmall u hu).le
  have hγd : ∀ u ∈ Icc (-T) T, HasDerivAt γ
      (V ((γ u).1, p), (fibreDeriv V ((γ u).1, p)).comp (γ u).2) u := fun u hu => by
    refine (hW.hasDerivAt_flow _ p u).congr_deriv ?_
    change DimensionTwo.variationField V c bump (γ u, p) = _
    simp [DimensionTwo.variationField, hγ u hu]
  have h₁ : ∀ u ∈ Icc (-T) T, (γ u).1 = h.flow ((u, x), p) := fun u hu => by
    have := h.eq_flow_of_hasDerivAt (γ := fun u => (γ u).1) (by linarith : -T ≤ 0) hT.le
      (fun s hs => ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt s
        (hγd s hs))) hu
    simpa [γ] using this
  obtain ⟨U, hU, κ, L, hb⟩ := h.exists_uniform_bounds p
  have h₂ : EqOn (fun u => (γ u).2) (fun u => h.flowDeriv ((u, x), p)) (Ioo (-T) T) := by
    refine ODE_solution_unique_of_mem_Ioo (K := κ) (s := fun _ => univ)
      (v := fun u (A : E →L[ℝ] E) => (fibreDeriv V (h.flow ((u, x), p), p)).comp A)
      (fun u _ => LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun A B => ?_))
      (t₀ := 0) ⟨by linarith, hT⟩ (fun u hu => ⟨?_, mem_univ _⟩)
      (fun u _ => ⟨h.hasDerivAt_flowDeriv x p u, mem_univ _⟩)
      (by simp [γ, h.flowDeriv_zero])
    · rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ (hb p (mem_of_mem_nhds hU)).1) (norm_nonneg _))
    · have := (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt u
        (hγd u (Ioo_subset_Icc_self hu))
      simpa [h₁ u (Ioo_subset_Icc_self hu), Function.comp_def] using this
  exact Prod.ext (h₁ t (Ioo_subset_Icc_self htT)).symm (h₂ htT).symm

end IsTameFieldFamily

/-- The flow of a tame family of fields on any space is differentiable along fibres to each
order. -/
theorem isContDiffAlongFibres_flow : ∀ (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E × P → E} {c : E} (h : IsTameFieldFamily V c),
    IsContDiffAlongFibres k h.flow univ := by
  intro k
  induction k with
  | zero =>
    intro E _ _ _ V c h
    exact (IsContDiffAlongFibres.zero_iff isOpen_univ).2 h.continuous_flow.continuousOn
  | succ k ih =>
    intro E _ _ _ V c h
    refine (IsContDiffAlongFibres.succ_iff isOpen_univ).2 ⟨h.continuous_flow.continuousOn,
      fun z _ => (h.contDiff_flow z.2).differentiable (by simp) z.1, ?_⟩
    suffices hloc : ∀ z₀ : (ℝ × E) × P, ∃ O, IsOpen O ∧ z₀ ∈ O ∧
        IsContDiffAlongFibres k (fibreDeriv h.flow) O by
      refine ⟨fun z _ => ?_, fun i hi z _ => ?_⟩
      · obtain ⟨O, hO, hz, hOk⟩ := hloc z
        exact hOk.1 z hz
      · obtain ⟨O, hO, hz, hOk⟩ := hloc z
        exact ((hOk.2 i hi).continuousAt (hO.mem_nhds hz)).continuousWithinAt
    intro z₀
    obtain ⟨χ, hχ, hχc, hev⟩ := h.exists_variation z₀
    obtain ⟨O, hO, hOo, hz₀⟩ := eventually_nhds_iff.1 hev
    refine ⟨O, hOo, hz₀, ?_⟩
    set hW := h.variationField hχ hχc
    -- the cut off flow from `(x, id)`
    have hseed : IsContDiffAlongFibres k
        (fun z : (ℝ × E) × P => hW.flow ((z.1.1, (z.1.2, ContinuousLinearMap.id ℝ E)), z.2))
        univ :=
      (ih hW).comp (g := fun z : (ℝ × E) × P =>
          ((z.1.1, (z.1.2, ContinuousLinearMap.id ℝ E)) : ℝ × (E × (E →L[ℝ] E))))
        isOpen_univ isOpen_univ
        ((IsContDiffAlongFibres.of_contDiffOn isOpen_univ
          (g := fun w : ℝ × E => ((w.1, (w.2, ContinuousLinearMap.id ℝ E)) :
            ℝ × (E × (E →L[ℝ] E))))
          (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn).mono
            (subset_univ _ |>.trans (univ_prod_univ).ge))
        (mapsTo_univ _ _)
    have hpair : IsContDiffAlongFibres k (fun z => (h.flow z, h.flowDeriv z)) O :=
      (hseed.mono (subset_univ O)).congr hOo fun z hz => hO z hz
    -- the velocity
    have hV : IsContDiffAlongFibres k (fun z => V (h.flow z, z.2)) O :=
      ((h.smooth.contDiffAlongFibres k).comp hOo isOpen_univ
        (IsContDiffAlongFibres.comp (h := fun y : (E × (E →L[ℝ] E)) × P => y.1.1) hOo
          (isOpen_univ.prod isOpen_univ)
          (IsContDiffAlongFibres.of_contDiffOn isOpen_univ
            (g := fun y : E × (E →L[ℝ] E) => y.1) contDiff_fst.contDiffOn)
          hpair fun _ _ => ⟨mem_univ _, mem_univ _⟩)
        (mapsTo_univ _ _))
    let asm : E × (E × (E →L[ℝ] E)) → (ℝ × E →L[ℝ] E) := fun y =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight y.1).comp (ContinuousLinearMap.fst ℝ ℝ E) +
        y.2.2.comp (ContinuousLinearMap.snd ℝ ℝ E)
    have hasm : ContDiff ℝ k asm :=
      (((ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp
        contDiff_fst).clm_comp contDiff_const).add
          ((contDiff_snd.comp contDiff_snd).clm_comp contDiff_const)
    refine ((IsContDiffAlongFibres.of_contDiffOn isOpen_univ hasm.contDiffOn).comp hOo
      (isOpen_univ.prod isOpen_univ) (hV.prodMk hpair)
      fun _ _ => ⟨mem_univ _, mem_univ _⟩).congr hOo fun z hz => ?_
    obtain ⟨⟨t, x⟩, p⟩ := z
    have hdz : HasFDerivAt (fun w : ℝ × E => h.flow (w, p)) (fibreDeriv h.flow ((t, x), p))
        (t, x) :=
      ((h.contDiff_flow p).differentiable (by simp) _).hasFDerivAt
    refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ => ?_
    have ht : fibreDeriv h.flow ((t, x), p) (1, 0) = V (h.flow ((t, x), p), p) :=
      ((hdz.comp_hasDerivAt (f := fun u : ℝ => (u, x)) t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))) :
        HasDerivAt (fun u => h.flow ((u, x), p)) _ t).unique (h.hasDerivAt_flow x p t)
    rw [show ((dt, dx) : ℝ × E) = dt • ((1 : ℝ), (0 : E)) + ((0 : ℝ), dx) by simp, map_add,
      map_smul, ht]
    simp [asm, IsTameFieldFamily.flowDeriv]

/-- The flow of a tame family of fields is smooth along fibres in time and point together. -/
theorem IsTameFieldFamily.isSmoothAlongFibres_flow {V : E × P → E} {c : E}
    (h : IsTameFieldFamily V c) : IsSmoothAlongFibres h.flow univ :=
  isSmoothAlongFibres_iff_forall.2 fun k => isContDiffAlongFibres_flow k h

end CobordismLow.DimensionTwo
