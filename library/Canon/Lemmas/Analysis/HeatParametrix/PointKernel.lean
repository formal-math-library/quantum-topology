/-
The heat parametrix of a family of operators, read at one centre.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Asymptotics
import Canon.Lemmas.Analysis.HeatParametrix.Expansion
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The parametrix at a centre

The parametrix of a family of operators has coefficients continuous in the centre.  Read at one
centre it can be differentiated in time under the integral sign against a function continuous
where the cutoff lives, its time derivative is the residual less the operator at that centre, it
tends to the delta function, and the quadratic expressions that kill total degree three are
bounded, and have the limit given by the symbols, uniformly in the centre.
-/

open Finset MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ F] in
/-- A function continuous on a closed ball agrees there with a bounded continuous function. -/
theorem exists_continuous_eqOn_closedBall {R : ℝ} (hR : 0 < R) {g : (Fin d → ℝ) → F}
    (hg : ContinuousOn g (Metric.closedBall 0 R)) :
    ∃ g' : (Fin d → ℝ) → F, Continuous g' ∧ Set.EqOn g' g (Metric.closedBall 0 R) ∧
      ∃ M, ∀ z, ‖g' z‖ ≤ M := by
  set p := fun z : Fin d → ℝ => (R / max R ‖z‖) • z
  have hpos : ∀ z : Fin d → ℝ, 0 < max R ‖z‖ := fun z => lt_max_of_lt_left hR
  have hp : Continuous p := (continuous_const.div (continuous_const.max continuous_norm)
    fun z => (hpos z).ne').smul continuous_id
  have hmem : ∀ z, p z ∈ Metric.closedBall (0 : Fin d → ℝ) R := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR (hpos z)),
      div_mul_eq_mul_div, div_le_iff₀ (hpos z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin d → ℝ) R).exists_bound_of_continuousOn hg
  refine ⟨g ∘ p, hg.comp_continuous hp hmem, fun z hz => ?_, M, fun z => hM _ (hmem z)⟩
  rw [mem_closedBall_zero_iff] at hz
  simp [p, max_eq_left hz, div_self hR.ne']

/-- A bilinear expression in a value of the algebra and a function that is replaced by one equal
on the support of the cutoff. -/
theorem apply_smul_congr (L : A →L[ℝ] F →L[ℝ] V) {χ : (Fin d → ℝ) → ℝ} {R : ℝ}
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) {g g' : (Fin d → ℝ) → F}
    (hgg : Set.EqOn g' g (Metric.closedBall 0 R)) (y : A) (z : Fin d → ℝ) :
    L (χ z • y) (g z) = L (χ z • y) (g' z) := by
  by_cases hz : χ z = 0
  · simp [hz]
  · rw [hgg (hsupp (subset_tsupport χ hz))]

/-- The time derivative at a centre is the residual less the operator at that centre. -/
theorem Jet.timeDeriv_apply_eq (J : Jet C(X, A) d) (N : ℕ) {χ : (Fin d → ℝ) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (a : (Fin d → ℝ) → Fin d → Fin d → C(X, A))
    (b : (Fin d → ℝ) → Fin d → C(X, A)) (c : (Fin d → ℝ) → C(X, A)) (s : ℝ) (z : Fin d → ℝ)
    (x : X) :
    (χ z • J.timeDeriv N s z) x = J.residual N χ a b c s z x
      - opApply (fun i j => a z i j x) (fun i => b z i x) (c z x)
          (fun y => J.approx N χ s y x) z := by
  have h := map_opApply (ContinuousMap.evalCLM ℝ x : C(X, A) →L[ℝ] A) (fun _ _ => rfl) (a z) (b z)
    (c z) (J.contDiff_approx N hχ s) z
  rw [eq_sub_iff_add_eq]
  rw [show opApply (fun i j => a z i j x) (fun i => b z i x) (c z x) (fun y => J.approx N χ s y x) z
    = opApply (a z) (b z) (c z) (J.approx N χ s) z x from h.symm]
  rfl

/-- The parametrix at a centre paired with a function continuous on the ball is differentiable in
time, the derivative being the pairing with the time derivative, which is integrable. -/
theorem Jet.hasDerivAt_integral_approx_apply [CompleteSpace V] (J : Jet C(X, A) d) (N : ℕ)
    {χ : (Fin d → ℝ) → ℝ} (hχ : Continuous χ) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (L : A →L[ℝ] F →L[ℝ] V) {g : (Fin d → ℝ) → F}
    (hg : ContinuousOn g (Metric.closedBall 0 R)) (x : X) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => L ((χ z • J.timeDeriv N (Real.sqrt t) z) x) (g z)) ∧
      HasDerivAt (fun r => ∫ z, L (J.approx N χ (Real.sqrt r) z x) (g z))
        (∫ z, L ((χ z • J.timeDeriv N (Real.sqrt t) z) x) (g z)) t := by
  obtain ⟨g', hg', hgg, -⟩ := exists_continuous_eqOn_closedBall hR hg
  set ev : C(X, A) →L[ℝ] A := ContinuousMap.evalCLM ℝ x
  have e1 : ∀ (s : ℝ) z, L (J.approx N χ s z x) (g z) = L (J.approx N χ s z x) (g' z) := fun s z =>
    apply_smul_congr L hsupp hgg (ev (J.kernel N s z)) z
  have e2 : ∀ (s : ℝ) z, L ((χ z • J.timeDeriv N s z) x) (g z)
      = L ((χ z • J.timeDeriv N s z) x) (g' z) := fun s z =>
    apply_smul_congr L hsupp hgg (ev (J.timeDeriv N s z)) z
  simp only [e1, e2]
  set F₀ : ℝ → (Fin d → ℝ) → V := fun r z => L (ev (J.approx N χ (Real.sqrt r) z)) (g' z)
  set F₁ : ℝ → (Fin d → ℝ) → V := fun r z =>
    L (ev (χ z • J.timeDeriv N (Real.sqrt r) z)) (g' z)
  have hc₀ : ∀ {r : ℝ} (z), 0 < r → ContinuousAt (fun q : ℝ × (Fin d → ℝ) => F₀ q.1 q.2) (r, z) :=
    fun {r} z hr => by
    have h1 : ContinuousAt (fun q : ℝ × (Fin d → ℝ) => J.approx N χ (Real.sqrt q.1) q.2) (r, z) :=
      (J.continuousAt_approx N hχ (Real.sqrt_pos.2 hr).ne' z).comp (x := (r, z))
        (f := fun q : ℝ × (Fin d → ℝ) => (Real.sqrt q.1, q.2))
        ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd).continuousAt
    exact (L.continuous.continuousAt.comp (ev.continuous.continuousAt.comp h1)).clm_apply
      (hg'.comp continuous_snd).continuousAt
  have hc₁ : ∀ {r : ℝ} (z), 0 < r → ContinuousAt (fun q : ℝ × (Fin d → ℝ) => F₁ q.1 q.2) (r, z) :=
    fun {r} z hr => by
    have h1 : ContinuousAt
        (fun q : ℝ × (Fin d → ℝ) => χ q.2 • J.timeDeriv N (Real.sqrt q.1) q.2) (r, z) :=
      (hχ.comp continuous_snd).continuousAt.smul
        ((J.continuousAt_timeDeriv N (Real.sqrt_pos.2 hr).ne' z).comp (x := (r, z))
          (f := fun q : ℝ × (Fin d → ℝ) => (Real.sqrt q.1, q.2))
          ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd).continuousAt)
    exact (L.continuous.continuousAt.comp (ev.continuous.continuousAt.comp h1)).clm_apply
      (hg'.comp continuous_snd).continuousAt
  have hslice : ∀ {f : ℝ → (Fin d → ℝ) → V},
      (∀ {r : ℝ} (z), 0 < r → ContinuousAt (fun q : ℝ × (Fin d → ℝ) => f q.1 q.2) (r, z)) →
      ∀ r, 0 < r → Continuous (f r) := fun hf r hr =>
    continuous_iff_continuousAt.2 fun z => (hf z hr).comp (x := z) (f := fun w => (r, w))
      (Continuous.prodMk_right r).continuousAt
  have hzero : ∀ r z, z ∉ tsupport χ → F₀ r z = 0 ∧ F₁ r z = 0 := fun r z hz => by
    simp [F₀, F₁, Jet.approx, image_eq_zero_of_notMem_tsupport hz]
  set K := Metric.closedBall (0 : Fin d → ℝ) R
  have hint : ∀ {f : ℝ → (Fin d → ℝ) → V}, (∀ r, 0 < r → Continuous (f r)) →
      (∀ r z, z ∉ tsupport χ → f r z = 0) → ∀ r, 0 < r → Integrable (f r) := fun hf hf0 r hr =>
    (hf r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin d → ℝ) R)
      fun z hz => hsupp (by_contra fun hn => hz (hf0 r z hn)))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Fin d → ℝ) R)
    ).exists_bound_of_continuousOn (f := fun q : ℝ × (Fin d → ℝ) => F₁ q.1 q.2)
    (s := Set.Icc (t / 2) (2 * t) ×ˢ Metric.closedBall 0 R)
    fun q hq => (hc₁ q.2 ((half_pos ht).trans_le hq.1.1)).continuousWithinAt
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F₀) (F' := F₁)
    (bound := K.indicator fun _ => max B 0) (s := Set.Icc (t / 2) (2 * t))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_
    (hint (hslice hc₀) (fun r z hz => (hzero r z hz).1) t ht)
    ((hslice hc₁ t ht).aestronglyMeasurable) (Eventually.of_forall fun z r hr => ?_)
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall (0 : Fin d → ℝ) R).measure_lt_top.ne))
    (Eventually.of_forall fun z r hr => ?_)
  · filter_upwards [lt_mem_nhds ht] with r hr
    exact (hslice hc₀ r hr).aestronglyMeasurable
  · by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz]
      exact (hB (r, z) ⟨hr, hz⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hz, (hzero r z fun h => hz (hsupp h)).2, norm_zero]
  · exact ((L.comp ev).flip (g' z)).hasFDerivAt.comp_hasDerivAt r
      (J.hasDerivAt_approx N χ ((half_pos ht).trans_le hr.1) z)

/-- **The initial condition at a centre.** -/
theorem Jet.tendsto_integral_approx_apply [CompleteSpace V] (J : Jet C(X, A) d) (N : ℕ)
    {χ : (Fin d → ℝ) → ℝ} (hχ : Continuous χ) {M : ℝ} (hχM : ∀ z, |χ z| ≤ M) (hχ0 : χ 0 = 1)
    {R : ℝ} (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (L : A →L[ℝ] F →L[ℝ] V)
    {g : (Fin d → ℝ) → F} (hg : ContinuousOn g (Metric.closedBall 0 R)) (x : X) :
    Tendsto (fun t => ∫ z, L (J.approx N χ (Real.sqrt t) z x) (g z)) (𝓝[>] 0)
      (𝓝 (L 1 (g 0))) := by
  obtain ⟨g', hg', hgg, M', hM'⟩ := exists_continuous_eqOn_closedBall hR hg
  set ev : C(X, A) →L[ℝ] A := ContinuousMap.evalCLM ℝ x
  have e1 : ∀ (s : ℝ) z, L (J.approx N χ s z x) (g z) = L (J.approx N χ s z x) (g' z) := fun s z =>
    apply_smul_congr L hsupp hgg (ev (J.kernel N s z)) z
  simp only [e1]
  rw [← hgg (Metric.mem_closedBall_self hR.le)]
  refine (J.tendsto_integral_approx N hχ hχM hχ0 (L.comp ev) hg'.stronglyMeasurable hM'
    hg'.continuousAt).comp ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t => Real.sqrt_pos.2⟩
  simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A bilinear map on the values at a centre, on functions of the centre. -/
def bilinearAt (L : A →L[ℝ] A →L[ℝ] V) (x : X) : C(X, A) →L[ℝ] C(X, A) →L[ℝ] V :=
  L.bilinearComp (ContinuousMap.evalCLM ℝ x) (ContinuousMap.evalCLM ℝ x)

/-- A bilinear map precomposed with a contraction has no larger norm. -/
theorem norm_bilinearComp_self_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : A →L[ℝ] A →L[ℝ] V) (f : E →L[ℝ] A) (hf : ∀ u, ‖f u‖ ≤ ‖u‖) :
    ‖L.bilinearComp f f‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg L) fun u v => (L.le_opNorm₂ (f u) (f v)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hf u) (norm_nonneg L)) (hf v) (norm_nonneg _)
      (by positivity))

/-- **The quadratic bound at all centres.** -/
theorem Jet.IsFiltered.exists_norm_integral_approx_approx_apply_le {J : Jet C(X, A) d}
    {G : ℕ → Submodule ℝ A} (hF : J.IsFiltered fun k => pointwise (G k)) (N : ℕ)
    {χ : (Fin d → ℝ) → ℝ} (hχ : Continuous χ) {M : ℝ} (hχM : ∀ z, |χ z| ≤ M) (M' : ℝ)
    (L : A →L[ℝ] A →L[ℝ] ℝ)
    (hL : ∀ i j : ℕ, i + j ≤ 3 → ∀ u ∈ G i, ∀ v ∈ G j, L u v = 0) :
    ∃ K : ℝ, ∀ (x : X) (ρ : (Fin d → ℝ) → ℝ), StronglyMeasurable ρ → (∀ z, |ρ z| ≤ M') →
      ∀ s : ℝ, 0 < s → s ≤ 1 → |s ^ ((d : ℤ) - 4) *
        ∫ z, ρ z * L (J.approx N χ s z x) (J.approx N χ s z x)| ≤ K := by
  obtain ⟨K, hK, hb⟩ := hF.exists_norm_integral_approx_approx_le N hχ hχM M'
  exact ⟨K * ‖L‖, fun x ρ hρ hρM s h0 h1 => (hb (bilinearAt L x)
    (fun i j hij f hf g hg => hL i j hij _ (hf x) _ (hg x)) ρ hρ hρM s h0 h1).trans
      (mul_le_mul_of_nonneg_left (norm_bilinearComp_self_le L (ContinuousMap.evalCLM ℝ x)
        fun f => ContinuousMap.norm_coe_le_norm f x) hK)⟩

/-- **The quadratic limit at a centre.** -/
theorem Jet.HasSymbols.tendsto_integral_approx_approx_apply {J : Jet C(X, A) d}
    {G : ℕ → Submodule ℝ A} {E : C(X, A)} {B Q : Fin d → Fin d → C(X, A)}
    (hS : J.HasSymbols (fun k => pointwise (G k)) E B Q) {N : ℕ} (hN : 4 ≤ N)
    {χ : (Fin d → ℝ) → ℝ} (hχ : Continuous χ) {M : ℝ} (hχM : ∀ z, |χ z| ≤ M) (hχ0 : χ 0 = 1)
    {ρ : (Fin d → ℝ) → ℝ} (hρ : StronglyMeasurable ρ) {M' : ℝ} (hρM : ∀ z, |ρ z| ≤ M')
    (hρ0 : ContinuousAt ρ 0) (hρ1 : ρ 0 = 1) (L : A →L[ℝ] A →L[ℝ] ℝ)
    (hL : ∀ i j : ℕ, i + j ≤ 3 → ∀ u ∈ G i, ∀ v ∈ G j, L u v = 0) (x : X) :
    Tendsto (fun s => s ^ ((d : ℤ) - 4) *
        ∫ z, ρ z * L (J.approx N χ s z x) (J.approx N χ s z x)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt (8 * Real.pi))⁻¹ ^ d *
        (L 1 ((2⁻¹ : ℝ) • (E x * E x) - (2 / 3 : ℝ) • ∑ i, Q i i x)
          + L ((2⁻¹ : ℝ) • (E x * E x) - (2 / 3 : ℝ) • ∑ i, Q i i x) 1 + L (E x) (E x)))) := by
  refine (hS.tendsto_integral_approx_approx hN hχ hχM hχ0 hρ hρM hρ0 hρ1 (bilinearAt L x)
    fun i j hij f hf g hg => hL i j hij _ (hf x) _ (hg x)).trans (le_of_eq (congrArg 𝓝 ?_))
  simp [bilinearAt]

end HeatParametrix
