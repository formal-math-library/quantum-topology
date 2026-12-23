/-
The curves in the moduli space of a regular segment, along positive tangents.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneTangents
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentCurve
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentHalfLineData
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPositiveNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentReadingForm
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentReadingRows
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedReading

/-!
# The curves of a regular segment

Through each point of a moduli space along a regular segment the curve of solutions turned to a
positive tangent has, at the near parameters, the positive tangent of the point there as velocity.
So the readings positive on these tangents increase along the curves and, where the segment rests,
the parameter moves along them with the sign of the increasing parameter.

## Main results

* `FarTopology.InstantonClosed.exists_segmentPositiveCurve`: the curve through a point.
* `FarTopology.InstantonClosed.exists_segmentCurves`: the curves with their readings.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}
  (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ g ∈ gaugeGroup M, ∀ B,
    IsPathSolution e F (contractionGradient H K T c r) (d.rep a) (gaugeTransform e g (d.rep z))
        B →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
          pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0)

include hF hT hρ hc hρout hFe hπ in
/-- **A positive multiple of a positive tangent is positive.** -/
theorem IsPositiveParameterTangent.pos_smul_segment {p : ℝ × C(ℝ × M, Fin 3 → ℍ[ℝ])} {τ : ℝ}
    {k : PairPath M} (h : IsPositiveParameterTangent H K T c (fun _ => F) d a z p τ k) {s : ℝ}
    (hs : 0 < s) :
    IsPositiveParameterTangent H K T c (fun _ => F) d a z p (s * τ) (s • k) := by
  obtain ⟨hkO, hker⟩ := h.pathOperator_add
  obtain ⟨hk, -, g, hg, hsol, Q, m, hfr, hpos, hsign⟩ := h
  have hsw := (hasMovingSwitchTheory_segment (H := H) (K := K) hF hT hρ hc hρout hFe hπ).switchable
    p.1 _ _ (pathForm p.2) _ _ (isEndFraming_pointFraming d (rep_mem_criticalSet d a)
      (isIrreducible_rep d a))
    (isEndFraming_pointFraming d (gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z))
      (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg))
    ⟨hsol.1, hsol.2.1, hsol.2.2.2⟩
  have hD := hsw.linear.map_smul s ⟨k, hkO⟩
  simp only [Submodule.coe_smul] at hD
  refine ⟨?_, ?_, g, hg, hsol, Q, m, hfr, ?_, hsign⟩
  · rw [← coe_sectionsSubmodule] at hk ⊢
    exact Submodule.smul_mem _ s hk
  · refine Eq.trans (funext fun t => ?_) ((congrArg (· + (s * τ) • _) hD).trans
      (by rw [mul_smul, ← smul_add, hker, smul_zero]))
    rw [pathOperator_pathOperatorAt_zero]
    simp [parametrisedLinearization, parameterColumn, sub_eq_add_neg]
  · have h1 : Q (s • k) 0 = s * Q k 0 := congrFun (hfr.2.2.2.2.1 s k hkO) (1 : Fin 2)
    rw [h1, show s * Q k 0 + m 0 * (s * τ) = s * (Q k 0 + m 0 * τ) by ring]
    exact mul_pos hs hpos

variable (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e F (contractionGradient H K T c r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hS : HasSwitchTheory P π)

include hF hT hρ hc hρout hFe hδ hM hπ hadd hreg hrest hgood hone hinv hleast hS

set_option maxHeartbeats 1600000 in
-- the moduli space unfolds slowly in the derivatives
/-- **The curve through a point, turned to a positive tangent**: near the origin its derivatives,
of the parameter and of the readings, are those of a positive tangent of the point there, and at
the origin also those of the phases. -/
theorem exists_segmentPositiveCurve (x : parametrisedModuli H K T c (fun _ => F) d a z) :
    ∃ (G : ℝ → parametrisedModuli H K T c (fun _ => F) d a z) (τ : ℝ) (k : PairPath M),
      ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧
      (∀ ε > 0, G '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      IsPositiveParameterTangent H K T c (fun _ => F) d a z x.1 τ k ∧
      HasDerivAt (fun s => (G s).1.1) τ 0 ∧
      (∀ (g : OrientedFrame o) (χ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (S : ℝ),
        Continuous χ → (∀ s, R < |s| → χ s = 0) →
        (∀ i, Continuous fun p : ℝ × M => V S p.1 i p.2) →
        (∀ s, |s| ≤ R → IsConnection (V S (κ * S + s)) ∧
          ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner g (fun i y =>
            covDeriv (F (κ * S + s)) (pathForm x.1.2 (κ * S + s)) ψ i y)
              (V S (κ * S + s)) = 0) →
        HasDerivAt (fun s => neckPhase g χ κ V S (G s).1.2)
          (-κ * ∫ s, χ s * l2Inner g (k (κ * S + s)).2 (V S (κ * S + s))) 0) ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∃ τ' k',
        IsPositiveParameterTangent H K T c (fun _ => F) d a z (G r).1 τ' k' ∧
        HasDerivAt (fun s => (G s).1.1) τ' r ∧
        ∀ (t : ℝ) (h : Form M), IsConnection h → (∀ ψ : M → ℍ[ℝ],
          ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner e (fun i y =>
            covDeriv (F t) (pathForm (G r).1.2 t) ψ i y) h = 0) →
          HasDerivAt (fun s => l2Inner e (pathForm (G s).1.2 t) h) (l2Inner e (k' t).2 h) r := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  -- every point has a curve along a positive tangent
  have hcurves : ∀ y : parametrisedModuli H K T c (fun _ => F) d a z,
      ∃ (τ : ℝ) (k : PairPath M) (G : ℝ → parametrisedModuli H K T c (fun _ => F) d a z) (q : ℝ)
        (ν : ℝ → ℝ) (β : ℝ → ℝ → Form M),
      IsPositiveParameterTangent H K T c (fun _ => F) d a z y.1 τ k ∧
      0 < q ∧ ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = y ∧
      (∀ ε > 0, G '' Ioo (-ε) ε ∈ 𝓝 y) ∧ ν 0 = q * τ ∧ Tendsto ν (𝓝 0) (𝓝 (q * τ)) ∧
      (β 0 = fun t => q • (k t).2) ∧
      (∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i y, ‖β r t i y - q • (k t).2 i y‖ ≤ ε) ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun s => (G s).1.1) (ν r) r ∧
        (∀ i, Continuous fun p : ℝ × M => β r p.1 i p.2) ∧
        (∀ (g : OrientedFrame o) t (w : Form M), IsConnection w →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner g (fun i y => covDeriv (F t) (pathForm (G r).1.2 t) ψ i y) w = 0) →
          HasDerivAt (fun s => l2Inner g (pathForm (G s).1.2 t) w) (l2Inner g (β r t) w) r) ∧
        ∀ (g : OrientedFrame o) (χ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (S : ℝ),
          Continuous χ → (∀ s, R < |s| → χ s = 0) →
          (∀ i, Continuous fun p : ℝ × M => V S p.1 i p.2) →
          (∀ s, |s| ≤ R → IsConnection (V S (κ * S + s)) ∧
            ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner g (fun i y =>
              covDeriv (F (κ * S + s)) (pathForm (G r).1.2 (κ * S + s)) ψ i y)
                (V S (κ * S + s)) = 0) →
          HasDerivAt (fun s => neckPhase g χ κ V S (G s).1.2)
            (-κ * ∫ s, χ s * l2Inner g (β r (κ * S + s)) (V S (κ * S + s))) r := by
    intro y
    obtain ⟨τ, k, hk⟩ := exists_isPositiveParameterTangent_segment hF hT hρ hc hρout hFe hδ hM hπ
      hadd hreg hrest hgood y
    obtain ⟨b, h, hhc, hh, ⟨L, hhs⟩, horth, hpos, U, hU, hinj⟩ :=
      exists_injOn_reading_parametrisedModuli hF hT hρ hc hρout hFe
        (exists_subseq_decay_of_tendsto_segment hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hone hreg
          hrest hleast hgood)
        (fun y τ k hk Q σ _ hGσ η hη _ hD _ hZ b h hhm hh hhs _ hpos =>
          exists_segmentReadingRows hF hT hρ hc hρout hFe hδ hM hπ.1 hadd hreg hrest hgood y τ k hk
            Q σ hGσ η hη hD hZ b h hhm hh hhs hpos) y hk
    obtain ⟨G, q, ν, β, hG⟩ := exists_segmentCurve hF hT hρ hc hρout hFe hδ hM hπ.1 hadd hinv
      hreg hrest hgood y hk.1 hk.2.1 hhc hh hhs horth hpos hU hinj
    exact ⟨τ, k, G, q, ν, β, hk, hG⟩
  choose τy ky Gy qy νy βy hky hq hGc hGi hG0 hGn hν0 hνt hβ0 hβn hd using hcurves
  have hsw : HasSwitchableSolutions H K T c (fun _ => F) d a z := fun r B g hg hB => by
    have h := (hasMovingSwitchTheory_segment (H := H) (K := K) hF hT hρ hc hρout hFe hπ).switchable
      r _ _ B _ _ (isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a))
      (isEndFraming_pointFraming d (gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z))
        (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg)) ⟨hB.1, hB.2.1, hB.2.2.2⟩
    rwa [pointFraming_rep d a, pointFraming_rep_gauge d z hg] at h
  set τ := τy x
  set k := ky x
  set G := Gy x
  have hcont : ∀ r ∈ Ioo (-1 : ℝ) 1, ContinuousAt G r := fun r hr =>
    (hGc x).continuousAt (Icc_mem_nhds hr.1 hr.2)
  have h0I : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have hG0t : Tendsto G (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt, G, hG0] using hcont 0 h0I
  refine ⟨G, qy x * τ, qy x • k, hGc x, hGi x, hG0 x, hGn x,
    IsPositiveParameterTangent.pos_smul_segment hF hT hρ hc hρout hFe hπ (hky x) (hq x), ?_,
    fun g χ R κ V S hχ hχs hV horth => ?_, ?_⟩
  · have h := (hd x 0 h0I).1
    rwa [hν0 x] at h
  · refine ((hd x 0 h0I).2.2.2 g χ R κ V S hχ hχs hV ((hG0 x).symm ▸ horth)).congr_deriv ?_
    rw [hβ0 x]
    rfl
  -- near the origin a test is positive on the velocity and on the positive tangent
  suffices htest : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ Ioo (-1 : ℝ) 1 ∧
      ∃ (R : parametrisedModuli H K T c (fun _ => F) d a z → ℝ) (u v : ℝ), 0 < u ∧ 0 < v ∧
        HasDerivAt (fun s => R (Gy (G r) s)) u 0 ∧ HasDerivAt (fun s => R (G s)) v r by
    filter_upwards [htest] with r ⟨hr, R, u, v, hu, hv, hRF, hRG⟩
    set y := G r
    obtain ⟨φ, hφr, hφ, hGF⟩ := exists_hasDerivAt_parameter (hGc y) (hGi y) (hG0 y)
      (hGn y 1 one_pos) (hcont r hr) R hu.ne' hRF hRG
    refine ⟨v / u * qy y * τy y, (v / u * qy y) • ky y,
      IsPositiveParameterTangent.pos_smul_segment hF hT hρ hc hρout hFe hπ (hky y)
        (mul_pos (div_pos hv hu) (hq y)), ?_, fun t h hh horth => ?_⟩
    · have h1 := (hd y 0 h0I).1
      rw [hν0 y, ← hφr] at h1
      refine ((h1.comp r hφ).congr_of_eventuallyEq (hGF.mono fun s hs => ?_)).congr_deriv (by ring)
      simp only [Function.comp_apply]
      exact congrArg (fun w => w.1.1) hs
    · have h1 := (hd y 0 h0I).2.2.1 e t h hh ((hG0 y).symm ▸ horth)
      rw [hβ0 y, ← hφr] at h1
      refine ((h1.comp r hφ).congr_of_eventuallyEq (hGF.mono fun s hs => ?_)).congr_deriv ?_
      · simp only [Function.comp_apply]
        exact congrArg (fun w => l2Inner e (pathForm w.1.2 t) h) hs
      · simp only [l2Inner, Pi.smul_apply, Prod.smul_snd, real_inner_smul_left, ← Finset.mul_sum,
          integral_const_mul]
        ring
  -- the tangents nearby
  have hnear : ∀ (t₀ : ℝ) {ε : ℝ}, 0 < ε → ∀ᶠ y in 𝓝 x, ∃ τ₁ k₁ s, 0 < s ∧
      IsPositiveParameterTangent H K T c (fun _ => F) d a z y.1 τ₁ k₁ ∧
      τy y = s * τ₁ ∧ ky y = s • k₁ ∧
      |τ₁ - τ| ≤ ε ∧ l2Inner e ((k₁ t₀).2 - (k t₀).2) ((k₁ t₀).2 - (k t₀).2) ≤ ε :=
    fun t₀ ε hε => by
      filter_upwards [eventually_isPositiveParameterTangent_near_segment hF hT hρ hc hρout hFe hδ
        hM hπ hadd hreg hrest hgood hone hinv hleast hS x (hky x) t₀ hε]
        with y ⟨τ₁, k₁, hk₁, hτ₁, hk₁n⟩
      obtain ⟨s, hs, hs₀, hs₁⟩ := hk₁.exists_pos_eq_smul hsw (hky y)
      exact ⟨τ₁, k₁, s, hs, hk₁, hs₀, hs₁, hτ₁, hk₁n⟩
  by_cases hτ : τ = 0
  swap
  · -- the parameter is a test
    have hτ2 : 0 < qy x * (τ * τ) := mul_pos (hq x) (mul_self_pos.2 hτ)
    filter_upwards [isOpen_Ioo.mem_nhds h0I, hG0t.eventually (hnear 0 (half_pos (abs_pos.2 hτ))),
      ((hνt x).const_mul τ).eventually (lt_mem_nhds
        (show 0 < τ * (qy x * τy x) by linarith [mul_left_comm τ (qy x) τ]))]
      with r hr ⟨τ₁, k₁, s, hs, _, hτy, _, hτ₁, _⟩ hνr
    have h1 : 0 < τ * τ₁ := by
      rcases lt_or_gt_of_ne hτ with h | h
      · rw [abs_of_neg h] at hτ₁
        exact mul_pos_of_neg_of_neg h (by linarith [(abs_le.1 hτ₁).2])
      · rw [abs_of_pos h] at hτ₁
        exact mul_pos h (by linarith [(abs_le.1 hτ₁).1])
    refine ⟨hr, fun y => τ * y.1.1, τ * (qy (G r) * τy (G r)), τ * νy x r, ?_, hνr, ?_,
      (hd x r hr).1.const_mul τ⟩
    · rw [hτy, show τ * (qy (G r) * (s * τ₁)) = qy (G r) * s * (τ * τ₁) by ring]
      exact mul_pos (mul_pos (hq _) hs) h1
    · have h := ((hd (G r) 0 h0I).1).const_mul τ
      rwa [hν0] at h
  -- a form moving with the point is a test
  obtain ⟨b, t₀, h₀, hh₀, horth₀, hpos₀⟩ := exists_readingForm_segment hsw (fun _ => hF)
    (fun _ => hFe) (ρ := fun r t => ρ (r, t)) (fun r t => funext (hc r t))
    (fun r => by
      obtain ⟨_, N, _, -, -, -, -, -, -, hb⟩ := exists_bound_segmentElements hρ (R := T + 1)
        (σ₀ := 0) (fun r t ht => hρout r t ht.le) r
      exact ⟨N, fun t => (hb r r (by simp) (by simp) t).1⟩) x
  have hkc : ∀ {u : PairPath M}, u ∈ sections e → ∀ t, IsConnection (u t).2 :=
    fun hu t => isConnection_snd_of_mem_sections hu t
  have hconn : ∀ y : parametrisedModuli H K T c (fun _ => F) d a z,
      IsConnection (pathForm y.1.2 t₀) := fun y =>
    (exists_isPathSolution_pathForm y).elim fun _ h => h.2.1 t₀
  obtain ⟨Q⟩ := InstantonFloer.Closed.nonempty_perturbationSpace (e := e)
  obtain ⟨ξ, hξ⟩ := exists_gradientReading_pos (F t₀) Q (hconn x) (by
    obtain ⟨g₀, hg₀, hsol⟩ := exists_isPathSolution_pathForm x
    obtain ⟨_, N, _, -, -, -, -, -, -, hb⟩ := exists_bound_segmentElements hρ (R := T + 1)
      (σ₀ := 0) (fun r t ht => hρout r t ht.le) x.1.1
    exact isIrreducible_of_contraction_start (F := fun _ => F) (r := x.1.1) hF hFe
      (ρ := fun t => ρ (x.1.1, t)) (fun t => funext (hc x.1.1 t))
      (fun t => (hb x.1.1 x.1.1 (by simp) (by simp) t).1) (isConnection_rep d a)
      (isConnection_gaugeTransform e hg₀ (isConnection_rep d z)) (isIrreducible_rep d a) hsol t₀)
    (hkc (hky x).1 t₀) (by
      rintro ⟨ψ, hψ, -, hψe⟩
      have h := hpos₀ _ _ (hky x)
      rw [show τy x = 0 from hτ, mul_zero, zero_add, hψe] at h
      exact h.ne' (horth₀ ψ hψ))
  set γ := fun y : parametrisedModuli H K T c (fun _ => F) d a z =>
    gradientReading Q.toPerturbationFamily (F t₀) ξ (pathForm y.1.2 t₀)
  have hγc := fun y => isConnection_gradientReading Q.toPerturbationFamily (F t₀) ξ (hconn y)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∀ x a b, |(F t₀).transition e x a b| ≤ Λ := by
    choose C hC using fun p : Fin 3 × Fin 3 =>
      (isCompact_univ (X := M)).exists_bound_of_continuousOn
      (contMDiff_transition (F t₀) e p.1 p.2).continuous.continuousOn
    exact ⟨∑ p, |C p|, fun x a b => ((hC (a, b) x (mem_univ x)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun p => |C p|) (fun p _ => abs_nonneg _)
        (Finset.mem_univ (a, b)))⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound_gradientReading Q.toPerturbationFamily ξ Λ
  have hγb : ∀ y, ∀ i p, ‖γ y i p‖ ≤ C := fun y => (hC _ hΛ _ (hconn y)).1
  have hγn : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ i p, ‖γ y i p - γ x i p‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_iteratedDeriv_near_segment hF hT hρ hc hρout hFe hδ hM hπ hadd hinv
      hone hreg hrest hleast hgood x [] (show 0 < ε / (C + 1) by positivity)] with y hy i p
    have h1 := ((hC _ hΛ _ (hconn x)).2 (pathForm y.1.2 t₀ - pathForm x.1.2 t₀) (ε / (C + 1))
      ((hconn y).sub (hconn x)) (by positivity) fun i p => hy t₀ i p).1 i p
    rw [add_sub_cancel] at h1
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set Z := l2Inner e (k t₀).2 (γ x)
  have hZ : 0 < Z := hξ
  have hA := tendsto_l2Inner_of_norm_sub_le (e := e) (hkc (hky x).1 t₀) (hγc x)
    (.of_forall fun _ : parametrisedModuli H K T c (fun _ => F) d a z => hkc (hky x).1 t₀)
    (.of_forall hγc) (fun ε hε => .of_forall fun _ i p => by simp [hε.le]) hγn
  have hN := tendsto_l2Inner_of_norm_sub_le (e := e) (hγc x) (hγc x) (.of_forall hγc)
    (.of_forall hγc) hγn hγn
  set W := √(l2Inner e (γ x) (γ x) + 1)
  have hlin : ∀ {u v w : Form M}, (∀ i, Continuous (u i)) → (∀ i, Continuous (v i)) →
      (∀ i, Continuous (w i)) → l2Inner e (u - v) w = l2Inner e u w - l2Inner e v w :=
    fun {u v w} hu hv hw => by
      rw [show u - v = (1 : ℝ) • u + (-1 : ℝ) • v by module,
        l2Inner_add_smul_left e hu hv hw]
      ring
  have hscale : ∀ (p : ℝ) (u w : Form M), l2Inner e (p • u) w = p * l2Inner e u w := fun p u w => by
    simp [l2Inner, inner_smul_left, ← Finset.mul_sum, integral_const_mul]
  set vol := (Manifold.frameVolume e.toFun).real univ
  set η := (Z / (4 * (W + 1))) ^ 2
  filter_upwards [isOpen_Ioo.mem_nhds h0I, hG0t.eventually (hnear t₀ (show 0 < η by positivity)),
    hG0t.eventually (hA.eventually (lt_mem_nhds (show Z * (3 / 4) < Z by linarith))),
    hG0t.eventually (hN.eventually (gt_mem_nhds (lt_add_one _))),
    hβn x (qy x * (Z / (4 * (3 * (C + 1) * vol + 1))))
      (mul_pos (hq x) (by positivity))] with r hr ⟨τ₁, k₁, s, hs, hk₁, _, hky₁, _, hk₁n⟩ hAy hNy hβr
  set y := G r
  have hγy : ∀ i, Continuous (γ y i) := fun i => (hγc y i).1.continuous
  have hkk := fun i => (hkc (hky x).1 t₀ i).1.continuous
  have h1 : 0 < l2Inner e (k₁ t₀).2 (γ y) := by
    have h1 : |l2Inner e (k₁ t₀).2 (γ y) - l2Inner e (k t₀).2 (γ y)| ≤ Z / (4 * (W + 1)) * W := by
      rw [← hlin (fun i => (hkc hk₁.1 t₀ i).1.continuous) hkk hγy]
      refine (abs_l2Inner_le_sqrt_mul ((hkc hk₁.1 t₀).sub (hkc (hky x).1 t₀)) (hγc y)).trans
        (mul_le_mul ?_ (Real.sqrt_le_sqrt hNy.le) (Real.sqrt_nonneg _) (by positivity))
      rw [← Real.sqrt_sq (show 0 ≤ Z / (4 * (W + 1)) by positivity)]
      exact Real.sqrt_le_sqrt hk₁n
    have h2 : Z / (4 * (W + 1)) * W ≤ Z / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_nonneg (l2Inner e (γ x) (γ x) + 1)]
    linarith [(abs_le.1 h1).1]
  obtain ⟨-, hβc, hread, -⟩ := hd x r hr
  have h2 : 0 < l2Inner e (βy x r t₀) (γ y) := by
    have hβ' : ∀ i, Continuous (βy x r t₀ i) := fun i =>
      (hβc i).comp (Continuous.prodMk_right t₀)
    have hqk : ∀ i, Continuous ((qy x • (k t₀).2) i) := fun i => (hkk i).const_smul (qy x)
    have h1 : |l2Inner e (βy x r t₀) (γ y) - qy x * l2Inner e (k t₀).2 (γ y)| ≤ qy x * (Z / 4) := by
      rw [← hscale, ← hlin hβ' hqk hγy]
      refine (abs_l2Inner_le (R := C + 1) (mul_pos (hq x) (by positivity)).le
        (fun i p => hβr t₀ i p)
        fun i p => (hγb y i p).trans (le_add_of_nonneg_right zero_le_one)).trans ?_
      rw [show ∀ ε : ℝ, 3 * (qy x * ε) * (C + 1) * vol = qy x * (ε * (3 * (C + 1) * vol))
        from fun ε => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (hq x).le
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show 0 ≤ vol from measureReal_nonneg]
    nlinarith [(abs_le.1 h1).1, hq x]
  have horth : ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (fun i p => covDeriv (F t₀) (pathForm y.1.2 t₀) ψ i p) (γ y) = 0 :=
    fun ψ hψ => l2Inner_covDeriv_gradientReading Q.toPerturbationFamily (F t₀) ξ (hconn y) hψ
  refine ⟨hr, fun p => l2Inner e (pathForm p.1.2 t₀) (γ y),
    qy y * (s * l2Inner e (k₁ t₀).2 (γ y)), _, mul_pos (hq y) (mul_pos hs h1), h2, ?_,
    hread e t₀ _ (hγc y) horth⟩
  refine ((hd y 0 h0I).2.2.1 e t₀ _ (hγc y) ((hG0 y).symm ▸ horth)).congr_deriv ?_
  rw [hβ0 y, hky₁]
  simp only [Pi.smul_apply, Prod.smul_snd, hscale]
  rfl

/-- **The curves of a regular segment**: at each point a curve along positive tangents, with
readings that increase along them and with the parameter moving as its increase where the segment
rests. -/
theorem exists_segmentCurves :
    ∃ (curve : parametrisedModuli H K T c (fun _ => F) d a z → ℝ →
        parametrisedModuli H K T c (fun _ => F) d a z)
      (reading : parametrisedModuli H K T c (fun _ => F) d a z →
        parametrisedModuli H K T c (fun _ => F) d a z → ℝ),
      (∀ x, reading x x = 0) ∧ (∀ x, ContinuousOn (curve x) (Icc (-1) 1)) ∧
      (∀ x, InjOn (curve x) (Icc (-1) 1)) ∧ (∀ x, curve x 0 = x) ∧
      (∀ x η, 0 < η → η ≤ 1 → curve x '' Ioo (-η) η ∈ 𝓝 x) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ),
        ∃ q > 0, HasDerivAt (fun u => reading (curve x r) (curve x u)) q r) ∧
      (∀ x : parametrisedModuli H K T c (fun _ => F) d a z, x.1.1 ∉ Icc (1 / 4 : ℝ) (3 / 4) →
        ∀ h ∈ gaugeGroup M, ∀ B,
        IsPathSolution e F (contractionGradient H K T c x.1.1) (d.rep a)
          (gaugeTransform e h (d.rep z)) B →
        (∀ t y i, x.1.2 (t, y) i = B t i y) → ∀ σ,
        IsParameterSign e
          (fun t => pathOperatorAt e F (contractionGradient H K T c x.1.1) t (B t))
          (parameterColumn e (fun _ => F) (contractionGradient H K T c) x.1.1 B)
          (d.framing a) ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) 1 0 σ →
        ∃ q, HasDerivAt (fun u => (curve x u).1.1) q 0 ∧ (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) ∧
      AreSegmentTangentsPositive curve := by
  have hsw : HasSwitchableSolutions H K T c (fun _ => F) d a z := fun r B g hg hB => by
    have h := (hasMovingSwitchTheory_segment (H := H) (K := K) hF hT hρ hc hρout hFe hπ).switchable
      r _ _ B _ _ (isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a))
      (isEndFraming_pointFraming d (gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z))
        (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg)) ⟨hB.1, hB.2.1, hB.2.2.2⟩
    rwa [pointFraming_rep d a, pointFraming_rep_gauge d z hg] at h
  choose G τ k hGc hGi hG0 hGn hk hτ hphase hcurve using exists_segmentPositiveCurve hF hT hρ hc
    hρout hFe hδ hM hπ hadd hreg hrest hgood hone hinv hleast hS
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_parameterReading G (exists_readingForm_segment hsw (fun _ => hF)
    (fun _ => hFe) (ρ := fun r t => ρ (r, t)) (fun r t => funext (hc r t)) fun r => by
      obtain ⟨_, N, _, -, -, -, -, -, -, hb⟩ := exists_bound_segmentElements hρ (R := T + 1)
        (σ₀ := 0) (fun r t ht => hρout r t ht.le) r
      exact ⟨N, fun t => (hb r r (by simp) (by simp) t).1⟩) hcurve
  refine ⟨G, ℓ, hℓ0, hGc, hGi, hG0, fun x η hη _ => hGn x η hη, hℓ,
    fun x hx h hh B hB hxB σ hσ => exists_parameter_deriv hsw (hG0 x) (hk x) (hτ x) ?_ hh hB hxB hσ,
    fun x => ⟨τ x, k x, (hk x).1, (hk x).2.1, fun g hg hsol => ?_, hphase x⟩⟩
  · have hcd : ∀ t, Differentiable ℝ fun s => ρ (s, t) := fun t =>
      (hρ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
    have hev : ∀ {l u : ℝ}, Ioo l u ⊆ Ioo (0 : ℝ) 1 → (∀ s ∈ Ioo l u, s ∉ Ioo (1 / 4 : ℝ) (3 / 4)) →
        x.1.1 ∈ Ioo l u → ∀ᶠ s in 𝓝 x.1.1, c s = c x.1.1 := fun hsub hout hmem => by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
      funext t i
      rw [hc, hc, (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (hcd t).differentiableOn (fun u hu => hrest u (hsub hu) (hout u hu) t) hs hmem :
          ρ (s, t) = ρ (x.1.1, t))]
    rcases not_and_or.1 hx with hlt | hgt
    · rw [not_le] at hlt
      filter_upwards [hev (l := 0) (u := 1 / 4) (fun s hs => ⟨hs.1, hs.2.trans (by norm_num)⟩)
        (fun s hs h => lt_asymm h.1 hs.2) ⟨x.2.1.1, hlt⟩, Iio_mem_nhds hlt] with s hs hs'
      exact ⟨rfl, contractionGradient_congr H K
        (by rw [contractionStep_of_le (le_of_lt hs'), contractionStep_of_le hlt.le]) hs⟩
    · rw [not_le] at hgt
      filter_upwards [hev (l := 3 / 4) (u := 1) (fun s hs => ⟨lt_trans (by norm_num) hs.1, hs.2⟩)
        (fun s hs h => lt_asymm h.2 hs.1) ⟨hgt, x.2.1.2⟩, Ioi_mem_nhds hgt] with s hs hs'
      exact ⟨rfl, contractionGradient_congr H K
        (by rw [contractionStep_of_ge (le_of_lt hs'), contractionStep_of_ge hgt.le]) hs⟩
  · obtain ⟨-, -, g', hg', hsol', hs'⟩ := hk x
    have ht : (d.framing z).transport (gaugeConj g') (gaugeConj g'⁻¹) =
        (d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹) :=
      transport_eq_of_isPathSolution (F := fun _ => F) hg' hg hsol' hsol
    rw [← ht]
    exact hs'

end FarTopology.InstantonClosed

end
