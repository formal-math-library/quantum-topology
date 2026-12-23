/-
The linearised equation at a section of a disc in a frame that is standard at the ends.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FloerAnalysis.CR.ModelTerm
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.LinearisationOperator
import Canon.Lemmas.FloerAnalysis.TR.LinearisedFredholm
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The linearised equation in a frame

Let `Q` be a smooth frame over a chart family that does not depend on `t` near the ends, keeps the
real vectors on the edges and carries there the linearised term of order zero to `i φ`.  At a
smooth section `ξ` that decays with its first derivative, the frame `x ↦ Q (x, ξ x)` conjugates the
linearised equation to `∂_s + J ∂_t + A` with `J = Q⁻¹ a Q` and with `A` tending to `i φ±`.

## Main definitions and results

* `FloerAnalysis.TR.framedLead Φ J Q ξ`: the structure `Q⁻¹ a Q` along the section.
* `FloerAnalysis.TR.exists_framed_strip`: the conjugation, for coefficients of the strip equation.
* `FloerAnalysis.TR.exists_framed_linearisation`: the conjugation, for one path.
-/

open scoped Manifold ENNReal ContDiff Topology
open MeasureTheory Set Metric Filter HeegaardFloer

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FloerAnalysis.TR

open Gauge

variable {d : ℕ}

/-- A map near a continuous function of `s`, uniformly in `s` as `t` tends along `l`, tends to
its value. -/
theorem tendsto_of_uniform_end {W : Type*} [NormedAddCommGroup W] {f : ℝ × ℝ → W} {g : ℝ → W}
    {l : Filter ℝ} (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖f (s, t) - g s‖ ≤ ε) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Tendsto f ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (g s)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [((hg s hs).eventually (ball_mem_nhds (g s) (half_pos hε))).prod_inl l,
    (eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl l,
    (h (ε / 3) (by positivity)).prod_inr (𝓝[Icc (0 : ℝ) 1] s)] with x h₁ h₂ h₃
  have h₄ := h₃ x.1 h₂
  rw [← dist_eq_norm] at h₄
  linarith [dist_triangle (f x) (g x.1) (g s)]

/-- A continuous field along a section that tends to zero has as limits its values at zero. -/
theorem tendsto_comp_section {W : Type*} [TopologicalSpace W] {g : ℝ × (Fin d → ℂ) → W} {r : ℝ}
    (hr : 0 ≤ r) (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r))
    {u : ℝ × ℝ → Fin d → ℂ} (hu : ∀ x, ‖u x‖ ≤ r) {l : Filter ℝ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hl : Tendsto u ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0)) :
    Tendsto (fun x => g (x.1, u x)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (g (s, 0))) := by
  refine (hg (s, 0) ⟨hs, mem_closedBall_self hr⟩).tendsto.comp (f := fun x => (x.1, u x))
    (tendsto_nhdsWithin_iff.2 ⟨(tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds hl, ?_⟩)
  filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl l]
    with x hx using ⟨hx, mem_closedBall_zero_iff.2 (hu x)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a field along a section. -/
theorem hasFDerivWithinAt_comp_section {g : ℝ × (Fin d → ℂ) → E} {r : ℝ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r)) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : ∀ x, ‖u x‖ ≤ r) (hs : ContDiffOn ℝ ∞ u strip) {x : ℝ × ℝ} (hx : x ∈ strip) :
    HasFDerivWithinAt (fun y => g (y.1, u y))
      ((fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) (x.1, u x)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ u strip x))) strip x :=
  ((hg.differentiableOn (by simp)) (x.1, u x)
    ⟨hx.1, mem_closedBall_zero_iff.2 (hu x)⟩).hasFDerivWithinAt.comp x
    (hasFDerivAt_fst.hasFDerivWithinAt.prodMk
      ((hs.differentiableOn (by simp)) x hx).hasFDerivWithinAt)
    fun y hy => show (y.1, u y) ∈ _ ×ˢ _ from ⟨hy.1, mem_closedBall_zero_iff.2 (hu y)⟩

/-- The limits of a field along a section and of its derivative, where the field does not depend
on `t` on an open set of times of the filter. -/
theorem tendsto_field_section {Q : (ℝ × ℝ) × (Fin d → ℂ) → E} {g : ℝ × (Fin d → ℂ) → E} {r : ℝ}
    (hr : 0 < r) (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r))
    {u : ℝ × ℝ → Fin d → ℂ} (hu : ∀ x, ‖u x‖ ≤ r) (hs : ContDiffOn ℝ ∞ u strip) {l : Filter ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hUl : U ∈ l)
    (hQg : ∀ s : ℝ, ∀ t ∈ U, ∀ v, Q ((s, t), v) = g (s, v)) {s : ℝ} (hs₀ : s ∈ Icc (0 : ℝ) 1)
    (h0 : Tendsto u ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0))
    (h1 : Tendsto (fderivWithin ℝ u strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0)) :
    Tendsto (fun x => Q (x, u x)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (g (s, 0))) ∧
      Tendsto (fderivWithin ℝ (fun x => Q (x, u x)) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l)
        (𝓝 ((fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) (s, 0)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0))) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin d → ℂ) r) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_convex (convex_closedBall 0 r)
      ((nonempty_ball.2 hr).mono ball_subset_interior_closedBall))
  have hUx : ∀ᶠ x : ℝ × ℝ in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ l, x.2 ∈ U ∧ x.1 ∈ Icc (0 : ℝ) 1 :=
    (Filter.Eventually.prod_inr (p := (· ∈ U)) hUl _).and
      ((eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl l)
  refine ⟨(tendsto_comp_section hr.le hg.continuousOn hu hs₀ h0).congr' ?_, ?_⟩
  · filter_upwards [hUx] with x hx using (hQg x.1 x.2 hx.1 _).symm
  refine (tendsto_clm_comp (tendsto_comp_section hr.le
    (hg.continuousOn_fderivWithin hud (by simp)) hu hs₀ h0)
    (tendsto_clm_prod tendsto_const_nhds h1)).congr' ?_
  filter_upwards [hUx] with x hx
  have hxs : x ∈ strip := ⟨hx.2, trivial⟩
  have hev : (fun y => Q (y, u y)) =ᶠ[𝓝[strip] x] fun y => g (y.1, u y) := by
    filter_upwards [nhdsWithin_le_nhds ((hU.preimage continuous_snd).mem_nhds hx.1)] with y hy
    exact hQg y.1 y.2 hy _
  exact ((hasFDerivWithinAt_comp_section hg hu hs hxs).congr_of_eventuallyEq hev
    (hQg x.1 x.2 hx.1 _)).fderivWithin (uniqueDiffOn_strip x hxs) |>.symm

/-- The limit of the gauged term at an end. -/
theorem ringInverse_comp_eq {q : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hq : IsUnit q)
    {M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {N : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ v, M v = q (N v)) : (Ring.inverse q).comp M = N := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, h, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, Ring.inverse_mul_cancel _ hq]
  rfl

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The leading coefficient of the linearised equation in the frame `Q` along the section. -/
def framedLead (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (Q : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ξ : StripSections d p)
    (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (Q (x, CR.rep ξ x)) * GLUB.chartA Φ J (x, CR.rep ξ x) * Q (x, CR.rep ξ x)

/-- A map continuous on the strip with limits at every point of both ends is bounded. -/
theorem exists_bound_of_tendsto_ends {W : Type*} [NormedAddCommGroup W] {f : ℝ × ℝ → W}
    {gp gm : ℝ → W} (hf : ContinuousOn f strip)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto f ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atTop) (𝓝 (gp s)))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto f ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 (gm s))) :
    ∃ C, ∀ x ∈ strip, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_of_ends (K := Icc (0 : ℝ) 1) isCompact_Icc hf hp hm
  exact ⟨C, fun x hx => hC x.1 hx.1 x.2⟩

/-- The derivatives of the coefficient of order zero at the static zero section. -/
theorem hasFDerivAt_static_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P} (h : IsStripCoeff U ρ R a b) {c : P}
    (hc : c ∈ U) {σ R' t s : ℝ} (hσ : (σ = 1 ∧ R' = R) ∨ (σ = -1 ∧ R' = -R)) (ht : R ≤ σ * t)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (fun v => b (s, t) (c, v))
      ((fderiv ℝ (b (s, R')) (c, 0)).comp (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))) 0 := by
  have hc0 : (c, (0 : Fin d → ℂ)) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ :=
    ⟨hc, mem_ball_self h.radius_pos⟩
  have hd : DifferentiableAt ℝ (b (s, R')) (c, 0) :=
    (continuousOn_fibreDeriv uniqueDiffOn_strip (h.isOpen.prod isOpen_ball) h.contDiffOn_zero).2
      ((s, R'), (c, 0)) ⟨⟨hs, trivial⟩, hc0⟩
  refine (hd.hasFDerivAt.comp (0 : Fin d → ℂ)
    (hasFDerivAt_prodMk_right c (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) h.radius_pos] with v hv
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h.static_pos s hs t (by linarith) (c, v) ⟨hc, hv⟩).2
  · exact (h.static_neg s hs t (by linarith) (c, v) ⟨hc, hv⟩).2

/-- The limits of the coefficients of the linearised equation at an end. -/
theorem tendsto_linCoeff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P} (h : IsStripCoeff U ρ R a b) (hp : 2 < p)
    (hp' : p ≠ ⊤) {z : P × StripSections d p} (hz : z ∈ stripDomain U ρ)
    {ζ : ℝ × ℝ → Fin d → ℂ} (hζc : ContinuousOn ζ strip)
    (hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε) {σ R' : ℝ}
    (hσ : (σ = 1 ∧ R' = R) ∨ (σ = -1 ∧ R' = -R)) {l : Filter ℝ}
    (hσl : Tendsto (fun t => σ * t) l atTop) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (linLead a z) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (a (s, R') (z.1, 0))) ∧
      Tendsto (linZero a b z ζ) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l)
        (𝓝 ((fderiv ℝ (b (s, R')) (z.1, 0)).comp
          (ContinuousLinearMap.inr ℝ P (Fin d → ℂ)))) := by
  have hc0 : (z.1, (0 : Fin d → ℂ)) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ :=
    ⟨hz.1, mem_ball_self h.radius_pos⟩
  have hmap : ContinuousOn (fun s : ℝ => ((s, R'), (z.1, (0 : Fin d → ℂ)))) (Icc 0 1) :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
  obtain ⟨-, -, -, hlim⟩ := linCoeff_props h hp hp' hz hζc hζ0
  have hclose : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖linLead a z (s, t) - a (s, R') (z.1, 0)‖ ≤ ε ∧
        ‖linZero a b z ζ (s, t) - (fderiv ℝ (b (s, R')) (z.1, 0)).comp
          (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))‖ ≤ ε := fun ε hε => by
    obtain ⟨T₁, hT₁⟩ := hlim σ R' hσ ε hε
    filter_upwards [hσl.eventually_ge_atTop T₁] with t ht s hs using hT₁ (s, t) ⟨hs, trivial⟩ ht
  exact ⟨tendsto_of_uniform_end (g := fun s => a (s, R') (z.1, 0))
      (h.continuousOn_lead.comp hmap fun s hs => ⟨⟨hs, trivial⟩, hc0⟩)
      (fun ε hε => (hclose ε hε).mono fun t ht s hs => (ht s hs).1) hs,
    tendsto_of_uniform_end
      (g := fun s => (fderiv ℝ (b (s, R')) (z.1, 0)).comp (ContinuousLinearMap.inr ℝ P (Fin d → ℂ)))
      (((continuousOn_fibreDeriv uniqueDiffOn_strip (h.isOpen.prod isOpen_ball)
        h.contDiffOn_zero).1.comp hmap fun s hs => ⟨⟨hs, trivial⟩, hc0⟩).clm_comp
          continuousOn_const)
      (fun ε hε => (hclose ε hε).mono fun t ht s hs => (ht s hs).2) hs⟩

/-- The limit of the gauged term at an end. -/
theorem framed_end_eq {r : ℝ} (hr : 0 < r)
    {g : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : IsUnit (g (s, 0))) {φ : Fin d → ℝ} {Q' B a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hQ' : HasDerivWithinAt (fun s' => g (s', 0)) Q' (Icc 0 1) s)
    (heq : ∀ v, Q' v + B (g (s, 0) v) = g (s, 0) fun k => (φ k * Complex.I) * v k) :
    (Ring.inverse (g (s, 0))).comp
      (((fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) (s, 0)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0)) (1, 0) +
        a.comp (((fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) (s, 0)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0)) (0, 1)) +
        B.comp (g (s, 0))) = CR.diagTerm (fun k _ => φ k) (0, 0) := by
  have hQD : Q' = fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) (s, 0) (1, 0) :=
    (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hQ'
      (((hg.differentiableOn (by simp)) (s, 0)
        ⟨hs, mem_closedBall_self hr.le⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun s' : ℝ => (s', (0 : Fin d → ℂ))) s
        ((hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ 0))
        fun s' hs' => ⟨hs', mem_closedBall_self hr.le⟩)
  refine ringInverse_comp_eq hu fun v => ?_
  have hv := heq v
  rw [hQD] at hv
  simpa [show ((0 : ℝ), (0 : Fin d → ℂ)) = 0 from rfl] using hv

/-- The limits, at one end, of a frame along a section, of its inverse, of their derivatives and
of the linearised term of order zero in the frame. -/
theorem exists_framed_end {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P} (h : IsStripCoeff U ρ R a b) (hp : 2 < p)
    (hp' : p ≠ ⊤) {c : P} {ξ : StripSections d p} (hz : (c, ξ) ∈ stripDomain U ρ) {r : ℝ}
    (hr : 0 < r) (hle : ∀ x, ‖CR.rep ξ x‖ ≤ r) (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) strip)
    (hdec : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| →
      ‖CR.rep ξ x‖ ≤ ε ∧ ‖fderivWithin ℝ (CR.rep ξ) strip x‖ ≤ ε)
    {ζ : ℝ × ℝ → Fin d → ℂ} (hζc : ContinuousOn ζ strip)
    (hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε)
    {Q : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hQ : ContDiffOn ℝ ∞ Q (strip ×ˢ closedBall 0 r))
    (hQu : ∀ q ∈ strip ×ˢ closedBall (0 : Fin d → ℂ) r, IsUnit (Q q)) {σ R' T' : ℝ}
    {φ : Fin d → ℝ} (hσ : (σ = 1 ∧ R' = R) ∨ (σ = -1 ∧ R' = -R)) (hT' : R ≤ σ * T')
    {l : Filter ℝ} (hσl : Tendsto (fun t => σ * t) l atTop) {O : Set ℝ} (hO : IsOpen O)
    (hOl : O ∈ l) (hstat : ∀ s : ℝ, ∀ t ∈ O, ∀ v, Q ((s, t), v) = Q ((s, T'), v))
    (hend : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Q' B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasDerivWithinAt (fun s' => Q ((s', T'), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun v => b (s, T') (c, v)) B 0 ∧
      ∀ v, Q' v + B (Q ((s, T'), 0) v) = Q ((s, T'), 0) fun k => (φ k * Complex.I) * v k) :
    ∃ (a₁ a₃ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (a₂ a₄ : ℝ → ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun x => Q (x, CR.rep ξ x)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (a₁ s)) ∧
      Tendsto (fderivWithin ℝ (fun x => Q (x, CR.rep ξ x)) strip)
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (a₂ s)) ∧
      Tendsto (fun x => Ring.inverse (Q (x, CR.rep ξ x)))
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (a₃ s)) ∧
      Tendsto (fderivWithin ℝ (fun x => Ring.inverse (Q (x, CR.rep ξ x))) strip)
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (a₄ s)) ∧
      Tendsto (fun x => (Ring.inverse (Q (x, CR.rep ξ x))).comp
          (fderivWithin ℝ (fun x => Q (x, CR.rep ξ x)) strip x (1, 0) +
            (linLead a (c, ξ) x).comp
              (fderivWithin ℝ (fun x => Q (x, CR.rep ξ x)) strip x (0, 1)) +
            (linZero a b (c, ξ) ζ x).comp (Q (x, CR.rep ξ x))))
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (CR.diagTerm (fun k _ => φ k) (0, 0))) := by
  have hlarge : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖CR.rep ξ (s, t)‖ ≤ ε ∧ ‖fderivWithin ℝ (CR.rep ξ) strip (s, t)‖ ≤ ε := fun ε hε => by
    obtain ⟨T₁, hT₁⟩ := hdec ε hε
    filter_upwards [hσl.eventually_ge_atTop T₁] with t ht s hs
    refine hT₁ (s, t) ⟨hs, trivial⟩ (ht.trans ?_)
    rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simpa using le_abs_self t
    · simpa using neg_le_abs t
  set g : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => Q ((q.1, T'), q.2)
    with hg
  have hgs : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) :=
    hQ.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨⟨hq.1, trivial⟩, hq.2⟩
  have hgu : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin d → ℂ) r, IsUnit (g q) := fun q hq =>
    hQu _ ⟨⟨hq.1, trivial⟩, hq.2⟩
  have hg's : ContDiffOn ℝ ∞ (fun q => Ring.inverse (g q))
      (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) := fun q hq => by
    obtain ⟨w, hw⟩ := hgu q hq
    have hd := w.contDiffAt_ringInverse (n := ∞)
    rw [hw] at hd
    exact hd.comp_contDiffWithinAt q (hgs q hq)
  refine ⟨fun s => g (s, 0), fun s => Ring.inverse (g (s, 0)),
    fun s => (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) (s, 0)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0),
    fun s => (fderivWithin ℝ (fun q => Ring.inverse (g q)) (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r)
      (s, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0), fun s hs => ?_⟩
  have hu0 : Tendsto (CR.rep ξ) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) :=
    tendsto_of_uniform_end (g := fun _ => 0) continuousOn_const
      (fun ε hε => (hlarge ε hε).mono fun t ht s hs => by simpa using (ht s hs).1) hs
  have hd0 : Tendsto (fderivWithin ℝ (CR.rep ξ) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) :=
    tendsto_of_uniform_end (g := fun _ => 0) continuousOn_const
      (fun ε hε => (hlarge ε hε).mono fun t ht s hs => by simpa using (ht s hs).2) hs
  obtain ⟨l₁, l₂⟩ := tendsto_field_section (Q := Q) hr hgs hle hsm hO hOl hstat hs hu0 hd0
  obtain ⟨l₃, l₄⟩ := tendsto_field_section (Q := fun q => Ring.inverse (Q q)) hr hg's hle hsm
    hO hOl (fun s t ht v => congrArg Ring.inverse (hstat s t ht v)) hs hu0 hd0
  refine ⟨l₁, l₂, l₃, l₄, ?_⟩
  obtain ⟨hL, hZ⟩ := tendsto_linCoeff h hp hp' hz hζc hζ0 hσ hσl hs
  obtain ⟨Q', B, hQ', hB, heq⟩ := hend s hs
  obtain rfl := hB.unique (hasFDerivAt_static_zero h hz.1 hσ hT' hs)
  rw [← framed_end_eq hr hgs hs (hgu _ ⟨hs, mem_closedBall_self hr.le⟩) (a := a (s, R') (c, 0))
    hQ' heq]
  exact tendsto_clm_comp l₃
    ((((ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : ℝ))).continuous.tendsto _).comp l₂).add
      (tendsto_clm_comp hL
        (((ContinuousLinearMap.apply ℝ _ ((0 : ℝ), (1 : ℝ))).continuous.tendsto _).comp l₂)) |>.add
      (tendsto_clm_comp hZ l₁))

set_option maxHeartbeats 400000 in
/-- **Strip coefficients in a frame.** A frame that is static near the ends, keeps real
vectors on the edges and carries the end terms to `i φ±` conjugates the derivative in the section
of the equation of strip coefficients, at a smooth decaying section, to an operator with the framed
structure whose term of order zero tends to `i φ±`; so both are Fredholm together, with the same
index. -/
theorem exists_framed_strip (hp : 2 < p) (hp' : p ≠ ⊤) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}
    (hab : IsStripCoeff (univ : Set P) ρ R a b) (c : P)
    {r : ℝ} (hr0 : 0 < r) (hr : r < ρ) {ξ : StripSections d p} (hle : ∀ x, ‖CR.rep ξ x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) strip)
    (hdec : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| →
      ‖CR.rep ξ x‖ ≤ ε ∧ ‖fderivWithin ℝ (CR.rep ξ) strip x‖ ≤ ε)
    {Q : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ} (hT : R ≤ T)
    (hQ : ContDiffOn ℝ ∞ Q (strip ×ˢ closedBall 0 r))
    (hQu : ∀ z ∈ strip ×ˢ closedBall (0 : Fin d → ℂ) r, IsUnit (Q z))
    (hQp : ∀ s v t, T ≤ t → Q ((s, t), v) = Q ((s, T), v))
    (hQm : ∀ s v t, t ≤ -T → Q ((s, t), v) = Q ((s, -T), v))
    (hedge : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (v k).im = 0) → ∀ u, (∀ k, (Q ((j, t), v) u k).im = 0) ↔ ∀ k, (u k).im = 0)
    {φp φm : Fin d → ℝ}
    (hend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin d → ℝ), t = T ∧ φ = φp ∨ t = -T ∧ φ = φm →
      ∃ Q' B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        HasDerivWithinAt (fun s' => Q ((s', t), 0)) Q' (Icc 0 1) s ∧
        HasFDerivAt (fun v => b (s, t) (c, v)) B 0 ∧
        ∀ v, Q' v + B (Q ((s, t), 0) v) = Q ((s, t), 0) fun k => (φ k * Complex.I) * v k) :
    ∃ A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasEndLimits (fun q : ℝ × ℝ × ℝ => A q.2) (fun _ => CR.diagTerm (fun k _ => φp k) (0, 0))
        (fun _ => CR.diagTerm (fun k _ => φm k) (0, 0)) ∧
      ((linOperator (fun x => Ring.inverse (Q (x, CR.rep ξ x)) * linLead a (c, ξ) x *
          Q (x, CR.rep ξ x)) A : StripSections d p →L[ℝ] _).IsFredholm →
        ((fderiv ℝ (stripMap a b) (c, ξ)).comp
            (ContinuousLinearMap.inr ℝ P (StripSections d p))).IsFredholm ∧
          ((fderiv ℝ (stripMap a b) (c, ξ)).comp
            (ContinuousLinearMap.inr ℝ P (StripSections d p))).toLinearMap.index =
            (linOperator (fun x => Ring.inverse (Q (x, CR.rep ξ x)) * linLead a (c, ξ) x *
              Q (x, CR.rep ξ x)) A : StripSections d p →L[ℝ] _).toLinearMap.index) := by
  let z : P × StripSections d p := (c, ξ)
  have hz : z ∈ stripDomain (univ : Set P) ρ := ⟨trivial, r, hr, hle⟩
  let u := CR.rep ξ
  let dxi := fderivWithin ℝ u strip
  let ζ : ℝ × ℝ → Fin d → ℂ := fun x => dxi x (0, 1)
  have hdc : ContinuousOn dxi strip := hsm.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)
  have hζc : ContinuousOn ζ strip := hdc.clm_apply continuousOn_const
  have hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε := fun ε hε => by
    obtain ⟨T', hT'⟩ := hdec ε hε
    exact ⟨T', fun x hx h => ((dxi x).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def])).trans (hT' x hx h).2)⟩
  have hlin : (fderiv ℝ (stripMap a b) z).comp
      (ContinuousLinearMap.inr ℝ P (StripSections d p)) =
        linOperator (linLead a z) (linZero a b z ζ) :=
    fderiv_stripMap_comp_inr hab hp hp' hz hζc hζ0
      (jet_snd_snd_ae_eq (hsm.of_le (by simp)))
  obtain ⟨hLc, hZc, ⟨CL, hCL⟩, -⟩ := linCoeff_props hab hp hp' hz hζc hζ0
  -- the frame along the section
  let G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => Q (x, u x)
  have hmem : ∀ x ∈ strip, (x, u x) ∈ strip ×ˢ closedBall (0 : Fin d → ℂ) r := fun x hx =>
    ⟨hx, mem_closedBall_zero_iff.2 (hle x)⟩
  have hGs : ContDiffOn ℝ ∞ G strip := hQ.comp (contDiffOn_id.prodMk hsm) hmem
  let G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => Ring.inverse (G x)
  have hGu : ∀ x ∈ strip, IsUnit (G x) := fun x hx => hQu _ (hmem x hx)
  have hG's : ContDiffOn ℝ ∞ G' strip := fun x hx => by
    obtain ⟨w, hw⟩ := hGu x hx
    have hd := w.contDiffAt_ringInverse (n := ∞)
    rw [hw] at hd
    exact hd.comp_contDiffWithinAt x (hGs x hx)
  have hinv : ∀ x ∈ strip, ∀ v, G' x (G x v) = v ∧ G x (G' x v) = v := fun x hx v => by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel _ (hGu x hx), Ring.mul_inverse_cancel _ (hGu x hx)]
    simp
  have hdG := hGs.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)
  have hdG' := hG's.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)
  let F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => G' x * linLead a z x * G x
  let S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => (G' x).comp
    (fderivWithin ℝ G strip x (1, 0) + (linLead a z x).comp (fderivWithin ℝ G strip x (0, 1)) +
      (linZero a b z ζ x).comp (G x))
  -- the limits at both ends
  obtain ⟨p₁, p₃, p₂, p₄, hP⟩ := exists_framed_end hab hp hp' (c := c) (ξ := ξ) hz hr0 hle hsm hdec
    hζc hζ0 hQ hQu (φ := φp) (.inl ⟨rfl, rfl⟩) (T' := T) (by linarith) (l := atTop)
    (by simp only [one_mul]; exact tendsto_id) isOpen_Ioi (Ioi_mem_atTop T)
    (fun s t ht v => hQp s v t (le_of_lt ht)) fun s hs => hend s hs T φp (.inl ⟨rfl, rfl⟩)
  obtain ⟨m₁, m₃, m₂, m₄, hM⟩ := exists_framed_end hab hp hp' (c := c) (ξ := ξ) hz hr0 hle hsm hdec
    hζc hζ0 hQ hQu (φ := φm) (.inr ⟨rfl, rfl⟩) (T' := -T) (by linarith) (l := atBot)
    (by simpa using tendsto_neg_atBot_atTop) isOpen_Iio (Iio_mem_atBot (-T))
    (fun s t ht v => hQm s v t (le_of_lt ht)) fun s hs => hend s hs (-T) φm (.inr ⟨rfl, rfl⟩)
  obtain ⟨C₁, hC₁⟩ := exists_bound_of_tendsto_ends hGs.continuousOn (fun s hs => (hP s hs).1)
    (fun s hs => (hM s hs).1)
  obtain ⟨C₂, hC₂⟩ := exists_bound_of_tendsto_ends hdG (fun s hs => (hP s hs).2.1)
    (fun s hs => (hM s hs).2.1)
  obtain ⟨C₃, hC₃⟩ := exists_bound_of_tendsto_ends hG's.continuousOn
    (fun s hs => (hP s hs).2.2.1) (fun s hs => (hM s hs).2.2.1)
  obtain ⟨C₄, hC₄⟩ := exists_bound_of_tendsto_ends hdG' (fun s hs => (hP s hs).2.2.2.1)
    (fun s hs => (hM s hs).2.2.2.1)
  have hFc : ContinuousOn (F) strip :=
    (hG's.continuousOn.clm_comp hLc).clm_comp hGs.continuousOn
  have hFb : ∀ x ∈ strip, ‖F x‖ ≤ C₃ * CL * C₁ := fun x hx =>
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (hC₃ x hx)
      (hCL x hx).1 (norm_nonneg _) ((norm_nonneg _).trans (hC₃ x hx)))) (hC₁ x hx) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (hC₃ x hx)) ((norm_nonneg _).trans (hCL x hx).1)))
  have hedge' : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t v,
      G (j, t) v ∈ CR.realSubspace d ↔ v ∈ CR.realSubspace d := fun j hj t v => by
    refine hedge j hj t _ (mem_closedBall_zero_iff.2 (hle _)) ?_ v
    rcases hj with rfl | rfl
    exacts [CR.rep_mem_left ξ t, CR.rep_mem_right ξ t]
  obtain ⟨e, e', S', hS'c, -, hS'eq, hconj⟩ := exists_structureGaugeEquiv (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (F₀' := fun _ => CR.realSubspace d) (F₁' := fun _ => CR.realSubspace d)
    (G := G) (G' := G') (J := linLead a z) (J' := F) (A := linZero a b z ζ)
    hGs hG's hinv
    (fun x hx v => (hinv x hx (linLead a z x (G x v))).2)
    (C := max (max C₁ C₂) (max C₃ C₄))
    (fun x hx => ⟨(hC₁ x hx).trans (le_max_of_le_left (le_max_left _ _)),
      (hC₂ x hx).trans (le_max_of_le_left (le_max_right _ _))⟩)
    (fun x hx => ⟨(hC₃ x hx).trans (le_max_of_le_right (le_max_left _ _)),
      (hC₄ x hx).trans (le_max_of_le_right (le_max_right _ _))⟩)
    (hedge' 0 (.inl rfl)) (hedge' 1 (.inr rfl)) hLc hFc hZc
    ⟨max CL (C₃ * CL * C₁), fun x hx => ⟨(hCL x hx).1.trans (le_max_left _ _),
      (hFb x hx).trans (le_max_right _ _), (hCL x hx).2.trans (le_max_left _ _)⟩⟩
  have hSS : S' = S := funext fun x => hS'eq x
  refine ⟨S', ⟨hS'c.comp continuous_snd.continuousOn fun q hq => hq.2, fun τ _ s hs => ?_,
    fun τ _ s hs => ?_⟩, fun hF => ?_⟩
  · rw [hSS]
    exact (hP s hs).2.2.2.2.comp tendsto_snd
  · rw [hSS]
    exact (hM s hs).2.2.2.2.comp tendsto_snd
  · have hD : (fderiv ℝ (stripMap a b) z).comp
      (ContinuousLinearMap.inr ℝ P (StripSections d p)) = e'.toContinuousLinearMap.comp
        ((linOperator (F) S').comp e.symm.toContinuousLinearMap) := by
      rw [hlin]
      refine ContinuousLinearMap.ext fun η => ?_
      simpa using hconj (e.symm η)
    obtain ⟨h₁, h₂⟩ := isFredholm_equiv_comp hF e.symm e'
    rw [hD]
    exact ⟨h₁, h₂⟩

/-- **The linearised equation in a frame.** A frame that is static near the ends, keeps real
vectors on the edges and carries the end terms to `i φ±` conjugates the linearised equation at a
smooth decaying section to an operator with the framed structure whose term of order zero tends
to `i φ±`; so both are Fredholm together, with the same index. -/
theorem exists_framed_linearisation (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {ρ R : ℝ}
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    {r : ℝ} (hr0 : 0 < r) (hr : r < ρ) {ξ : StripSections d p} (hle : ∀ x, ‖CR.rep ξ x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) strip)
    (hdec : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| →
      ‖CR.rep ξ x‖ ≤ ε ∧ ‖fderivWithin ℝ (CR.rep ξ) strip x‖ ≤ ε)
    {Q : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ} (hT : R < T)
    (hQ : ContDiffOn ℝ ∞ Q (strip ×ˢ closedBall 0 r))
    (hQu : ∀ z ∈ strip ×ˢ closedBall (0 : Fin d → ℂ) r, IsUnit (Q z))
    (hQp : ∀ s v t, T ≤ t → Q ((s, t), v) = Q ((s, T), v))
    (hQm : ∀ s v t, t ≤ -T → Q ((s, t), v) = Q ((s, -T), v))
    (hedge : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (v k).im = 0) → ∀ u, (∀ k, (Q ((j, t), v) u k).im = 0) ↔ ∀ k, (u k).im = 0)
    {φp φm : Fin d → ℝ}
    (hend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin d → ℝ), T ≤ t ∧ φ = φp ∨ t ≤ -T ∧ φ = φm →
      ∃ Q' B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        HasDerivWithinAt (fun s' => Q ((s', t), 0)) Q' (Icc 0 1) s ∧
        HasFDerivAt (fun v => GLUB.chartB Φ J ((s, t), v)) B 0 ∧
        ∀ v, Q' v + B (Q ((s, t), 0) v) = Q ((s, t), 0) fun k => (φ k * Complex.I) * v k) :
    ∃ A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasEndLimits (fun q : ℝ × ℝ × ℝ => A q.2) (fun _ => CR.diagTerm (fun k _ => φp k) (0, 0))
        (fun _ => CR.diagTerm (fun k _ => φm k) (0, 0)) ∧
      ((linOperator (framedLead Φ J Q ξ) A : StripSections d p →L[ℝ] _).IsFredholm →
        (linearisation Φ J ξ).IsFredholm ∧
          (linearisation Φ J ξ).toLinearMap.index =
            (linOperator (framedLead Φ J Q ξ) A :
              StripSections d p →L[ℝ] _).toLinearMap.index) := by
  obtain ⟨A, hA, hFA⟩ := exists_framed_strip hp hp' hab 0 hr0 hr hle hsm hdec hT.le hQ hQu hQp hQm
    hedge (φp := φp) (φm := φm) fun s hs t φ h => hend s hs t φ
      (h.imp (And.imp_left fun e => e.ge) (And.imp_left fun e => e.le))
  exact ⟨A, hA, hFA⟩

end FloerAnalysis.TR
