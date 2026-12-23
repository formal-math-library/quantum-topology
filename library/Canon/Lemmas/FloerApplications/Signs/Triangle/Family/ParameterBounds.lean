/-
The linearised equation over the triangle for near parameters.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.Segment

/-!
# Near parameters

Let the coefficients of the equation on the strip without a puncture depend on a parameter.  Late
in the strip the structure and the term of the linearised equation of order zero vary with the
parameter by a multiple of the distance, uniformly in the point, and so do their transforms at the
middle corner.  Families over a compact set of parameters which settle at an end, and are near one
another there for near parameters, settle uniformly.

## Main results

* `FarFloer.Signs.exists_near_side_bounds`: the ends of the strip.
* `FarFloer.Signs.exists_near_corner_bounds`: the middle corner.
* `FarFloer.Signs.continuousOn_parameter_term`: continuity in all variables.
* `FarFloer.Signs.exists_settling_of_near`: uniform settling over a compact set.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter HeegaardFloer FloerAnalysis Complex
open FarFloer.ContactIndependence (cornerPoint cornerDerivative)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {ρ R : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

/-- Along the first variable in a ball a map varies by its derivative. -/
theorem norm_sub_le_of_norm_fderiv_fst {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : P × V → Y} {c₀ c : P} {δ B : ℝ} {v : V}
    (hc : c ∈ closedBall c₀ δ) (hT : ∀ a ∈ closedBall c₀ δ, DifferentiableAt ℝ T (a, v))
    (hB : ∀ a ∈ closedBall c₀ δ, ‖fderiv ℝ T (a, v)‖ ≤ B) :
    ‖T (c, v) - T (c₀, v)‖ ≤ B * ‖c - c₀‖ := by
  refine (convex_closedBall c₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun a => T (a, v))
    (f' := fun a => (fderiv ℝ T (a, v)).comp (ContinuousLinearMap.inl ℝ P V))
    (fun a ha => ((hT a ha).hasFDerivAt.comp a (hasFDerivAt_prodMk_left a v)).hasFDerivWithinAt)
    (fun a ha => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB a ha)))
    (mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hc))) hc
  exact (ContinuousLinearMap.inl ℝ P V).opNorm_le_bound zero_le_one fun w => by simp

/-- A map with derivatives in the parameter and the value bounded uniformly in the point: near a
parameter its values and its derivatives in the value are bounded and vary with the parameter by a
multiple of the distance. -/
theorem exists_parameter_bounds [ProperSpace P] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : ℝ × ℝ → P × (Fin d → ℂ) → G}
    (h : Punctured.HasFibreBounds ({0} : Finset ℝ) U ρ g) (hU : IsOpen U)
    (hg : ∀ x ∈ FloerAnalysis.triangleStrip, ContDiffOn ℝ ∞ (g x) (U ×ˢ ball 0 ρ)) {r : ℝ}
    (hr : r < ρ) {c₀ : P} (hc₀ : c₀ ∈ U) :
    ∃ B, 0 ≤ B ∧ ∃ δ > 0, ball c₀ δ ⊆ U ∧ ∀ x ∈ FloerAnalysis.triangleStrip, ∀ c ∈ ball c₀ δ,
      ∀ v, ‖v‖ ≤ r → ‖g x (c, v)‖ ≤ B ∧ ‖fderiv ℝ (fun w => g x (c, w)) v‖ ≤ B ∧
        ‖g x (c, v) - g x (c₀, v)‖ ≤ B * ‖c - c₀‖ ∧
        ‖fderiv ℝ (fun w => g x (c, w)) v - fderiv ℝ (fun w => g x (c₀, w)) v‖ ≤
          B * ‖c - c₀‖ := by
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hc₀)
  obtain ⟨B₀, hB₀⟩ := h _ hδU (isCompact_closedBall c₀ δ) r hr 0
  obtain ⟨B₁, hB₁⟩ := h _ hδU (isCompact_closedBall c₀ δ) r hr 1
  obtain ⟨B₂, hB₂⟩ := h _ hδU (isCompact_closedBall c₀ δ) r hr 2
  set B := max (max |B₀| |B₁|) |B₂|
  refine ⟨B, le_max_of_le_right (abs_nonneg _), δ, hδ, ball_subset_closedBall.trans hδU,
    fun x hx c hc v hv => ?_⟩
  have hx' : x ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hx
  have hv' : v ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_zero_iff.2 hv
  set F := g x
  set ι := ContinuousLinearMap.inr ℝ P (Fin d → ℂ)
  have hι : ‖ι‖ ≤ 1 := ι.opNorm_le_bound zero_le_one fun w => by simp [ι]
  have hat : ∀ a ∈ closedBall c₀ δ, ContDiffAt ℝ ∞ F (a, v) := fun a ha =>
    (hg x hx).contDiffAt ((hU.prod isOpen_ball).mem_nhds
      ⟨hδU ha, mem_ball_zero_iff.2 (hv.trans_lt hr)⟩)
  have hbd : ∀ {b : ℝ} {n : ℕ}, (∀ z ∈ closedBall c₀ δ ×ˢ closedBall (0 : Fin d → ℂ) r,
      ‖iteratedFDeriv ℝ n F z‖ ≤ b) → ∀ a ∈ closedBall c₀ δ, ‖iteratedFDeriv ℝ n F (a, v)‖ ≤ |b| :=
    fun hb a ha => (hb _ ⟨ha, hv'⟩).trans (le_abs_self _)
  have b₁ : ∀ a ∈ closedBall c₀ δ, ‖fderiv ℝ F (a, v)‖ ≤ B := fun a ha => by
    rw [← norm_iteratedFDeriv_one]
    exact (hbd (hB₁ x hx') a ha).trans (le_max_of_le_left (le_max_right _ _))
  have b₂ : ∀ a ∈ closedBall c₀ δ, ‖fderiv ℝ (fderiv ℝ F) (a, v)‖ ≤ B := fun a ha => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hbd (hB₂ x hx') a ha).trans (le_max_right _ _)
  have hd : ∀ a ∈ closedBall c₀ δ, fderiv ℝ (fun w => F (a, w)) v = (fderiv ℝ F (a, v)).comp ι :=
    fun a ha => (((hat a ha).differentiableAt (by simp)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right a v)).fderiv
  have hc' := ball_subset_closedBall hc
  have h0 := mem_closedBall_self hδ.le (x := c₀)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_of_eq norm_iteratedFDeriv_zero.symm).trans
      ((hbd (hB₀ x hx') c hc').trans (le_max_of_le_left (le_max_left _ _)))
  · rw [hd c hc']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hι).trans (b₁ c hc'))
  · exact norm_sub_le_of_norm_fderiv_fst hc' (fun a ha => (hat a ha).differentiableAt (by simp)) b₁
  · rw [hd c hc', hd c₀ h0, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hι).trans ?_)
    exact norm_sub_le_of_norm_fderiv_fst (T := fderiv ℝ F) hc' (fun a ha => by
      have h2 : ContDiffAt ℝ 1 (fderiv ℝ F) (a, v) :=
        (hat a ha).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
      exact h2.differentiableAt (by norm_num)) b₂

/-- Families over a compact set of parameters that settle at an end, and stay near one another
there for near parameters, settle uniformly. -/
theorem exists_settling_of_near {Z F : Type*} [TopologicalSpace Z] [NormedAddCommGroup F]
    {f : Z → ℝ × ℝ → F} {S : Set Z} (hS : IsCompact S) {σ : ℤˣ}
    (hf : ∀ z ∈ S, ∀ ε > 0, ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε)
    (hnear : ∀ z₀ ∈ S, ∀ ε > 0, ∃ R : ℝ, ∀ᶠ z in 𝓝[S] z₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → ‖f z (s, t) - f z₀ (s, t)‖ < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε := by
  refine hS.induction_on (p := fun T => ∃ R : ℝ, ∀ z ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε)
    ⟨0, fun z hz => hz.elim⟩ (fun s t hst ⟨R, hR⟩ => ⟨R, fun z hz => hR z (hst hz)⟩)
    (fun s t ⟨R, hR⟩ ⟨R', hR'⟩ => ⟨max R R', ?_⟩) fun z₀ hz₀ => ?_
  · rintro z (hz | hz) a ha b b' hb hb'
    · exact hR z hz a ha b b' ((le_max_left _ _).trans hb) ((le_max_left _ _).trans hb')
    · exact hR' z hz a ha b b' ((le_max_right _ _).trans hb) ((le_max_right _ _).trans hb')
  obtain ⟨R, hR⟩ := hf z₀ hz₀ (ε / 3) (by linarith)
  obtain ⟨R', hR'⟩ := hnear z₀ hz₀ (ε / 3) (by linarith)
  refine ⟨_, hR', max R R', fun z hz s hs t t' ht ht' => ?_⟩
  have h1 := hz s hs t ((le_max_right _ _).trans ht)
  have h2 := hz s hs t' ((le_max_right _ _).trans ht')
  have h3 := hR s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
  rw [show f z (s, t) - f z (s, t') = (f z (s, t) - f z₀ (s, t)) +
    (f z₀ (s, t) - f z₀ (s, t')) + (f z₀ (s, t') - f z (s, t')) by abel]
  rw [norm_sub_rev] at h2
  exact (norm_add₃_le).trans_lt (by linarith)

/-- The values of two factors. -/
theorem norm_cornerFactor_sub_le (A A₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (κ : ℂ)
    (x x₀ : Fin d → ℂ) :
    ‖Punctured.cornerFactor A κ x - Punctured.cornerFactor A₀ κ x₀‖ ≤
      ‖κ‖ * ((1 + ‖A‖) * ‖x - x₀‖ + ‖A - A₀‖ * ‖x₀‖) := by
  rw [show Punctured.cornerFactor A κ x - Punctured.cornerFactor A₀ κ x₀ =
      Punctured.cornerFactor A κ (x - x₀) + (-κ.im) • (A - A₀) x₀ by
    simp only [Punctured.cornerFactor_apply, map_sub, sub_apply]; module]
  refine (norm_add_le _ _).trans ?_
  rw [mul_add, norm_smul, norm_neg, Real.norm_eq_abs, ← mul_assoc]
  exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_cornerFactor_le A κ) (norm_nonneg _)))
    (mul_le_mul (abs_im_le_norm κ) ((A - A₀).le_opNorm x₀) (norm_nonneg _) (norm_nonneg κ))

/-- The potentials at the middle corner of two near structures with near terms of order zero. -/
theorem norm_cornerFactor_term_sub_le {A A₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {DA DA₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {DB DB₀ DZ DZ₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Z Z₀ w : Fin d → ℂ} {μ κ : ℂ} {M e C : ℝ}
    (hsq : ∀ η, A (A η) = -η) (hsq₀ : ∀ η, A₀ (A₀ η) = -η) (hM : 1 ≤ M) (he : 0 ≤ e)
    (hμ : ‖μ‖ ≤ 2) (hκ : κ ≠ 0) (hw : ‖κ‖ * ‖w‖ ≤ C)
    (hA : ‖A‖ ≤ M) (hA₀ : ‖A₀‖ ≤ M) (hDA₀ : ‖DA₀‖ ≤ M) (hDZ₀ : ‖DZ₀‖ ≤ M) (hZ : ‖Z‖ ≤ M)
    (hZ₀ : ‖Z₀‖ ≤ M) (dA : ‖A - A₀‖ ≤ M * e) (dDA : ‖DA - DA₀‖ ≤ M * e)
    (dDZ : ‖DZ - DZ₀‖ ≤ M * e) (dZ : ‖Z - Z₀‖ ≤ M * e)
    (hB : ∀ η, Punctured.cornerFactor A κ (DB η) =
      DZ η + κ.im • DA η (Punctured.cornerFactor A κ⁻¹ Z))
    (hB₀ : ∀ η, Punctured.cornerFactor A₀ κ (DB₀ η) =
      DZ₀ η + κ.im • DA₀ η (Punctured.cornerFactor A₀ κ⁻¹ Z₀)) (η : Fin d → ℂ) :
    ‖Punctured.cornerFactor A (μ * κ) (DA η w + DB η) -
        Punctured.cornerFactor A₀ (μ * κ) (DA₀ η w + DB₀ η)‖ ≤
      30 * M ^ 4 * (C + 1) * e * ‖η‖ := by
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ ‖κ‖ * ‖w‖).trans hw
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMe : 0 ≤ M * e := mul_nonneg hM0 he
  have hn := norm_nonneg η
  rw [← Punctured.cornerFactor_cornerFactor hsq, ← Punctured.cornerFactor_cornerFactor hsq₀,
    map_add (Punctured.cornerFactor A κ), map_add (Punctured.cornerFactor A₀ κ), hB, hB₀]
  set b := Punctured.cornerFactor A κ⁻¹ Z
  set b₀ := Punctured.cornerFactor A₀ κ⁻¹ Z₀
  have hk : ‖κ‖ * ‖κ⁻¹‖ = 1 := by
    rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hκ)]
  have hb : ∀ {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {z : Fin d → ℂ}, ‖T‖ ≤ M → ‖z‖ ≤ M →
      ‖κ‖ * ‖Punctured.cornerFactor T κ⁻¹ z‖ ≤ 2 * M ^ 2 := fun {T z} hT hz => by
    calc ‖κ‖ * ‖Punctured.cornerFactor T κ⁻¹ z‖ ≤ ‖κ‖ * (‖κ⁻¹‖ * (1 + M) * M) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            ((norm_cornerFactor_le T _).trans (by gcongr)) hz (norm_nonneg _) (by positivity))
      _ = (‖κ‖ * ‖κ⁻¹‖) * ((1 + M) * M) := by ring
      _ ≤ 2 * M ^ 2 := by rw [hk]; nlinarith
  have hbb : ‖κ‖ * ‖b - b₀‖ ≤ 3 * M ^ 2 * e := by
    calc ‖κ‖ * ‖b - b₀‖ ≤ ‖κ‖ * (‖κ⁻¹‖ * ((1 + M) * (M * e) + M * e * M)) := by
          gcongr
          exact (norm_cornerFactor_sub_le _ _ _ _ _).trans (by gcongr)
      _ = (‖κ‖ * ‖κ⁻¹‖) * ((1 + M) * (M * e) + M * e * M) := by ring
      _ ≤ 3 * M ^ 2 * e := by rw [hk]; nlinarith
  have him : ∀ z : Fin d → ℂ, ‖κ.im • z‖ ≤ ‖κ‖ * ‖z‖ := fun z => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_im_le_norm κ) (norm_nonneg z)
  set y₀ := DA₀ η w
  have hy₀ : ‖κ‖ * ‖y₀‖ ≤ M * C * ‖η‖ := by
    calc ‖κ‖ * ‖y₀‖ ≤ ‖κ‖ * (M * ‖η‖ * ‖w‖) := by
          gcongr
          exact (DA₀.le_opNorm₂ η w).trans (by gcongr)
      _ = M * (‖κ‖ * ‖w‖) * ‖η‖ := by ring
      _ ≤ _ := by gcongr
  have hy : ‖κ‖ * ‖DA η w - y₀‖ ≤ M * e * C * ‖η‖ := by
    calc ‖κ‖ * ‖DA η w - y₀‖ ≤ ‖κ‖ * (M * e * ‖η‖ * ‖w‖) := by
          gcongr
          exact ((DA - DA₀).le_opNorm₂ η w).trans (by gcongr)
      _ = M * e * (‖κ‖ * ‖w‖) * ‖η‖ := by ring
      _ ≤ _ := by gcongr
  have h1M : 1 + M ≤ 2 * M := by linarith
  have hM3 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  -- the second point
  set X₀ := Punctured.cornerFactor A₀ κ y₀ + (DZ₀ η + κ.im • DA₀ η b₀)
  have hX₀ : ‖X₀‖ ≤ M ^ 3 * (2 * C + 3) * ‖η‖ := by
    have t1 : ‖Punctured.cornerFactor A₀ κ y₀‖ ≤ 2 * M ^ 2 * C * ‖η‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        calc ‖Punctured.cornerFactor A₀ κ‖ * ‖y₀‖ ≤ ‖κ‖ * (2 * M) * ‖y₀‖ := by
              gcongr
              exact (norm_cornerFactor_le _ _).trans (by gcongr; linarith)
          _ = 2 * M * (‖κ‖ * ‖y₀‖) := by ring
          _ ≤ 2 * M * (M * C * ‖η‖) := by gcongr
          _ = _ := by ring)
    have t2 : ‖DZ₀ η‖ ≤ M * ‖η‖ := (DZ₀.le_opNorm η).trans (by gcongr)
    have t3 : ‖κ.im • DA₀ η b₀‖ ≤ 2 * M ^ 3 * ‖η‖ := (him _).trans (by
      calc ‖κ‖ * ‖DA₀ η b₀‖ ≤ ‖κ‖ * (M * ‖η‖ * ‖b₀‖) := by
            gcongr
            exact (DA₀.le_opNorm₂ η b₀).trans (by gcongr)
        _ = M * (‖κ‖ * ‖b₀‖) * ‖η‖ := by ring
        _ ≤ M * (2 * M ^ 2) * ‖η‖ := by
            have := hb hA₀ hZ₀
            gcongr
        _ = _ := by ring)
    refine ((norm_add_le _ _).trans (add_le_add t1 ((norm_add_le _ _).trans
      (add_le_add t2 t3)))).trans ?_
    calc 2 * M ^ 2 * C * ‖η‖ + (M * ‖η‖ + 2 * M ^ 3 * ‖η‖)
        ≤ 2 * M ^ 3 * C * ‖η‖ + (M ^ 3 * ‖η‖ + 2 * M ^ 3 * ‖η‖) := by gcongr
      _ = _ := by ring
  set X := Punctured.cornerFactor A κ (DA η w) + (DZ η + κ.im • DA η b)
  have hX : ‖X - X₀‖ ≤ M ^ 3 * (3 * C + 6) * e * ‖η‖ := by
    rw [show X - X₀ = (Punctured.cornerFactor A κ (DA η w) - Punctured.cornerFactor A₀ κ y₀) +
      ((DZ - DZ₀) η + (κ.im • (DA - DA₀) η b + κ.im • DA₀ η (b - b₀))) by
        simp only [X, X₀, sub_apply, map_sub, smul_sub]; abel]
    have t1 : ‖Punctured.cornerFactor A κ (DA η w) - Punctured.cornerFactor A₀ κ y₀‖ ≤
        3 * M ^ 2 * C * e * ‖η‖ := (norm_cornerFactor_sub_le _ _ _ _ _).trans (by
      calc ‖κ‖ * ((1 + ‖A‖) * ‖DA η w - y₀‖ + ‖A - A₀‖ * ‖y₀‖)
          ≤ ‖κ‖ * (2 * M * ‖DA η w - y₀‖ + M * e * ‖y₀‖) := by gcongr; linarith
        _ = 2 * M * (‖κ‖ * ‖DA η w - y₀‖) + M * e * (‖κ‖ * ‖y₀‖) := by ring
        _ ≤ 2 * M * (M * e * C * ‖η‖) + M * e * (M * C * ‖η‖) := by gcongr
        _ = _ := by ring)
    have t2 : ‖(DZ - DZ₀) η‖ ≤ M * e * ‖η‖ := ((DZ - DZ₀).le_opNorm η).trans (by gcongr)
    have t3 : ‖κ.im • (DA - DA₀) η b‖ ≤ 2 * M ^ 3 * e * ‖η‖ := (him _).trans (by
      calc ‖κ‖ * ‖(DA - DA₀) η b‖ ≤ ‖κ‖ * (M * e * ‖η‖ * ‖b‖) := by
            gcongr
            exact ((DA - DA₀).le_opNorm₂ η b).trans (by gcongr)
        _ = M * e * (‖κ‖ * ‖b‖) * ‖η‖ := by ring
        _ ≤ M * e * (2 * M ^ 2) * ‖η‖ := by
            have := hb hA hZ
            gcongr
        _ = _ := by ring)
    have t4 : ‖κ.im • DA₀ η (b - b₀)‖ ≤ 3 * M ^ 3 * e * ‖η‖ := (him _).trans (by
      calc ‖κ‖ * ‖DA₀ η (b - b₀)‖ ≤ ‖κ‖ * (M * ‖η‖ * ‖b - b₀‖) := by
            gcongr
            exact (DA₀.le_opNorm₂ η _).trans (by gcongr)
        _ = M * (‖κ‖ * ‖b - b₀‖) * ‖η‖ := by ring
        _ ≤ M * (3 * M ^ 2 * e) * ‖η‖ := by gcongr
        _ = _ := by ring)
    refine ((norm_add_le _ _).trans (add_le_add t1 ((norm_add_le _ _).trans
      (add_le_add t2 ((norm_add_le _ _).trans (add_le_add t3 t4)))))).trans ?_
    calc 3 * M ^ 2 * C * e * ‖η‖ + (M * e * ‖η‖ + (2 * M ^ 3 * e * ‖η‖ + 3 * M ^ 3 * e * ‖η‖))
        ≤ 3 * M ^ 3 * C * e * ‖η‖ +
          (M ^ 3 * e * ‖η‖ + (2 * M ^ 3 * e * ‖η‖ + 3 * M ^ 3 * e * ‖η‖)) := by gcongr
      _ = _ := by ring
  refine (norm_cornerFactor_sub_le _ _ _ _ _).trans ?_
  calc ‖μ‖ * ((1 + ‖A‖) * ‖X - X₀‖ + ‖A - A₀‖ * ‖X₀‖)
      ≤ 2 * (2 * M * (M ^ 3 * (3 * C + 6) * e * ‖η‖) + M * e * (M ^ 3 * (2 * C + 3) * ‖η‖)) := by
        gcongr
        linarith
    _ = M ^ 4 * e * ‖η‖ * (16 * C + 30) := by ring
    _ ≤ M ^ 4 * e * ‖η‖ * (30 * (C + 1)) := by gcongr; linarith
    _ = _ := by ring

section Coefficients

variable {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}
  (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} U ρ R a b)
include hab

/-- The coefficients are smooth in the parameter and the value. -/
theorem contDiffOn_coeff_parameter {x : ℝ × ℝ} (hx : x ∈ FloerAnalysis.triangleStrip) :
    ContDiffOn ℝ ∞ (a x) (U ×ˢ ball 0 ρ) ∧ ContDiffOn ℝ ∞ (b x) (U ×ˢ ball 0 ρ) := by
  have hx' : x ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hx
  have h1 : ContDiff ℝ ∞ fun z : P × (Fin d → ℂ) => (x, z) := contDiff_const.prodMk contDiff_id
  exact ⟨hab.contDiffOn_lead.comp h1.contDiffOn fun z hz => ⟨hx', hz⟩,
    hab.contDiffOn_zero.comp h1.contDiffOn fun z hz => ⟨hx', hz⟩⟩

/-- **Near parameters late in the strip.**  The structure and the term of the linearised equation
vary with the parameter by a multiple of the distance, uniformly in the point. -/
theorem exists_near_side_bounds [ProperSpace P] {r : ℝ} (hr : r < ρ) {c₀ : P} (hc₀ : c₀ ∈ U) :
    ∃ B, 0 ≤ B ∧ ∃ δ > 0, ∀ c ∈ ball c₀ δ, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      ∀ p ∈ FloerAnalysis.triangleStrip, ‖a p (c, v) - a p (c₀, v)‖ ≤ B * ‖c - c₀‖ ∧
        (1 ≤ |p.2| → ∀ w η : Fin d → ℂ,
          ‖(fderiv ℝ (fun u => a p (c, u)) v η w + fderiv ℝ (fun u => b p (c, u)) v η) -
              (fderiv ℝ (fun u => a p (c₀, u)) v η w + fderiv ℝ (fun u => b p (c₀, u)) v η)‖ ≤
            B * (1 + ‖w‖) * ‖c - c₀‖ * ‖η‖) := by
  obtain ⟨BA, hBA0, δA, hδA, -, hA⟩ := exists_parameter_bounds hab.bounded_lead hab.isOpen
    (fun x hx => (contDiffOn_coeff_parameter hab hx).1) hr hc₀
  obtain ⟨BB, hBB0, δB, hδB, -, hB⟩ := exists_parameter_bounds hab.bounded_main hab.isOpen
    (fun x hx => (contDiffOn_coeff_parameter hab hx).2.const_smul
      (FloerAnalysis.mainCut Punctured.hole ({0} : Finset ℝ) x)) hr hc₀
  refine ⟨BA + BB, by positivity, min δA δB, lt_min hδA hδB, fun c hc v hv p hp => ⟨?_, ?_⟩⟩
  · exact (hA p hp c (ball_subset_ball (min_le_left _ _) hc) v hv).2.2.1.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  intro hpt w η
  have h1 := (hA p hp c (ball_subset_ball (min_le_left _ _) hc) v hv).2.2.2
  have h2 := (hB p hp c (ball_subset_ball (min_le_right _ _) hc) v hv).2.2.2
  simp only [mainCut_eq_one_of_one_le hpt, one_smul] at h2
  have e : ∀ (S S' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (T T' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), S η w + T η - (S' η w + T' η) =
        (S - S') η w + (T - T') η := fun S S' T T' => by simp only [sub_apply]; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2
      (norm_nonneg _)))).trans ?_)
  calc BA * ‖c - c₀‖ * ‖η‖ * ‖w‖ + BB * ‖c - c₀‖ * ‖η‖
      ≤ (BA + BB) * ‖c - c₀‖ * ‖η‖ * ‖w‖ + (BA + BB) * ‖c - c₀‖ * ‖η‖ := by
        gcongr <;> linarith
    _ = _ := by ring

/-- The derivative of the term of order zero through that of its transform at the corner, for any
parameter. -/
theorem cornerFactor_fderiv_parameter {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip) {c : P}
    (hc : c ∈ U) {v : Fin d → ℂ} (hv : ‖v‖ < ρ) (η : Fin d → ℂ) :
    Punctured.cornerFactor (a p (c, v)) (cornerDeriv 0 (equivRealProdCLM.symm p))⁻¹
      (fderiv ℝ (fun u => b p (c, u)) v η) =
        fderiv ℝ (fun u => Punctured.cornerZero a b 0 p (c, u)) v η +
          ((cornerDeriv 0 (equivRealProdCLM.symm p))⁻¹).im •
          fderiv ℝ (fun u => a p (c, u)) v η (Punctured.cornerFactor (a p (c, v))
            ((cornerDeriv 0 (equivRealProdCLM.symm p))⁻¹)⁻¹
            (Punctured.cornerZero a b 0 p (c, v))) := by
  have hρ : v ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 hv
  have hdiff : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : P × (Fin d → ℂ) → Y},
      ContDiffOn ℝ ∞ T (U ×ˢ ball 0 ρ) → DifferentiableAt ℝ (fun u => T (c, u)) v :=
    fun {Y} _ _ {T} hT => by
      have h := (hT.contDiffAt ((hab.isOpen.prod isOpen_ball).mem_nhds
        (show (c, v) ∈ U ×ˢ ball 0 ρ from ⟨hc, hρ⟩))).differentiableAt (by simp)
      exact h.comp v (hasFDerivAt_prodMk_right c v).differentiableAt
  have hx' : p ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hp
  have hz := hab.cornerFactor_cornerZero (Finset.mem_singleton_self 0) hx' (z := (c, v)) ⟨hc, hρ⟩
  rw [inv_inv, hz]
  exact cornerFactor_fderiv_eq (a := fun x z => a x (c, z.2)) (b := fun x z => b x (c, z.2))
    (hdiff (contDiffOn_coeff_parameter hab hp).1) (hdiff (contDiffOn_coeff_parameter hab hp).2) η

/-- **Near parameters at the middle corner.**  The transformed term of the linearised equation
varies with the parameter by a multiple of the distance, uniformly in the point. -/
theorem exists_near_corner_bounds [ProperSpace P] {r : ℝ} (hr : r < ρ) {c₀ : P} (hc₀ : c₀ ∈ U) :
    ∃ B, 0 ≤ B ∧ ∃ δ > 0, ∀ c ∈ ball c₀ δ, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -|R| - 3 → ∀ w η : Fin d → ℂ,
        ‖Punctured.cornerFactor (a (cornerPoint q) (c, v)) (cornerDerivative q)
              (fderiv ℝ (fun u => a (cornerPoint q) (c, u)) v η w +
                fderiv ℝ (fun u => b (cornerPoint q) (c, u)) v η) -
            Punctured.cornerFactor (a (cornerPoint q) (c₀, v)) (cornerDerivative q)
              (fderiv ℝ (fun u => a (cornerPoint q) (c₀, u)) v η w +
                fderiv ℝ (fun u => b (cornerPoint q) (c₀, u)) v η)‖ ≤
          B * (1 + ‖cornerDerivative q‖ * ‖w‖) * ‖c - c₀‖ * ‖η‖ := by
  have h0c : (0 : ℝ) ∈ ({0} : Finset ℝ) := Finset.mem_singleton_self 0
  obtain ⟨BA, hBA0, δA, hδA, hUA, hA⟩ := exists_parameter_bounds hab.bounded_lead hab.isOpen
    (fun x hx => (contDiffOn_coeff_parameter hab hx).1) hr hc₀
  obtain ⟨BZ, hBZ0, δZ, hδZ, -, hZ⟩ := exists_parameter_bounds (hab.bounded_corner 0 h0c)
    hab.isOpen (fun x hx => (((((contDiffOn_coeff_parameter hab hx).2.const_smul
        ((cornerDeriv 0 (equivRealProdCLM.symm x))⁻¹).re).sub
      (((contDiffOn_coeff_parameter hab hx).1.clm_apply
        (contDiffOn_coeff_parameter hab hx).2).const_smul
          ((cornerDeriv 0 (equivRealProdCLM.symm x))⁻¹).im)).congr
      fun z _ => Punctured.cornerFactor_apply _ _ _).const_smul
        (punctureCut Punctured.hole 0 x))) hr hc₀
  set M := 1 + BA + BZ
  have hM : 1 ≤ M := by linarith
  refine ⟨60 * M ^ 4, by positivity, min δA δZ, lt_min hδA hδZ, fun c hc v hv q hq hqR w η => ?_⟩
  have hcA : c ∈ ball c₀ δA := ball_subset_ball (min_le_left _ _) hc
  have hcZ : c ∈ ball c₀ δZ := ball_subset_ball (min_le_right _ _) hc
  have hq3 : q.2 ≤ -3 := by linarith [abs_nonneg R]
  have hq0 : q.2 < 0 := by linarith
  have hcut := (corner_deep (R := R) hqR).2
  have hvρ := hv.trans_lt hr
  set p := cornerPoint q with hp
  have hpT : p ∈ FloerAnalysis.triangleStrip := (cornerPoint_mem hq hq0).1
  have hx' : p ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hpT
  have hρ : v ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 hvρ
  obtain ⟨a1, -, a3, a4⟩ := hA p hpT c hcA v hv
  obtain ⟨a1', a2', -, -⟩ := hA p hpT c₀ (mem_ball_self hδA) v hv
  obtain ⟨z1, -, z3, z4⟩ := hZ p hpT c hcZ v hv
  obtain ⟨z1', z2', -, -⟩ := hZ p hpT c₀ (mem_ball_self hδZ) v hv
  simp only [hcut, one_smul] at z1 z3 z4 z1' z2'
  have hB := cornerFactor_fderiv_parameter hab hpT (hUA hcA) hvρ
  have hB₀ := cornerFactor_fderiv_parameter hab hpT hc₀ hvρ
  have hk := cornerDerivative_eq hq0
  set κ := (cornerDeriv 0 (equivRealProdCLM.symm p))⁻¹
  have hμ := norm_cornerRatio_le (q := q) (by linarith)
  have hκ0 : κ ≠ 0 := fun h => cornerDerivative_ne_zero hq0 (by rw [hk, h, mul_zero])
  have hw : ‖κ‖ * ‖w‖ ≤ 2 * (‖cornerDerivative q‖ * ‖w‖) := by
    rw [hk, norm_mul, ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hμ.1, norm_nonneg κ]) (norm_nonneg w)
  have hle : ∀ {x e B : ℝ}, B ≤ M → x ≤ B * ‖c - c₀‖ → x ≤ M * ‖c - c₀‖ := fun hB h =>
    h.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have key := norm_cornerFactor_term_sub_le (A := a p (c, v)) (A₀ := a p (c₀, v))
    (DA := fderiv ℝ (fun u => a p (c, u)) v) (DA₀ := fderiv ℝ (fun u => a p (c₀, u)) v)
    (DB := fderiv ℝ (fun u => b p (c, u)) v) (DB₀ := fderiv ℝ (fun u => b p (c₀, u)) v)
    (DZ := fderiv ℝ (fun u => Punctured.cornerZero a b 0 p (c, u)) v)
    (DZ₀ := fderiv ℝ (fun u => Punctured.cornerZero a b 0 p (c₀, u)) v)
    (Z := Punctured.cornerZero a b 0 p (c, v)) (Z₀ := Punctured.cornerZero a b 0 p (c₀, v)) (hab.sq_lead p hx' _ ⟨hUA hcA, hρ⟩)
    (hab.sq_lead p hx' _ ⟨hc₀, hρ⟩) hM (norm_nonneg (c - c₀)) hμ.2 hκ0 hw (a1.trans (by linarith))
    (a1'.trans (by linarith)) (a2'.trans (by linarith)) (z2'.trans (by linarith))
    (z1.trans (by linarith)) (z1'.trans (by linarith)) (a3.trans (by gcongr; linarith))
    (a4.trans (by gcongr; linarith)) (z4.trans (by gcongr; linarith))
    (z3.trans (by gcongr; linarith)) hB hB₀ η
  rw [← hk] at key
  refine key.trans ?_
  have h4 : 30 * M ^ 4 * (2 * (‖cornerDerivative q‖ * ‖w‖) + 1) ≤
      60 * M ^ 4 * (1 + ‖cornerDerivative q‖ * ‖w‖) := by
    have : 0 ≤ M ^ 4 := by positivity
    linarith
  gcongr

/-- The term of the linearised equation is continuous in the parameter, the point, the value and
the derivative in time. -/
theorem continuousOn_parameter_term (η : Fin d → ℂ) :
    ContinuousOn (fun z : P × ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
      fderiv ℝ (fun w => a z.2.1.1 (z.1, w)) z.2.1.2 η z.2.2 +
        fderiv ℝ (fun w => b z.2.1.1 (z.1, w)) z.2.1.2 η)
      (U ×ˢ (FloerAnalysis.triangleStrip ×ˢ ball 0 ρ) ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (FloerAnalysis.triangleStrip ×ˢ U ×ˢ ball (0 : Fin d → ℂ) ρ) :=
    uniqueDiffOn_triangleStrip.prod (hab.isOpen.uniqueDiffOn.prod isOpen_ball.uniqueDiffOn)
  have hfib : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {F : (ℝ × ℝ) × P × (Fin d → ℂ) → Z},
      ContDiffOn ℝ ∞ F (FloerAnalysis.triangleStrip ×ˢ U ×ˢ ball 0 ρ) →
      ContinuousOn (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => fderiv ℝ (fun w => F (q.1, q.2.1, w)) q.2.2)
        (FloerAnalysis.triangleStrip ×ˢ U ×ˢ ball 0 ρ) := by
    intro Z _ _ F hF
    refine ((hF.continuousOn_fderivWithin hu (by simp)).clm_comp (continuousOn_const
      (c := (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × (Fin d → ℂ))).comp
        (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))))).congr fun q hq => ?_
    have hin : HasFDerivAt (fun w : Fin d → ℂ => (q.1, q.2.1, w))
        ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × (Fin d → ℂ))).comp
          (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))) q.2.2 :=
      (hasFDerivAt_prodMk_right q.1 (q.2.1, q.2.2)).comp q.2.2
        (hasFDerivAt_prodMk_right q.2.1 q.2.2)
    exact (((hF.differentiableOn (by simp) q hq).hasFDerivWithinAt.comp q.2.2
      hin.hasFDerivWithinAt fun w hw => (⟨hq.1, hq.2.1, hw⟩ : (q.1, q.2.1, w) ∈
        FloerAnalysis.triangleStrip ×ˢ U ×ˢ ball (0 : Fin d → ℂ) ρ)).hasFDerivAt
          (isOpen_ball.mem_nhds hq.2.2)).fderiv
  have hA := hfib (hab.contDiffOn_lead.mono fun q hq => ⟨puncturedStrip_zero.symm ▸ hq.1, hq.2⟩)
  have hB := hfib (hab.contDiffOn_zero.mono fun q hq => ⟨puncturedStrip_zero.symm ▸ hq.1, hq.2⟩)
  have hin : Continuous fun z : P × ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
      (z.2.1.1, z.1, z.2.1.2) := by fun_prop
  have hm : MapsTo (fun z : P × ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) => (z.2.1.1, z.1, z.2.1.2))
      (U ×ˢ (FloerAnalysis.triangleStrip ×ˢ ball 0 ρ) ×ˢ univ)
      (FloerAnalysis.triangleStrip ×ˢ U ×ˢ ball 0 ρ) := fun z hz => ⟨hz.2.1.1, hz.1, hz.2.1.2⟩
  exact (((hA.comp hin.continuousOn hm).clm_apply continuousOn_const).clm_apply
    (by fun_prop)).add ((hB.comp hin.continuousOn hm).clm_apply continuousOn_const)

end Coefficients

end FarFloer.Signs

end
