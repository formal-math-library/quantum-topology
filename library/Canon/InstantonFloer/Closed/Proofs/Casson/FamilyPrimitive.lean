/-
Primitives of twisted forms in families.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FrameMeanValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodMap

/-!
# Primitives in families

Where the connection `A q` and the form `b q` move continuously with a parameter, so does a
function with covariant derivative `b q` on a preconnected open set as soon as one of its values
does: the change of its length along the frame is bounded by the change of the data, as the
bracket with `A q` is orthogonal to it.  So based primitives and parallel extensions are
continuous linear families; no flatness is needed for that.

## Main results

* `FarTopology.InstantonClosed.Casson.continuousOn_family_of_covDeriv_eq`: continuity.
* `FarTopology.InstantonClosed.Casson.exists_primitive_family`: linear families with given values.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {Q : Type*} [TopologicalSpace Q] {U : Set M}

/-- **A primitive moves continuously** with the connection, the form and one of its values. -/
theorem continuousOn_family_of_covDeriv_eq (hU : IsOpen U) (hUc : IsPreconnected U)
    {A b : Q → Form M} (hA : ∀ q, IsConnection (A q))
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ U))
    (hbc : ∀ a, ContinuousOn (fun p : Q × M => b p.1 a p.2) (univ ×ˢ U))
    {ψ : Q → M → ℍ[ℝ]} (hψ : ∀ q, IsPrimitiveOn e (A q) (b q) U (ψ q))
    {x₀ : M} (hx₀ : x₀ ∈ U) (h₀ : Continuous fun q => ψ q x₀) :
    ContinuousOn (fun p : Q × M => ψ p.1 p.2) (univ ×ˢ U) := by
  rintro ⟨q₀, y₀⟩ ⟨-, hy₀⟩
  -- the forcing of the difference from the parameter `q₀`
  let r : Fin 3 → Q × M → ℍ[ℝ] := fun a p => (b p.1 a p.2 - b q₀ a p.2) -
    ⁅A p.1 a p.2 - A q₀ a p.2, ψ q₀ p.2⁆
  have hslice : ∀ a, ∀ {c : Q → Form M}, ContinuousOn (fun p : Q × M => c p.1 a p.2)
      (univ ×ˢ U) → ContinuousOn (fun p : Q × M => c p.1 a p.2 - c q₀ a p.2) (univ ×ˢ U) :=
    fun a c hc => hc.sub (hc.comp (f := fun p : Q × M => (q₀, p.2)) (by fun_prop)
      fun p hp => ⟨trivial, hp.2⟩)
  have hψ₀ : ContinuousOn (fun p : Q × M => ψ q₀ p.2) (univ ×ˢ U) :=
    ContinuousOn.comp (g := ψ q₀) (t := U)
      (fun y hy => (hψ q₀ y hy).1.continuousAt.continuousWithinAt) continuousOn_snd fun p hp => hp.2
  have hr : ∀ a, ContinuousOn (r a) (univ ×ˢ U) := fun a => by
    simp only [r, Ring.lie_def]
    exact (hslice a (hbc a)).sub (((hslice a (hAc a)).mul hψ₀).sub (hψ₀.mul (hslice a (hAc a))))
  -- near each point the difference has one limit
  let Good : M → Prop := fun y => Tendsto (fun q => ψ q y) (𝓝 q₀) (𝓝 (ψ q₀ y))
  have hloc : ∀ y ∈ U, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ y' ∈ V, Good y' → ∀ ε > (0 : ℝ),
      ∀ᶠ q in 𝓝 q₀, ∀ z ∈ V, ‖ψ q z - ψ q₀ z‖ < ε := by
    intro y hy
    obtain ⟨V, K, C, hV, hyV, hVK, hKU, hK, hC, hle⟩ :=
      Manifold.exists_norm_sub_le_of_frameDeriv e.isFrame hU hy
    refine ⟨V, hV, hyV, hVK.trans hKU, fun y' hy' hgood ε hε => ?_⟩
    set η : ℝ := ε / (4 * (C + 1))
    have hη : 0 < η := by positivity
    have hev : ∀ᶠ q in 𝓝 q₀, ∀ z ∈ K, ∀ a, ‖r a (q, z)‖ < η := by
      refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
      refine eventually_all.2 fun a => ?_
      have hc : ContinuousAt (r a) (q₀, z) :=
        (hr a).continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hKU hz⟩)
      exact hc.norm.eventually (Iio_mem_nhds (by simpa [r, Ring.lie_def] using hη))
    filter_upwards [hev, hgood.eventually (Metric.ball_mem_nhds _ hη)] with q hq hq' z hz
    rw [dist_eq_norm] at hq'
    let δ : M → ℍ[ℝ] := fun w => ψ q w - ψ q₀ w
    let f : M → ℝ := fun w => √(‖δ w‖ ^ 2 + η ^ 2)
    have hδd : ∀ w ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) δ w := fun w hw =>
      ((hψ q w hw).1.sub (hψ q₀ w hw).1).mdifferentiableAt (by simp)
    have hf : ∀ w ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ) f w ∧
        ∀ a, ‖Manifold.frameDeriv e.toFun a f w‖ ≤ ‖r a (q, w)‖ := by
      intro w hw
      have hpos : 0 < ‖δ w‖ ^ 2 + η ^ 2 := by positivity
      have hn := ((hasStrictFDerivAt_norm_sq (δ w)).hasFDerivAt.add_const (η ^ 2)).sqrt hpos.ne'
      refine ⟨hn.differentiableAt.mdifferentiableAt.comp w (hδd w hw), fun a => ?_⟩
      have he : e.deriv a δ w = r a (q, w) - ⁅A q a w, δ w⁆ := by
        have h₁ := (hψ q w hw).2.2 a
        have h₂ := (hψ q₀ w hw).2.2 a
        have hs : e.deriv a δ w = e.deriv a (ψ q) w - e.deriv a (ψ q₀) w := by
          rw [show δ = fun y => ψ q y + ((-1 : ℝ) • ψ q₀) y from
              funext fun y => by simp [δ, sub_eq_add_neg],
            e.deriv_fun_add a ((hψ q w hw).1.mdifferentiableAt (by simp))
              (((hψ q₀ w hw).1.mdifferentiableAt (by simp)).const_smul (-1 : ℝ)),
            e.deriv_const_smul a (-1) ((hψ q₀ w hw).1.mdifferentiableAt (by simp))]
          simp [sub_eq_add_neg]
        simp only [covDeriv] at h₁ h₂
        rw [hs, eq_sub_of_add_eq h₁, eq_sub_of_add_eq h₂]
        simp only [r, δ, Ring.lie_def, mul_sub, sub_mul]
        abel
      have horth : ⟪δ w, ⁅A q a w, δ w⁆⟫ = 0 := by
        simp [Quaternion.inner_def, Ring.lie_def, (hA q a).2 w]
        ring
      have hd : Manifold.frameDeriv e.toFun a f w =
          (1 / (2 * √(‖δ w‖ ^ 2 + η ^ 2))) * (2 * ⟪δ w, r a (q, w)⟫) := by
        show mfderiv (𝓡 3) 𝓘(ℝ) ((fun p : ℍ[ℝ] => √(‖p‖ ^ 2 + η ^ 2)) ∘ δ) w _ = _
        rw [mfderiv_comp w hn.differentiableAt.mdifferentiableAt (hδd w hw), mfderiv_eq_fderiv,
          hn.fderiv]
        show (1 / (2 * √(‖δ w‖ ^ 2 + η ^ 2))) * ((2 • innerSL ℝ (δ w)) (e.deriv a δ w)) = _
        rw [he, smul_apply, innerSL_apply_apply, inner_sub_right, horth, sub_zero, nsmul_eq_mul]
        norm_num
      have hsq : ‖δ w‖ ≤ √(‖δ w‖ ^ 2 + η ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg η))
      rw [hd, Real.norm_eq_abs, ← mul_assoc, one_div_mul_eq_div, abs_mul,
        show (2 : ℝ) / (2 * √(‖δ w‖ ^ 2 + η ^ 2)) = (√(‖δ w‖ ^ 2 + η ^ 2))⁻¹ by field_simp,
        abs_inv, abs_of_pos (Real.sqrt_pos.2 hpos), inv_mul_le_iff₀ (Real.sqrt_pos.2 hpos)]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
    have hb := hle f η hη.le (fun w hw => (hf w (hKU hw)).1)
      (fun w hw a => ((hf w (hKU hw)).2 a).trans (hq w hw a).le) z hz y' hy'
    have hfy : f y' ≤ 2 * η := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hlt : ‖δ y'‖ ≤ η := hq'.le
      nlinarith [norm_nonneg (δ y')]
    have hfz : ‖δ z‖ ≤ f z := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg η))
    rw [Real.norm_eq_abs] at hb
    have h3 : ‖δ z‖ ≤ (C + 2) * η := by linarith [abs_le.1 hb]
    refine h3.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  -- so the continuous values spread over the set
  have hall : ∀ y ∈ U, Good y := by
    have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hUc
    have hlc : IsLocallyConstant fun y : U => Good y.1 := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
      obtain ⟨V, hV, hyV, -, h⟩ := hloc y y.2
      have hstep : ∀ z ∈ V, ∀ z' ∈ V, Good z → Good z' := fun z hz z' hz' hg =>
        Metric.tendsto_nhds.2 fun ε hε => (h z hz hg ε hε).mono fun q hq => by
          rw [dist_eq_norm]
          exact hq z' hz'
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hV.mem_nhds hyV)] with y' hy'
      exact propext ⟨hstep _ hy' _ hyV, hstep _ hyV _ hy'⟩
    intro y hy
    have heq := hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x₀, hx₀⟩
    simp only at heq
    rw [heq]
    exact h₀.tendsto q₀
  obtain ⟨V, hV, hyV, hVU, h⟩ := hloc y₀ hy₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hev₀ : ∀ᶠ p : Q × M in 𝓝 (q₀, y₀), ‖ψ q₀ p.2 - ψ q₀ y₀‖ < ε / 2 := by
    have hc : ContinuousAt (fun p : Q × M => ψ q₀ p.2) (q₀, y₀) :=
      ContinuousAt.comp (g := ψ q₀) (hψ q₀ y₀ hy₀).1.continuousAt continuousAt_snd
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε)
  refine Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [(continuous_fst.tendsto (q₀, y₀)).eventually
      (h y₀ hyV (hall y₀ hy₀) (ε / 2) (half_pos hε)),
    (continuous_snd.tendsto (q₀, y₀)).eventually (hV.mem_nhds hyV), hev₀] with p hp hpV hp₀
  rw [dist_eq_norm]
  calc ‖ψ p.1 p.2 - ψ q₀ y₀‖ ≤ ‖ψ p.1 p.2 - ψ q₀ p.2‖ + ‖ψ q₀ p.2 - ψ q₀ y₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith [hp p.2 hpV]

/-- The derivatives of a continuous family of primitives are continuous. -/
theorem continuousOn_deriv_family_of_covDeriv_eq {A b : Q → Form M}
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ U))
    (hbc : ∀ a, ContinuousOn (fun p : Q × M => b p.1 a p.2) (univ ×ˢ U))
    {ψ : Q → M → ℍ[ℝ]} (hψ : ∀ q, IsPrimitiveOn e (A q) (b q) U (ψ q))
    (hψc : ContinuousOn (fun p : Q × M => ψ p.1 p.2) (univ ×ˢ U)) (a : Fin 3) :
    ContinuousOn (fun p : Q × M => e.deriv a (ψ p.1) p.2) (univ ×ˢ U) :=
  ((hbc a).sub (((hAc a).mul hψc).sub (hψc.mul (hAc a)))).congr fun p hp => by
    have h := (hψ p.1 p.2 hp.2).2.2 a
    simp only [covDeriv, Ring.lie_def] at h
    exact eq_sub_of_add_eq h

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- **Linear families of primitives.**  If each form of a linear family has on a preconnected open
set a primitive with the given value at a point, these form a linear family, continuous with the
connections, the forms and the values. -/
theorem exists_primitive_family (hU : IsOpen U) (hUc : IsPreconnected U) {A : Q → Form M}
    (hA : ∀ q, IsConnection (A q))
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ U))
    {b : Q → F →ₗ[ℝ] Form M}
    (hbc : ∀ f a, ContinuousOn (fun p : Q × M => b p.1 f a p.2) (univ ×ˢ U))
    {x₀ : M} (hx₀ : x₀ ∈ U) {η : Q → F →ₗ[ℝ] ℍ[ℝ]} (hη : ∀ f, Continuous fun q => η q f)
    (hex : ∀ q f, ∃ ψ, ψ x₀ = η q f ∧ IsPrimitiveOn e (A q) (b q f) U ψ) :
    ∃ ψ : Q → F →ₗ[ℝ] M → ℍ[ℝ], ∀ f, (∀ q, ψ q f x₀ = η q f) ∧
      (∀ q, IsPrimitiveOn e (A q) (b q f) U (ψ q f)) ∧
      ContinuousOn (fun p : Q × M => ψ p.1 f p.2) (univ ×ˢ U) ∧
      ∀ a, ContinuousOn (fun p : Q × M => e.deriv a (ψ p.1 f) p.2) (univ ×ˢ U) := by
  classical
  choose φ hφ₀ hφ using hex
  have huniq : ∀ q f (γ : M → ℍ[ℝ]), IsPrimitiveOn e (A q) (b q f) U γ → γ x₀ = η q f →
      EqOn (φ q f) γ U := fun q f γ hγ h0 =>
    eqOn_of_covDeriv_eq (hA q) hU hUc (fun y hy => (hφ q f y hy).1.mdifferentiableAt (by simp))
      (fun y hy => (hγ y hy).1.mdifferentiableAt (by simp))
      (fun y hy a => by rw [(hφ q f y hy).2.2 a, (hγ y hy).2.2 a]) hx₀ ((hφ₀ q f).trans h0.symm)
  let ψ : Q → F →ₗ[ℝ] M → ℍ[ℝ] := fun q =>
    { toFun := fun f => U.indicator (φ q f)
      map_add' := fun f g => by
        funext y
        by_cases hy : y ∈ U
        · simp only [Pi.add_apply, indicator_of_mem hy]
          exact huniq q (f + g) (φ q f + φ q g)
            (by simpa [map_add] using (hφ q f).add (hφ q g))
            (by simp [hφ₀, map_add]) hy
        · simp [indicator_of_notMem hy]
      map_smul' := fun c f => by
        funext y
        by_cases hy : y ∈ U
        · simp only [Pi.smul_apply, RingHom.id_apply, indicator_of_mem hy]
          exact huniq q (c • f) (c • φ q f) (by simpa [map_smul] using (hφ q f).smul c)
            (by simp [hφ₀, map_smul]) hy
        · simp [indicator_of_notMem hy] }
  have hψ : ∀ q f, IsPrimitiveOn e (A q) (b q f) U (ψ q f) := fun q f y hy => by
    have he : ψ q f =ᶠ[𝓝 y] φ q f := (eqOn_indicator.eventuallyEq_of_mem (hU.mem_nhds hy))
    obtain ⟨h1, h2, h3⟩ := hφ q f y hy
    refine ⟨h1.congr_of_eventuallyEq he, by rw [he.eq_of_nhds, h2], fun a => ?_⟩
    rw [← h3 a]
    simp only [covDeriv, deriv_congr_germ e a he, he.eq_of_nhds]
  have h0 : ∀ q f, ψ q f x₀ = η q f := fun q f =>
    (indicator_of_mem hx₀ _).trans (hφ₀ q f)
  refine ⟨ψ, fun f => ⟨fun q => h0 q f, fun q => hψ q f, ?_⟩⟩
  have hc := continuousOn_family_of_covDeriv_eq hU hUc hA hAc (b := fun q => b q f) (hbc f)
    (fun q => hψ q f) hx₀ ((hη f).congr fun q => (h0 q f).symm)
  exact ⟨hc, continuousOn_deriv_family_of_covDeriv_eq hAc (b := fun q => b q f) (hbc f)
    (fun q => hψ q f) hc⟩

end FarTopology.InstantonClosed.Casson

end
