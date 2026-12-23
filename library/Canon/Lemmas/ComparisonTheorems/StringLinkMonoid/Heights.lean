/-
The heights of the arcs of a string link near the two faces of the thickened surface.
-/
import Canon.Clasper.StringLink
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Clasper.SweptLink
import Canon.Lemmas.Links3.ProperLink.Ambient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The heights of the arcs of a string link

The arcs of a string link in `S × [0, 1]` are not tangent to the two faces at their end points, so
that their heights increase there.  Near the faces the height can therefore serve as the parameter
of an arc.  It can also be pulled towards the given parameter so that it increases all the time: the
pull is switched on by a step whose slope at the place `s` is small compared with `1 / s`.

## Main results

* `ComparisonTheorems.StringLinkMonoid.eventually_exists_weight`: a compact family of functions that
  increase near `0` and `1` can be made the identity near both places, and they increase near both
  places all the time.
* `ComparisonTheorems.StringLinkMonoid.exists_diffeomorph_height`: the arcs of a string link have
  parameters that are their heights near both ends.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

open Clasper

/-! ### Making functions the identity near two places -/

/-- A smooth step from `0` to `1` before the place `δ` whose slope at `s` is at most `κ / s`. -/
theorem exists_slow_step {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ s, ρ s ∈ Icc (0 : ℝ) 1) ∧ (∃ ε > 0, ∀ s ≤ ε, ρ s = 0) ∧ (∀ s, δ ≤ s → ρ s = 1) ∧
      ∀ s, |s * deriv ρ s| ≤ κ := by
  set f : ℝ → ℝ := fun s => Real.smoothTransition (1 + κ / 15 * Real.log (s / δ)) with hf
  set ε : ℝ := δ * Real.exp (-(15 / κ)) with hε
  have hε0 : 0 < ε := by positivity
  have hlow : ∀ s, 0 < s → s ≤ ε → f s = 0 := fun s hs hsε => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : Real.log (s / δ) ≤ -(15 / κ) := by
      rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hδ, mul_comm]
      exact hsε
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ κ / 15 by positivity)
    have h3 : κ / 15 * -(15 / κ) = -1 := by field_simp
    linarith
  have hd : ∀ s, 0 < s → ContDiffAt ℝ ∞ f s := fun s hs =>
    Real.smoothTransition.contDiffAt.comp s (contDiffAt_const.add (contDiffAt_const.mul
      ((contDiffAt_id.div_const δ).log (by positivity))))
  have hder : ∀ s, 0 < s → HasDerivAt f
      (deriv Real.smoothTransition (1 + κ / 15 * Real.log (s / δ)) * (κ / 15 * s⁻¹)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => 1 + κ / 15 * Real.log (s / δ)) (κ / 15 * s⁻¹) s :=
      ((((hasDerivAt_id' s).div_const δ).log (div_pos hs hδ).ne').const_mul (κ / 15)).const_add 1
        |>.congr_deriv (by field_simp)
    exact (Real.hasDerivAt_smoothTransition _).comp s h1
  have hzero : ∀ s < ε, (fun s => if s ≤ 0 then 0 else f s) =ᶠ[𝓝 s] fun _ => 0 := fun s hs => by
    filter_upwards [gt_mem_nhds hs] with r hr
    split_ifs with h
    · rfl
    · exact hlow r (not_le.1 h) hr.le
  have hpos : ∀ s, 0 < s → (fun s => if s ≤ 0 then 0 else f s) =ᶠ[𝓝 s] f := fun s hs => by
    filter_upwards [lt_mem_nhds hs] with r hr
    exact if_neg (not_le.2 hr)
  refine ⟨fun s => if s ≤ 0 then 0 else f s, contDiff_iff_contDiffAt.2 fun s => ?_, fun s => ?_,
    ⟨ε, hε0, fun s hs => ?_⟩, fun s hs => ?_, fun s => ?_⟩
  · rcases lt_or_ge s ε with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero s h)
    · exact (hd s (hε0.trans_le h)).congr_of_eventuallyEq (hpos s (hε0.trans_le h))
  · dsimp only
    split_ifs
    · simp
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · dsimp only
    split_ifs with h
    · rfl
    · exact hlow s (not_le.1 h) hs
  · dsimp only
    rw [if_neg (not_le.2 (hδ.trans_le hs))]
    refine Real.smoothTransition.one_of_one_le ?_
    have := Real.log_nonneg ((one_le_div hδ).2 hs)
    nlinarith
  · rcases lt_or_ge s ε with h | h
    · rw [(hzero s h).deriv_eq, deriv_const, mul_zero, abs_zero]
      exact hκ.le
    · have hs := hε0.trans_le h
      rw [(hpos s hs).deriv_eq, (hder s hs).deriv]
      have h1 := Real.deriv_smoothTransition_le (1 + κ / 15 * Real.log (s / δ))
      have h2 := Real.deriv_smoothTransition_nonneg (1 + κ / 15 * Real.log (s / δ))
      generalize deriv Real.smoothTransition (1 + κ / 15 * Real.log (s / δ)) = p at *
      rw [show s * (p * (κ / 15 * s⁻¹)) = p * (κ / 15) by field_simp, abs_of_nonneg (by positivity)]
      nlinarith

/-- The functions of a compact family that leave the value `0` upwards at the place `0` stay
increasing near `0` when a slow step pulls them towards the identity there. -/
theorem eventually_deriv_pull_pos {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {K : Set ℝ}
    (hK : IsCompact K) (h0 : ∀ t ∈ K, G (t, 0) = 0)
    (hpos : ∀ t ∈ K, 0 < deriv (fun s => G (t, s)) 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ρ : ℝ → ℝ, Differentiable ℝ ρ → (∀ s, ρ s ∈ Icc (0 : ℝ) 1) →
      (∀ s, |s * deriv ρ s| ≤ r) → ∀ t ∈ K, ∀ s ∈ Icc 0 r,
        0 < deriv (fun s => s + ρ s * (G (t, s) - s)) s := by
  set D : ℝ × ℝ → ℝ := fun z => fderiv ℝ G z (0, 1) with hD
  have hDc : Continuous D := (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hder : ∀ t s, HasDerivAt (fun s => G (t, s)) (D (t, s)) s := fun t s =>
    (hG.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  obtain ⟨m, hm, hmD⟩ : ∃ m > 0, ∀ t ∈ K, m ≤ D (t, 0) :=
    hK.exists_forall_le' (hDc.comp (by fun_prop)).continuousOn fun t ht =>
      (hpos t ht).trans_eq (hder t 0).deriv
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ K, ‖D (t, 0) - 1‖ ≤ C :=
    hK.exists_bound_of_continuousOn ((hDc.comp (by fun_prop)).sub continuous_const).continuousOn
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, m / 2 < D (t, s) ∧ ‖D (t, s) - 1‖ < |C| + 1 := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    have h1 : Continuous fun z : ℝ × ℝ => D (z.2, z.1) := hDc.comp (by fun_prop)
    have h2 : Continuous fun z : ℝ × ℝ => ‖D (z.2, z.1) - 1‖ := (h1.sub continuous_const).norm
    exact (h1.continuousAt.eventually (lt_mem_nhds (by linarith [hmD t ht]))).and
      (h2.continuousAt.eventually (gt_mem_nhds (by linarith [hC t ht, le_abs_self C])))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set c := min m 1 with hc
  have hc0 : 0 < c := lt_min hm one_pos
  filter_upwards [Ioo_mem_nhdsGT hη, Ioo_mem_nhdsGT (show 0 < c / (4 * (|C| + 1)) by positivity)]
    with r hr hr' ρ hρ hρ1 hρr t ht s hs
  have hb : ∀ x ∈ Icc 0 r, m / 2 < D (t, x) ∧ ‖D (t, x) - 1‖ < |C| + 1 := fun x hx =>
    hball (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
              exact hx.2.trans_lt hr.2) t ht
  have hG1 : ‖G (t, s) - s‖ ≤ (|C| + 1) * s := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
      (f := fun s => G (t, s) - s) (f' := fun s => D (t, s) - 1)
      (fun x _ => ((hder t x).sub (hasDerivAt_id' x)).hasDerivWithinAt)
      (fun x hx => (hb x ⟨hx.1, hx.2.le.trans hs.2⟩).2.le) s ⟨hs.1, le_rfl⟩
    simpa [h0 t ht] using this
  have hd : HasDerivAt (fun s => s + ρ s * (G (t, s) - s))
      (1 + (deriv ρ s * (G (t, s) - s) + ρ s * (D (t, s) - 1))) s :=
    (hasDerivAt_id' s).add ((hρ s).hasDerivAt.mul ((hder t s).sub (hasDerivAt_id' s)))
  rw [hd.deriv]
  have h1 : |deriv ρ s * (G (t, s) - s)| ≤ c / 4 := by
    rw [abs_mul]
    calc _ ≤ |deriv ρ s| * ((|C| + 1) * s) := mul_le_mul_of_nonneg_left hG1 (abs_nonneg _)
      _ = (|C| + 1) * |s * deriv ρ s| := by rw [abs_mul, abs_of_nonneg hs.1]; ring
      _ ≤ (|C| + 1) * (c / (4 * (|C| + 1))) :=
        mul_le_mul_of_nonneg_left ((hρr s).trans hr'.2.le) (by positivity)
      _ = c / 4 := by field_simp
  have h2 := (abs_le.1 h1).1
  have h3 := (hb s hs).1
  have h4 := hρ1 s
  nlinarith [mul_nonneg h4.1 (sub_nonneg.2 h3.le), mul_nonneg (sub_nonneg.2 h4.2) hc0.le,
    min_le_left m 1, min_le_right m 1, h4.1, h4.2]

/-- Functions of a compact family that increase from the value `0` at `0` and to the value `1` at
`1` can be made the identity near both places in such a way that they stay increasing nearby, and
likewise the identity can be made to agree with them near both places. -/
theorem eventually_exists_weight {n : ℕ} {G : Fin n → ℝ × ℝ → ℝ} (hG : ∀ i, ContDiff ℝ ∞ (G i))
    {K : Set ℝ} (hK : IsCompact K) (h01 : ∀ i, ∀ t ∈ K, G i (t, 0) = 0 ∧ G i (t, 1) = 1)
    (hpos : ∀ i, ∀ t ∈ K,
      0 < deriv (fun s => G i (t, s)) 0 ∧ 0 < deriv (fun s => G i (t, s)) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ δ > 0, ∃ W : ℝ → ℝ, ContDiff ℝ ∞ W ∧ (∀ s, W s ∈ Icc (0 : ℝ) 1) ∧
      (∃ ε > 0, ∀ s, s ≤ ε ∨ 1 - ε ≤ s → W s = 0) ∧ (∀ s ∈ Icc δ (1 - δ), W s = 1) ∧
      ∀ i, ∀ t ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ r ∨ 1 - r ≤ s →
        0 < deriv (fun s => s + W s * (G i (t, s) - s)) s ∧
        0 < deriv (fun s => s + (1 - W s) * (G i (t, s) - s)) s := by
  have hGt : ∀ i t, Differentiable ℝ fun s => G i (t, s) := fun i t =>
    ((hG i).comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (t, s))).differentiable (by simp)
  have hbot : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, _ := eventually_all.2 fun i =>
    eventually_deriv_pull_pos (hG i) hK (fun t ht => (h01 i t ht).1) fun t ht => (hpos i t ht).1
  have htop : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, _ := eventually_all.2 fun i =>
    eventually_deriv_pull_pos (G := fun z => 1 - G i (z.1, 1 - z.2))
      (contDiff_const.sub ((hG i).comp (by fun_prop))) hK
      (fun t ht => by simp [(h01 i t ht).2]) fun t ht => by
        have h := ((hGt i t (1 - 0)).hasDerivAt.comp_const_sub 1 0).const_sub 1
        rw [h.deriv, neg_neg, sub_zero]
        exact (hpos i t ht).2
  filter_upwards [hbot, htop, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with r hb hT hr δ hδ
  obtain ⟨ρ, hρ, hρ01, ⟨ε, hε, hρ0⟩, hρ1, hρr⟩ :=
    exists_slow_step hr.1 (lt_min hδ (show (0 : ℝ) < 1 / 2 by norm_num))
  have hhalf : ∀ s, 1 / 2 ≤ s → ρ s = 1 := fun s hs => hρ1 s ((min_le_right _ _).trans hs)
  -- the weight `w` is `ρ` or `1 - ρ`
  have key : ∀ w V : ℝ → ℝ, Differentiable ℝ w → (∀ s, w s ∈ Icc (0 : ℝ) 1) →
      (∀ s, |s * deriv w s| ≤ r) → (∀ s ≤ 1 / 2, V s = w s) → (∀ s, 1 / 2 ≤ s → V s = w (1 - s)) →
      ∀ i, ∀ t ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ r ∨ 1 - r ≤ s →
        0 < deriv (fun s => s + V s * (G i (t, s) - s)) s := by
    intro w V hw hw01 hwr hV hV' i t ht s hs hsr
    rcases hsr with hsr | hsr
    · have h : (fun s => s + V s * (G i (t, s) - s)) =ᶠ[𝓝 s]
          fun s => s + w s * (G i (t, s) - s) := by
        filter_upwards [gt_mem_nhds (show s < 1 / 2 by linarith [hr.2])] with u hu
        rw [hV u hu.le]
      rw [h.deriv_eq]
      exact hb i w hw hw01 hwr t ht s ⟨hs.1, hsr⟩
    · have h : (fun s => s + V s * (G i (t, s) - s)) =ᶠ[𝓝 s]
          fun s => 1 - (fun u => u + w u * (1 - G i (t, 1 - u) - u)) (1 - s) := by
        filter_upwards [lt_mem_nhds (show 1 / 2 < s by linarith [hr.2])] with u hu
        rw [hV' u hu.le]
        simp only [sub_sub_cancel]
        ring
      have h1 := hT i w hw hw01 hwr t ht (1 - s) ⟨by linarith [hs.2], by linarith⟩
      have h2 : DifferentiableAt ℝ (fun u => u + w u * (1 - G i (t, 1 - u) - u)) (1 - s) :=
        differentiableAt_of_deriv_ne_zero h1.ne'
      rw [h.deriv_eq, ((h2.hasDerivAt.comp_const_sub 1 s).const_sub 1).deriv, neg_neg]
      exact h1
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hW : ∀ s ≤ 1 / 2, ρ s * ρ (1 - s) = ρ s := fun s hs => by
    rw [hhalf (1 - s) (by linarith), mul_one]
  have hW' : ∀ s, 1 / 2 ≤ s → ρ s * ρ (1 - s) = ρ (1 - s) := fun s hs => by
    rw [hhalf s hs, one_mul]
  refine ⟨fun s => ρ s * ρ (1 - s), hρ.mul (hρ.comp (by fun_prop)), fun s =>
    ⟨mul_nonneg (hρ01 _).1 (hρ01 _).1, mul_le_one₀ (hρ01 _).2 (hρ01 _).1 (hρ01 _).2⟩,
    ⟨ε, hε, fun s hs => ?_⟩, fun s hs => ?_, fun i t ht s hs hsr =>
      ⟨key ρ _ hρd hρ01 hρr hW hW' i t ht s hs hsr, key (fun s => 1 - ρ s) _ (hρd.const_sub 1)
        (fun s => ⟨sub_nonneg.2 (hρ01 s).2, sub_le_self _ (hρ01 s).1⟩) (fun s => ?_)
        (fun s hs => congrArg _ (hW s hs)) (fun s hs => congrArg _ (hW' s hs)) i t ht s hs hsr⟩⟩
  · rcases hs with hs | hs
    · exact mul_eq_zero_of_left (hρ0 s hs) _
    · exact mul_eq_zero_of_right _ (hρ0 (1 - s) (by linarith))
  · dsimp only
    rw [hρ1 s ((min_le_left _ _).trans hs.1), one_mul]
    exact hρ1 (1 - s) ((min_le_left _ _).trans (by linarith [hs.2]))
  · rw [deriv_const_sub, mul_neg, abs_neg]
    exact hρr s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n → S}

/-! ### The heights of the arcs -/

/-- At both ends the height of an arc of a string link increases, because the arc is not tangent to
the two faces. -/
theorem deriv_height_pos (γ : StringLink I x) {i : Fin n} {g : ℝ → ℝ}
    {e : unitInterval} (hg : DifferentiableAt ℝ g e)
    (h : ∀ t : unitInterval, g t = (γ.arc i t).2) (he : (e : ℝ) = 0 ∨ (e : ℝ) = 1) :
    0 < deriv g e := by
  have harc := (γ.arc_contMDiff i).mdifferentiableAt (x := e) (by simp)
  refine lt_of_le_of_ne' ?_ fun h0 => ?_
  · -- the heights lie between those of the two faces
    have h01 : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (0 : ℝ) 1 := fun s hs => by
      rw [h ⟨s, hs⟩]
      exact (γ.arc i _).2.2
    rcases he with he | he
    · obtain rfl : e = 0 := Subtype.ext he
      have hg0 : g 0 = 0 := by
        have := h 0
        rw [γ.arc_zero] at this
        simpa using this
      refine ge_of_tendsto hg.hasDerivAt.tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [he, zero_add, hg0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht.1.le) (h01 t ⟨ht.1.le, ht.2.le⟩).1
    · obtain rfl : e = 1 := Subtype.ext he
      have hg1 : g 1 = 1 := by
        have := h 1
        rw [γ.arc_one] at this
        simpa using this
      refine ge_of_tendsto hg.hasDerivAt.tendsto_slope_zero_left ?_
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
      rw [he, hg1, smul_eq_mul]
      have := (h01 (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ht.2.le) (by linarith)
  · obtain ⟨f, hf, hf0, hfd⟩ := γ.arc_transverse' i e he
    apply hfd
    have k2 : mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s => (γ.arc i s).2) e = 0 :=
      mfderiv_Icc_eq_zero_of_deriv_eq_zero harc.snd (g := g) (fun s => (h s).symm) hg h0
    have hb : (fun z : S => f (z, (γ.arc i e).2)) = fun _ => 0 := funext fun z => by
      refine hf0 _ ?_
      rw [ModelWithCorners.boundary_prod]
      refine Or.inl ⟨trivial, (mem_boundary_unitInterval_iff _).2 ?_⟩
      rcases he with he | he
      · obtain rfl : e = 0 := Subtype.ext he
        rw [γ.arc_zero]
        simp
      · obtain rfl : e = 1 := Subtype.ext he
        rw [γ.arc_one]
        simp
    ext w
    have e0 := mfderiv_comp e (hf.mdifferentiableAt (by simp)) harc
    have h3 := mfderiv_prodMk harc.fst harc.snd
    have hw : (mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (γ.arc i) e w).2 = 0 :=
      (congrArg Prod.snd (DFunLike.congr_fun h3 w)).trans (DFunLike.congr_fun k2 w)
    have e1 : mfderiv I 𝓘(ℝ, ℝ) (fun z : S => f (z, (γ.arc i e).2)) (γ.arc i e).1 = 0 := by
      rw [hb]
      exact mfderiv_const
    exact (DFunLike.congr_fun e0 w).trans
      ((mfderiv_prod_eq_add_apply (hf.mdifferentiableAt (by simp))).trans
        ((congrArg₂ (· + ·) (DFunLike.congr_fun e1 _) ((congrArg _ hw).trans (map_zero _))).trans
          (add_zero (0 : ℝ))))

/-- Between its ends an arc of a string link, described by its horizontal part and a smooth function
`g` that extends its height, is immersed. -/
theorem mfderiv_ne_zero_or_deriv_ne_zero (γ : StringLink I x) {i : Fin n} {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hg : DifferentiableAt ℝ g s)
    (h : ∀ t : unitInterval, g t = (γ.arc i t).2) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => (γ.arc i (projIcc 0 1 zero_le_one s)).1) s ≠ 0 ∨
      deriv g s ≠ 0 := by
  by_contra! hz
  have hs' := Ioo_subset_Icc_self hs
  have hP : projIcc 0 1 zero_le_one s = ⟨s, hs'⟩ := projIcc_of_mem _ hs'
  have harc := (γ.arc_contMDiff i).mdifferentiableAt (x := ⟨s, hs'⟩) (by simp)
  refine γ.arc_mfderiv_ne_zero i ⟨s, hs'⟩ ?_
  have h1 : mfderiv (𝓡∂ 1) I (fun s => (γ.arc i s).1) ⟨s, hs'⟩ = 0 := by
    have e : (fun s => (γ.arc i s).1) =
        (fun s => (γ.arc i (projIcc 0 1 zero_le_one s)).1) ∘ Subtype.val :=
      funext fun s => by rw [Function.comp_apply, projIcc_val]
    have hd : ContMDiffAt 𝓘(ℝ, ℝ) I 1 (fun s => (γ.arc i (projIcc 0 1 zero_le_one s)).1) s :=
      contMDiffAt_fst.comp s (((γ.arc_contMDiff i).of_le (by simp)).contMDiffAt.comp s
        ((contMDiffOn_projIcc s hs').contMDiffAt (Icc_mem_nhds hs.1 hs.2)))
    rw [e, mfderiv_comp (⟨s, hs'⟩ : unitInterval) (hd.mdifferentiableAt one_ne_zero)
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero), hz.1]
    exact ContinuousLinearMap.zero_comp _
  have h2 : mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s => (γ.arc i s).2) ⟨s, hs'⟩ = 0 :=
    mfderiv_Icc_eq_zero_of_deriv_eq_zero harc.snd (fun s => (h s).symm) hg hz.2
  have h3 := mfderiv_prodMk harc.fst harc.snd
  rw [h1, h2] at h3
  exact h3

/-- The heights of the arcs of an isotopy of string links extend to a smooth function on the
plane. -/
theorem exists_heights {Φ : ℝ → StringLink I x} (hΦ : Published3.ProperLink.IsIsotopy Φ)
    (i : Fin n) : ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : unitInterval, G (t, s) = ((Φ t).arc i s).2 := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞
      (fun z : ℝ × ℝ => (z.1, projIcc 0 1 zero_le_one ((z.2 + 1) / 2)))
      (Icc 0 1 ×ˢ Icc (-1) 1) := by
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × ℝ => (z.2 + 1) / 2 :=
      ContDiff.contMDiff (by fun_prop)
    exact contDiff_fst.contMDiff.contMDiffOn.prodMk (contMDiffOn_projIcc.comp h2.contMDiffOn
      fun z hz => ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  have h3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × ℝ =>
      (((Φ z.1).arc i (projIcc 0 1 zero_le_one ((z.2 + 1) / 2))).2 : ℝ))
      (Icc 0 1 ×ˢ Icc (-1) 1) :=
    (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (hΦ.contMDiff_arc i))).comp_contMDiffOn h1
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _
    (contMDiffOn_iff_contDiffOn.1 h3)
  refine ⟨fun z => g (z.1, 2 * z.2 - 1), hg.comp (by fun_prop), fun t ht s => ?_⟩
  refine (hgf (t, 2 * (s : ℝ) - 1) ⟨ht, by constructor <;> linarith [s.2.1, s.2.2]⟩).trans ?_
  simp

/-- A change of parameter is a diffeomorphism of the interval. -/
theorem exists_diffeomorph_eq {g : ℝ → ℝ} (hg : Published3.ProperLink.IsParamChange g) :
    ∃ φ : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval, φ 0 = 0 ∧ ∀ t, (φ t : ℝ) = g t := by
  have h1 : ∀ t : unitInterval, mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : unitInterval => s) t ≠ 0 := by
    intro t
    rw [show (fun s : unitInterval => s) = id from rfl, mfderiv_id]
    exact one_ne_zero (α := EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
  have h2 : ∀ c, c ∈ range hg.toIcc := fun c => mem_range_of_exists_le_of_exists_ge
    hg.contMDiff_toIcc.continuous ⟨0, hg.zero.trans_le c.2.1⟩ ⟨1, c.2.2.trans_eq hg.one.symm⟩
  have h3 : hg.toIcc 0 = 0 := Subtype.ext hg.zero
  obtain ⟨φ, hφ, h⟩ := exists_diffeomorph_Icc_of_range_eq (α := fun s : unitInterval => s)
    (β := hg.toIcc) contMDiff_id hg.contMDiff_toIcc (fun _ _ h => h)
    (fun s t h => Subtype.ext (hg.strictMonoOn.injOn s.2 t.2 (congrArg Subtype.val h))) h1
    (fun t => Published3.ProperLink.mfderiv_comp_toIcc_ne_zero hg
      (contMDiff_id.mdifferentiableAt (n := 1) (by simp)) (h1 _))
    ((eq_univ_of_forall h2).trans range_id.symm) h3.symm
  exact ⟨φ, hφ, fun t => (congrArg Subtype.val (h t)).symm⟩

/-- The arcs of a string link have parameters that are the heights near both ends. -/
theorem exists_diffeomorph_height (γ : StringLink I x) :
    ∃ φ : Fin n → unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval, (∀ i, φ i 0 = 0) ∧
      ∀ i e, e = 0 ∨ e = 1 → ∀ᶠ t in 𝓝 e, (γ.arc i (φ i t)).2 = t := by
  choose G hG hGγ using exists_heights (Published3.ProperLink.isIsotopy_const γ)
  have hγ : ∀ i (s : unitInterval), G i (0, s) = (γ.arc i s).2 := fun i =>
    hGγ i 0 (left_mem_Icc.2 zero_le_one)
  have hd : ∀ i, Differentiable ℝ fun s => G i (0, s) := fun i =>
    ((hG i).comp (contDiff_prodMk_right 0)).differentiable (by simp)
  have h01 : ∀ i, ∀ t ∈ ({0} : Set ℝ), G i (t, 0) = 0 ∧ G i (t, 1) = 1 := by
    rintro i _ rfl
    have e0 := hγ i 0
    have e1 := hγ i 1
    rw [γ.arc_zero] at e0
    rw [γ.arc_one] at e1
    exact ⟨by simpa using e0, by simpa using e1⟩
  obtain ⟨r, hW, hr⟩ := ((eventually_exists_weight hG isCompact_singleton h01 (by
    rintro i _ rfl
    exact ⟨deriv_height_pos γ (e := 0) (hd i _) (hγ i) (.inl rfl),
      deriv_height_pos γ (e := 1) (hd i _) (hγ i) (.inr rfl)⟩)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨W, hWc, -, ⟨a, ha, hWa⟩, hW1, hWd⟩ := hW (r / 2) (half_pos hr.1)
  have hk : ∀ i, Published3.ProperLink.IsParamChange fun s => s + (1 - W s) * (G i (0, s) - s) :=
    fun i => by
      refine ⟨contDiff_id.add ((contDiff_const.sub hWc).mul (((hG i).comp
        (contDiff_prodMk_right 0)).sub contDiff_id)), ?_, ?_, fun s hs => ?_⟩
      · simp [(h01 i 0 rfl).1]
      · simp [(h01 i 0 rfl).2, hWa 1 (.inr (by linarith))]
      · by_cases h : s ≤ r ∨ 1 - r ≤ s
        · exact (hWd i 0 rfl s hs h).2
        · rw [not_or, not_le, not_le] at h
          have h1 : (fun s => s + (1 - W s) * (G i (0, s) - s)) =ᶠ[𝓝 s] fun s => s := by
            filter_upwards [Ioo_mem_nhds h.1 h.2] with u hu
            rw [hW1 u ⟨by linarith [hu.1, hr.1], by linarith [hu.2, hr.1]⟩, sub_self, zero_mul,
              add_zero]
          rw [h1.deriv_eq, deriv_id'']
          exact one_pos
  choose φ hφ0 hφ using fun i => exists_diffeomorph_eq (hk i)
  have hs0 : ∀ i, (φ i).symm 0 = 0 := fun i => (φ i).symm_apply_eq.2 (hφ0 i).symm
  refine ⟨fun i => (φ i).symm, hs0, fun i e he => ?_⟩
  have h1 : ∀ᶠ s : unitInterval in 𝓝 e, (s : ℝ) < a ∨ 1 - a < s := by
    rcases he with rfl | rfl
    · exact (continuous_subtype_val.continuousAt.eventually (gt_mem_nhds ha)).mono fun s => Or.inl
    · exact (continuous_subtype_val.continuousAt.eventually
        (lt_mem_nhds (sub_lt_self 1 ha))).mono fun s => Or.inr
  have h2 : Tendsto (φ i).symm (𝓝 e) (𝓝 e) := (φ i).symm.continuous.tendsto' e e (by
    rcases he with rfl | rfl
    · exact hs0 i
    · exact diffeomorph_Icc_apply_one (hs0 i))
  filter_upwards [h2.eventually h1] with t ht
  refine Subtype.ext ?_
  have h3 := hφ i ((φ i).symm t)
  rw [(φ i).apply_symm_apply, hWa _ (ht.imp le_of_lt le_of_lt), sub_zero, one_mul,
    add_sub_cancel, hγ] at h3
  exact h3.symm

end ComparisonTheorems.StringLinkMonoid
