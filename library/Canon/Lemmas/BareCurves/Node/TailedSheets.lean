/-
Lemmas only: the sheets of a surface with tails.
-/
import Canon.Lemmas.BareCurves.Node.NeckChart
import Canon.Lemmas.BareCurves.Node.SheetCharts

/-!
# The sheets of a surface with its tails

The sheet `k` of a surface with tails is holomorphic when its tail is added.  If the square of the
difference of the sheets is the product of a square and of a quadratic polynomial, then these sheets
are the two branches of a neck.

## Main results

* `BareCurves.HasSheets.contDiffOn_add_cutTail`: the sheets are smooth.
* `BareCurves.neckChart_eq_of_sq_eq`: the sheets are the branches of a neck.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

theorem cutTail_apply_zero (ε : ℂ) (T : Series × Series) (a : ℂ) : cutTail ε T a 0 = 0 := by
  simp [cutTail]

theorem cutTail_zero (ε a : ℂ) : cutTail ε 0 a = 0 := by
  ext j
  fin_cases j <;> simp [cutTail, outer]

theorem cutTail_eq_zero (ε : ℂ) (T : Series × Series) {a : ℂ} (ha : 3 ≤ ‖a‖ ^ 2) :
    cutTail ε T a = 0 := by
  rw [cutTail, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

/-- On the real line a real tail is real. -/
theorem im_cutTail {ε : ℂ} (hε : ε.im = 0) (T : Series × Series) {a : ℂ} (ha : a.im = 0)
    (j : Fin 3) : (cutTail ε T a j).im = 0 := by
  have h1 (b : Series) : (b.outer a).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← outer_conj, Complex.conj_eq_iff_im.2 ha]
  fin_cases j <;> simp [cutTail, hε, h1]

/-- Tails are smooth functions of the series and the point. -/
theorem contDiffOn_cutTail (ε : ℂ) :
    ContDiffOn ℝ ∞ (fun q : (Series × Series) × ℂ => cutTail ε q.1 q.2)
      (univ ×ˢ (closedBall 0 (1 / 2))ᶜ) := by
  have h1 : ContDiff ℝ ∞ fun q : (Series × Series) × ℂ => Real.smoothTransition (3 - ‖q.2‖ ^ 2) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd))
  have h2 : ContDiffOn ℝ ∞ (fun q : (Series × Series) × ℂ => q.1.1.outer q.2)
      (univ ×ˢ (closedBall 0 (1 / 2))ᶜ) :=
    contDiffOn_inner_outer.2.1.comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩
  have h3 : ContDiffOn ℝ ∞ (fun q : (Series × Series) × ℂ => q.1.2.outer q.2)
      (univ ×ˢ (closedBall 0 (1 / 2))ᶜ) :=
    contDiffOn_inner_outer.2.1.comp (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩
  refine h1.contDiffOn.smul (contDiffOn_pi.2 fun j => ?_)
  fin_cases j
  · exact contDiffOn_const
  · exact contDiffOn_const.mul h2
  · exact contDiffOn_const.mul h3

/-- Over the unit disc the sheets with their tails are given by the series. -/
theorem HasSheetSeries.add_cutTail {X S : Type} {φ : ℝ → X → Fin 3 → ℂ} {n : ℕ} {Ω : Set ℂ}
    {κ : Fin n → ℂ → S} {ε : Fin n → ℂ} {t : ℝ} {w : S → X} {x y : Series × Series}
    (h : HasSheetSeries φ Ω κ ε t w x y) (k : Fin n) {s : ℂ} (hs : s ∈ Ω) (hs1 : ‖s‖ ≤ 1)
    (T : Series × Series) : φ t (w (κ k s)) + cutTail (ε k) T s =
      ![s, x.1.inner s + ε k * (y.1.inner s + T.1.outer s),
        x.2.inner s + ε k * (y.2.inner s + T.2.outer s)] := by
  rw [h k s hs hs1, cutTail, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg s]),
    one_smul]
  ext j
  fin_cases j <;> simp [mul_add, add_assoc]

theorem Series.norm_outer_le {s : ℂ} (hs : 1 / 2 ≤ ‖s‖) (a : Series) : ‖a.outer s‖ ≤ ‖a‖ := by
  rw [outer_eq_sum hs]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le zero_le_one _) a).trans_eq (one_mul _)

/-- **The sheets with their tails are the branches of a neck**, with the parameter `a`. -/
theorem neckChart_eq_of_sq_eq {m r : ℝ} {A C V B : Series} {y T : Series × Series} {ε a s : ℂ}
    (ha : a ≠ 0) (hs : s = a - r / a + m) (hs0 : 1 / 2 ≤ ‖s‖) (hs1 : ‖s‖ ≤ 1) (hm : |m| ≤ 1 / 40)
    (hr : ‖(r : ℂ) / a‖ ≤ 1 / 40) (hV : ‖V - monomial 0‖ ≤ 1 / 7) (hy : ‖y.1 - monomial 1‖ ≤ 1 / 7)
    (hT : ‖T.1‖ ≤ 1 / 40)
    (h1 : (y.1.inner s + T.1.outer s) ^ 2 = V.inner s ^ 2 * ((s - m) ^ 2 + 4 * r))
    (h2 : y.2.inner s + T.2.outer s = B.inner s * (y.1.inner s + T.1.outer s)) :
    neckChart m A C V B ![s, A.inner s + ε * (y.1.inner s + T.1.outer s),
      C.inner s + ε * (y.2.inner s + T.2.outer s)] = ![a - r / a, ε * (a + r / a), 0] := by
  have hv0 : V.inner s ≠ 0 := inner_ne_zero (hV.trans (by norm_num)) hs1
  have hv : ‖V.inner s - 1‖ ≤ 1 / 7 := by
    have h := (norm_inner_le hs1 (V - monomial 0)).trans hV
    rwa [inner_eq_sum hs1, map_sub, ← inner_eq_sum hs1, sum_monomial, pow_zero] at h
  have hy' : ‖y.1.inner s - s‖ ≤ 1 / 7 := by
    have h := (norm_inner_le hs1 (y.1 - monomial 1)).trans hy
    rwa [inner_eq_sum hs1, map_sub, ← inner_eq_sum hs1, sum_monomial, pow_one] at h
  have hT' := (norm_outer_le hs0 T.1).trans hT
  set D := y.1.inner s + T.1.outer s with hD
  have h3 : D = V.inner s * (a + r / a) := by
    have h4 : (D - V.inner s * (a + r / a)) * (D + V.inner s * (a + r / a)) = 0 := by
      have h5 : (s - m) ^ 2 + 4 * r = (a + r / a) ^ 2 := by
        rw [hs]
        field_simp
        ring
      rw [h5] at h1
      linear_combination h1
    refine sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right fun h5 => ?_)
    set q := (r : ℂ) / a
    have h6 : ‖a + q - s‖ ≤ 3 / 40 := by
      have h7 : a + q - s = q + q - m := by
        rw [hs]
        ring
      rw [h7]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hr hr))
        ?_).trans (by norm_num : (1 / 40 + 1 / 40 + 1 / 40 : ℝ) ≤ 3 / 40))
      rwa [Complex.norm_real, Real.norm_eq_abs]
    have h7 : ‖a + q‖ ≤ 43 / 40 := by
      linarith [norm_le_norm_add_norm_sub s (a + q), norm_sub_rev s (a + q)]
    have h8 : 2 * s = -(y.1.inner s - s) - T.1.outer s - (V.inner s - 1) * (a + q) -
        (a + q - s) := by
      linear_combination h5
    have h9 : ‖(V.inner s - 1) * (a + q)‖ ≤ 1 / 7 * (43 / 40) := by
      rw [norm_mul]
      gcongr
    have h10 : ‖2 * s‖ = 2 * ‖s‖ := by rw [norm_mul, Complex.norm_two]
    have h11 := congrArg norm h8
    have h12 := norm_sub_le (-(y.1.inner s - s) - T.1.outer s - (V.inner s - 1) * (a + q))
      (a + q - s)
    have h13 := norm_sub_le (-(y.1.inner s - s) - T.1.outer s) ((V.inner s - 1) * (a + q))
    have h14 := norm_sub_le (-(y.1.inner s - s)) (T.1.outer s)
    rw [norm_neg] at h14
    linarith
  rw [h2, h3]
  ext j
  fin_cases j
  · simp [neckChart, hs]
  · simp [neckChart, mul_left_comm ε, mul_div_cancel_left₀ _ hv0]
  · simp [neckChart]
    ring

/-- The derivative of a holomorphic function is complex at the boundary, too. -/
theorem exists_hasFDerivWithinAt_toSpanSingleton {D : Set ℂ} (hD : UniqueDiffOn ℝ D)
    (hD' : D ⊆ closure (interior D)) {F : ℂ → Fin 3 → ℂ} (hF : ContDiffOn ℝ ∞ F D)
    (hF' : DifferentiableOn ℂ F (interior D)) {s : ℂ} (hs : s ∈ D) : ∃ c : Fin 3 → ℂ,
      HasFDerivWithinAt F ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) D s := by
  have h1 (v : ℂ) : ContinuousOn (fun s => fderivWithin ℝ F D s v) D :=
    (hF.continuousOn_fderivWithin hD (by simp)).clm_apply continuousOn_const
  have h2 : EqOn (fun s => fderivWithin ℝ F D s Complex.I)
      (fun s => Complex.I • fderivWithin ℝ F D s 1) D := by
    refine EqOn.of_subset_closure (s := interior D) (fun z hz => ?_) (h1 _)
      ((h1 1).const_smul Complex.I) interior_subset hD'
    have h3 := ((hF'.differentiableAt (isOpen_interior.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ)
    simp only [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz), h3.fderiv]
    simp
  refine ⟨fderivWithin ℝ F D s 1, ((hF s hs).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)⟩
  have h3 : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [h3, map_add, map_smul, map_smul]
  refine (congrArg (fun w => v.re • fderivWithin ℝ F D s 1 + v.im • w) (h2 hs)).trans ?_
  ext j
  simp
  linear_combination fderivWithin ℝ F D s 1 j * Complex.re_add_im v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {ε : Fin n → ℂ}

/-- The sheets with their tails are smooth functions of the time, the tails and the point. -/
theorem HasSheets.contDiffOn_add_cutTail {u : S → X} (h : HasSheets J' i t₀ u φ U Ω κ)
    {O : Set (ℝ × Series × Series)} {w : ℝ × Series × Series → S → X}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × S => w q.1 q.2) (O ×ˢ univ))
    (hT : ∀ e ∈ O, IsTailed J' i φ U Ω κ ε e (w e)) (k : Fin n) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × Series × Series) × ℂ =>
      φ q.1.1 (w q.1 (κ k q.2)) + cutTail (ε k) q.1.2 q.2)
      (O ×ˢ (Ω ∩ {s | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8})) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × Series × Series) × ℂ => cutTail (ε k) q.1.2 q.2)
      (O ×ˢ (Ω ∩ {s | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8})) :=
    (contDiffOn_cutTail (ε k)).comp (f := fun q : (ℝ × Series × Series) × ℂ => (q.1.2, q.2))
      (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn fun q hq => ⟨mem_univ _, by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        exact hq.2.2.1⟩
  exact ((h.contDiffOn_sheet hw hT k).mono fun q hq =>
    ⟨hq.1, hq.2.1, mem_ball_zero_iff.2 hq.2.2.2⟩).add h1

/-- The disc, or half disc, is the closure of its interior. -/
theorem HasSheets.subset_closure_interior {u : S → X} (h : HasSheets J' i t₀ u φ U Ω κ) :
    Ω ⊆ closure (interior Ω) := by
  rcases h.domain with rfl | rfl
  · rw [interior_halfDisc, inter_comm]
    refine fun z hz => isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 hz.2, ?_⟩
    rw [Complex.closure_setOfPred_lt_im]
    exact hz.1
  · rw [isOpen_ball.interior_eq]
    exact subset_closure

/-- **The sheets with their tails are holomorphic**, also at the boundary. -/
theorem HasSheets.exists_hasFDerivWithinAt {u : S → X} (h : HasSheets J' i t₀ u φ U Ω κ)
    {e : ℝ × Series × Series} {w : S → X} (hT : IsTailed J' i φ U Ω κ ε e w) (k : Fin n) {s : ℂ}
    (hs : s ∈ Ω ∩ {s | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8}) : ∃ c : Fin 3 → ℂ, c ≠ 0 ∧
      HasFDerivWithinAt (fun s => φ e.1 (w (κ k s)) + cutTail (ε k) e.2 s)
        ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)
        (Ω ∩ {s | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8}) s := by
  have hR : IsOpen {s : ℂ | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hD := h.uniqueDiffOn.inter hR
  have h1 := (h.contDiffOn_add_cutTail (O := {e}) (w := fun _ => w)
    (hT.contMDiff.comp contMDiff_snd).contMDiffOn (fun e' he' => he' ▸ hT) k).comp
      (f := fun s => (e, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨rfl, hs⟩
  have hi : interior (Ω ∩ {s | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8}) =
      interior Ω ∩ {s | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8} := by
    rw [interior_inter, hR.interior_eq]
  obtain ⟨c, hc⟩ := exists_hasFDerivWithinAt_toSpanSingleton hD (by
    rw [hi, inter_comm, inter_comm (interior Ω)]
    exact fun s hs => hR.inter_closure ⟨hs.1, h.subset_closure_interior hs.2⟩) h1
      (hi ▸ hT.differentiableOn_outer k) hs
  have h2 (s : ℂ) (hs : s ∈ Ω ∩ {s | 1 / 2 < ‖s‖ ∧ ‖s‖ < 15 / 8}) :
      s = (φ e.1 (w (κ k s)) + cutTail (ε k) e.2 s) 0 := by
    rw [Pi.add_apply, cutTail_apply_zero, add_zero, hT.apply_zero k s hs.1 hs.2.2]
  refine ⟨c, fun h0 => ?_, hc⟩
  have h3 := DFunLike.congr_fun ((hD s hs).eq ((hasFDerivWithinAt_pi'.1 hc 0).congr h2 (h2 s hs))
    (hasFDerivWithinAt_id s _)) 1
  rw [h0] at h3
  simp at h3

end BareCurves
