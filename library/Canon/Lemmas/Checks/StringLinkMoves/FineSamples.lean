/-
Strings that are near a string link together with their velocities.
-/
import Canon.Lemmas.Checks.StringLinkMoves.SelfCrossing
import Canon.Lemmas.Checks.StringLinkMoves.Strings

/-!
# Fine polygons near a string link

Curves that are near the strings of a smooth string link, together with their velocities, form an
isotopic string link.  This applies to polygonal strings with many vertices near the string link,
when their corners are rounded.

## Main results

* `Checks.StringLinkMoves.exists_areRelated_of_near`
* `Checks.StringLinkMoves.exists_areRelated_strings`
-/

open Set Filter AffineMap DiscStringLink LinkHomotopy Checks.VerticalPosition
open scoped ContDiff Topology

namespace Checks.StringLinkMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous positive function on a compact set is bounded below by small constants. -/
theorem eventually_forall_lt {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {g : X → ℝ} (hg : Continuous g) (h : ∀ x ∈ K, 0 < g x) :
    ∀ᶠ m in 𝓝 (0 : ℝ), ∀ x ∈ K, m < g x :=
  hK.eventually_forall_of_forall_eventually fun x hx =>
    (continuous_fst.continuousAt (x := ((0 : ℝ), x))).eventually_lt
      (hg.comp continuous_snd).continuousAt (h x hx)

/-- Different points of an immersed curve without double points keep a distance. -/
theorem eventually_mul_le_norm_sub {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hinj : InjOn f (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, deriv f s ≠ 0) : ∀ᶠ m in 𝓝 (0 : ℝ),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m * |z.1 - z.2| ≤ ‖f z.1 - f z.2‖ := by
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z hz => ?_
  obtain ⟨s, s'⟩ := z
  by_cases h : s = s'
  · subst h
    have h1 := half_pos (norm_pos_iff.2 (hd s hz.1))
    have h2 := (hf.contDiffAt.hasStrictDerivAt (x := s) one_ne_zero).isLittleO.def h1
    rw [nhds_prod_eq]
    filter_upwards [(gt_mem_nhds h1).prod_mk h2] with x hx
    obtain ⟨h3, h4⟩ := hx
    have h5 : ‖(x.2.1 - x.2.2) • deriv f s‖ ≤ ‖f x.2.1 - f x.2.2‖ +
        ‖f x.2.1 - f x.2.2 - (x.2.1 - x.2.2) • deriv f s‖ := by
      rw [norm_sub_rev (f x.2.1 - f x.2.2)]
      exact norm_le_insert' _ _
    rw [norm_smul, Real.norm_eq_abs] at h5
    rw [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply] at h4
    nlinarith [abs_nonneg (x.2.1 - x.2.2)]
  · have hc : Continuous fun x : ℝ × ℝ × ℝ => x.1 * |x.2.1 - x.2.2| := by fun_prop
    have hc' : Continuous fun x : ℝ × ℝ × ℝ => ‖f x.2.1 - f x.2.2‖ := by
      have := hf.continuous
      fun_prop
    refine (hc.continuousAt.eventually_lt hc'.continuousAt ?_).mono fun x hx => hx.le
    dsimp only
    rw [zero_mul, norm_pos_iff]
    exact sub_ne_zero.2 fun e => h (hinj hz.1 hz.2 e)

variable {n : ℕ} {q : Fin n → ℂ} {γ : Fin n → ℝ → ℂ × ℝ}

/-- **Near string links are isotopic.**  Strings that are near those of a smooth string link,
together with their velocities, form an isotopic string link. -/
theorem exists_areRelated_of_near (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (h : IsSmoothStringLink q γ) :
    ∃ κ > 0, (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, κ < ‖deriv (γ i) s‖) ∧ ∀ β : Fin n → ℝ → ℂ × ℝ,
      (∀ i, ContDiff ℝ ∞ (β i)) → (∀ i, β i 0 = (q i, 0) ∧ β i 1 = (q i, 1)) →
      (∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, β i s ∈ innerCylinder) →
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv (β i) s - deriv (γ i) s‖ ≤ κ) → AreRelated q γ β := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hd : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, deriv (γ i) s ≠ 0 := fun i s hs => by
    rw [← derivWithin_eq (hγ i) hs]
    exact h2 i s hs
  have e1 : ∀ᶠ m in 𝓝 (0 : ℝ), ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, m < ‖deriv (γ i) s‖ :=
    eventually_all.2 fun i => eventually_forall_lt isCompact_Icc
      ((hγ i).continuous_deriv (by simp)).norm fun s hs => norm_pos_iff.2 (hd i s hs)
  have e2 : ∀ᶠ m in 𝓝 (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      m * |z.1 - z.2| ≤ ‖γ i z.1 - γ i z.2‖ := eventually_all.2 fun i =>
    eventually_mul_le_norm_sub ((hγ i).of_le (by simp)) (fun s hs s' hs' e =>
      (h5 i i s hs s' hs' e).2) (hd i)
  have e3 : ∀ᶠ m in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      m < ‖γ i z.1 - γ j z.2‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun m h => absurd hij h
    · have hc : Continuous fun z : ℝ × ℝ => ‖γ i z.1 - γ j z.2‖ :=
        (((hγ i).continuous.comp continuous_fst).sub ((hγ j).continuous.comp continuous_snd)).norm
      exact (eventually_forall_lt (isCompact_Icc.prod isCompact_Icc) hc fun z hz =>
        norm_pos_iff.2 (sub_ne_zero.2 fun e => hij (h5 i j _ hz.1 _ hz.2 e).1)).mono fun m h _ => h
  obtain ⟨m, hm, hm1, hm2, hm3⟩ := (e1.and (e2.and e3)).exists_gt
  refine ⟨m / 3, by positivity, fun i s hs => by linarith [hm1 i s hs], fun β b1 b2 b3 b4 => ?_⟩
  -- the displacement is small and varies slowly
  have hD : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      ‖β i s - γ i s - (β i s' - γ i s')‖ ≤ m / 3 * |s - s'| := fun i s hs s' hs' => by
    have hb : ∀ s, HasDerivAt (fun s => β i s - γ i s) (deriv (β i) s - deriv (γ i) s) s :=
      fun s => ((b1 i).differentiable (by simp) s).hasDerivAt.sub
        ((hγ i).differentiable (by simp) s).hasDerivAt
    exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hb s).hasDerivWithinAt) (b4 i) hs' hs
  have hD0 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖β i s - γ i s‖ ≤ m / 3 := fun i s hs => by
    have := hD i s hs 0 (by simp)
    rw [(b2 i).1, (h3 i).1, sub_self, sub_zero, sub_zero, abs_of_nonneg hs.1] at this
    nlinarith [hs.2]
  have hlink : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsSmoothStringLink q fun i s => γ i s + τ • (β i s - γ i s) := fun τ hτ => by
    have hc : ∀ i, ContDiff ℝ ∞ fun s => γ i s + τ • (β i s - γ i s) := fun i =>
      (hγ i).add (((b1 i).sub (hγ i)).const_smul τ)
    have hτD : ∀ x : ℂ × ℝ, ‖τ • x‖ ≤ ‖x‖ := fun x => by
      rw [norm_smul, Real.norm_of_nonneg hτ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
    refine ⟨fun i => (hc i).contDiffOn, fun i s hs => ?_, fun i => ?_, fun i s hs => ?_,
      fun i j s hs s' hs' e => ?_⟩
    · have hder : HasDerivAt (fun s => γ i s + τ • (β i s - γ i s))
          (deriv (γ i) s + τ • (deriv (β i) s - deriv (γ i) s)) s :=
        ((hγ i).differentiable (by simp) s).hasDerivAt.add
          ((((b1 i).differentiable (by simp) s).hasDerivAt.sub
            ((hγ i).differentiable (by simp) s).hasDerivAt).const_smul τ)
      rw [derivWithin_eq (hc i) hs, hder.deriv]
      intro e
      have g1 := hτD (deriv (β i) s - deriv (γ i) s)
      have g2 := b4 i s hs
      rw [add_eq_zero_iff_neg_eq] at e
      rw [← e, norm_neg] at g1
      linarith [hm1 i s hs]
    · simp only [(b2 i).1, (b2 i).2, (h3 i).1, (h3 i).2, sub_self, smul_zero, add_zero, and_self]
    · exact convex_innerCylinder.add_smul_sub_mem (h4 i s hs) (b3 i s hs) hτ
    · by_cases hij : i = j
      · subst hij
        refine ⟨rfl, ?_⟩
        have g1 := hm2 i (s, s') ⟨hs, hs'⟩
        have g2 := (hτD _).trans (hD i s hs s' hs')
        have g3 : γ i s - γ i s' = -(τ • (β i s - γ i s - (β i s' - γ i s'))) := by
          rw [← sub_eq_zero] at e ⊢
          rw [← e]
          module
        dsimp only at g1
        rw [g3, norm_neg] at g1
        by_contra hne
        nlinarith [abs_pos.2 (sub_ne_zero.2 hne)]
      · have g1 := hm3 i j hij (s, s') ⟨hs, hs'⟩
        have g2 := (hτD _).trans (hD0 i s hs)
        have g3 := (hτD _).trans (hD0 j s' hs')
        have g4 : γ i s - γ j s' = τ • (β j s' - γ j s') - τ • (β i s - γ i s) := by
          rw [← sub_eq_zero] at e ⊢
          rw [← e]
          module
        dsimp only at g1
        rw [g4] at g1
        linarith [norm_sub_le (τ • (β j s' - γ j s')) (τ • (β i s - γ i s))]
  have h0 := hlink 0 (by simp)
  have h1' := hlink 1 (by simp)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h0 h1'
  refine .of_smoothlyIsotopic ⟨fun i z => γ i z.2 + z.1 • (β i z.2 - γ i z.2), fun i => ?_, hlink,
    fun i s _ => by simp⟩ h0 h1'
  exact (((hγ i).comp contDiff_snd).add (contDiff_fst.smul (((b1 i).comp contDiff_snd).sub
    ((hγ i).comp contDiff_snd)))).contDiffOn

/-- **Fine polygons.**  Polygonal strings with many vertices near the points of a smooth string link
form an isotopic string link when their corners are rounded. -/
theorem exists_areRelated_strings (hq : ∀ i, q i ∈ openDisc) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (h : IsSmoothStringLink q γ) : ∀ᶠ M : ℕ in atTop, ∃ η > 0, ∀ w : Fin n → ℕ → ℂ × ℝ,
      (∀ i, w i 0 = (q i, 0) ∧ w i M = (q i, 1)) →
      (∀ i k, 0 < k → k < M → w i k ∈ innerCylinder ∧ dist (w i k) (γ i (k / M)) < η) →
      ∀ ε ∈ Ioo (0 : ℝ) (1 / 4), AreRelated q γ (strings ε M w) := by
  obtain ⟨κ, hκ, hκd, hnear⟩ := exists_areRelated_of_near hγ h
  have hg : Continuous fun s i => deriv (γ i) s :=
    continuous_pi fun i => (hγ i).continuous_deriv (by simp)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hg.continuousOn) (κ / 2)
    (half_pos hκ)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / δ)]
    with M hM2 hMδ
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [div_lt_iff₀ hδ] at hMδ
  refine ⟨κ / (4 * M), by positivity, fun w hw hwγ ε hε => ?_⟩
  have hdist : ∀ i k, k ≤ M → ‖w i k - γ i (k / M)‖ ≤ κ / (4 * M) := fun i k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [(hw i).1, Nat.cast_zero, zero_div, (h.2.2.1 i).1, sub_self, norm_zero]
      positivity
    rcases hk.eq_or_lt with rfl | h1
    · rw [(hw i).2, div_self hM0.ne', (h.2.2.1 i).2, sub_self, norm_zero]
      positivity
    · rw [← dist_eq_norm]
      exact (hwγ i k h0 h1).2.le
  -- the edges have nearly the velocity of the string link
  have hedge : ∀ i k, k < M → ∀ s ∈ Icc (0 : ℝ) 1, k - 1 ≤ M * s → M * s ≤ k + 2 →
      w i (k + 1) - w i k ∈ Metric.closedBall ((1 / M : ℝ) • deriv (γ i) s) (κ / M) := by
    intro i k hk s hs h0 h1
    have hk1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
    have h2 : ∀ x, HasDerivAt (fun x => γ i x - x • deriv (γ i) s)
        (deriv (γ i) x - (1 : ℝ) • deriv (γ i) s) x := fun x =>
      ((hγ i).differentiable (by simp) x).hasDerivAt.sub ((hasDerivAt_id x).smul_const _)
    have h3 := (convex_Icc ((k : ℝ) / M) ((k + 1) / M)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := κ / 2) (fun x _ => (h2 x).hasDerivWithinAt) (fun x hx => by
        rw [mem_Icc, div_le_iff₀ hM0, le_div_iff₀ hM0] at hx
        have hx0 : x ∈ Icc (0 : ℝ) 1 := by
          have := Nat.cast_nonneg (α := ℝ) k
          constructor <;> nlinarith
        have := hu x hx0 s hs (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> nlinarith)
        rw [one_smul, ← dist_eq_norm]
        exact (dist_le_pi_dist _ _ i).trans this.le)
      (left_mem_Icc.2 (by gcongr; linarith)) (right_mem_Icc.2 (by gcongr; linarith))
    have h4 := hdist i k hk.le
    have h5 := hdist i (k + 1) hk
    rw [Nat.cast_succ] at h5
    rw [← sub_div, add_sub_cancel_left, Real.norm_of_nonneg (by positivity)] at h3
    rw [mem_closedBall_iff_norm]
    have e : w i (k + 1) - w i k - (1 / M : ℝ) • deriv (γ i) s =
        (γ i ((k + 1) / M) - ((k + 1) / M : ℝ) • deriv (γ i) s -
          (γ i (k / M) - (k / M : ℝ) • deriv (γ i) s)) + (w i (k + 1) - γ i ((k + 1) / M)) -
          (w i k - γ i (k / M)) := by
      rw [add_div, add_smul]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have e' : κ / M = κ / 2 * (1 / M) + κ / (4 * M) + κ / (4 * M) := by
      field_simp
      norm_num
    linarith
  have hline : ∀ i k, k + 2 ≤ M → ∀ s ∈ Icc (0 : ℝ) 1, k ≤ M * s → M * s ≤ k + 2 →
      ∀ r ∈ Icc (0 : ℝ) 1, lineMap (w i (k + 1) - w i k) (w i (k + 2) - w i (k + 1)) r ∈
        Metric.closedBall ((1 / M : ℝ) • deriv (γ i) s) (κ / M) := by
    intro i k hk s hs h0 h1 r hr
    exact (convex_closedBall _ _).lineMap_mem (hedge i k (by omega) s hs (by linarith) h1)
      (hedge i (k + 1) (by omega) s hs (by push_cast; linarith) (by push_cast; linarith)) hr
  have hstr : ArePolygonalStrings q M w := by
    refine ⟨fun i => (hw i).1, fun i => (hw i).2, fun i k h0 h1 => (hwγ i k h0 h1).1,
      fun i k hk r hr e => ?_⟩
    have hk2 : (k : ℝ) + 2 ≤ M := by exact_mod_cast hk
    have hs : ((k + 1) / M : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM0).2 (by linarith)⟩
    have h1 := hline i k hk _ hs (by rw [mul_div_cancel₀ _ hM0.ne']; linarith)
      (by rw [mul_div_cancel₀ _ hM0.ne']; linarith) r hr
    rw [e, mem_closedBall_iff_norm, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, div_le_div_iff_of_pos_right hM0]
      at h1
    exact absurd h1 (not_le.2 (hκd i _ hs))
  refine hnear _ (fun i => (hstr.smooth hε.1 (by linarith [hε.2]) hM2 i).1)
    (hstr.ends hε.1.le (by linarith [hε.2]) hM2)
    (fun i s hs => hstr.mem_innerCylinder hq hε.1.le hε.2.le hM2 i hs) fun i s hs => ?_
  obtain ⟨k, hk, h0, h1, r, hr, hd⟩ := exists_deriv_bend (w := w i) hε.1 (by linarith [hε.2]) hM2
    (M * s)
  have h2 := hline i k hk s hs (by
    rcases h0 with rfl | h0
    · rw [Nat.cast_zero]
      exact mul_nonneg hM0.le hs.1
    · linarith) (by
    rcases h1 with h1 | h1
    · have : (k : ℝ) + 2 = M := by exact_mod_cast h1
      rw [this]
      exact mul_le_of_le_one_right hM0.le hs.2
    · linarith) r hr
  have h3 := deriv_comp_mul_left (M : ℝ) (bend ε M (w i)) s
  change ‖deriv (fun x => bend ε M (w i) (M * x)) s - _‖ ≤ κ
  rw [mem_closedBall_iff_norm, le_div_iff₀' hM0] at h2
  rw [h3, hd]
  refine Eq.trans_le ?_ h2
  nth_rw 2 [← Real.norm_of_nonneg hM0.le]
  rw [← norm_smul, smul_sub, smul_smul, mul_one_div_cancel hM0.ne', one_smul]

end Checks.StringLinkMoves
