/-
Self-linking numbers of framed links from families of parallels.
-/
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Self-linking numbers from families of parallels

A family of closed curves that leaves a component of a framed link with the velocity of the
framing, and does not return to it, ends at a curve whose linking integral with the component is
the one of the small push-offs.  So framings given as differentials of a map are compared by the
linking numbers of the images of parallels, and framed links are isotopic once the links are and
these numbers agree.

## Main results

* `FarFloer.HaydenSundberg.exists_pos_forall_segment_ne`.
* `FarFloer.HaydenSundberg.exists_pos_forall_linkingIntegral_pushoff_eq`.
* `FarFloer.HaydenSundberg.isotopicB_of_linkingIntegral_parallels`.
-/

open Set Filter Asymptotics
open scoped ContDiff Topology Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- Near a curve the segments from its push-offs to a family leaving it in the same direction
miss the curve. -/
theorem exists_pos_forall_segment_ne (L : Knot.FramedLink E3 n) (i : Fin n) {J : Set ℝ}
    (hJ : IsOpen J) (h0J : (0 : ℝ) ∈ J) {c : ℝ → ℝ → E3}
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => c p.1 p.2) (J ×ˢ univ))
    (hper : ∀ a ∈ J, Function.Periodic (c a) (2 * Real.pi))
    (h0 : ∀ t, c 0 t = L.toFun i t)
    (hvel : ∀ t, HasDerivAt (fun a => c a t) (L.framing i t) 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      L.toFun i s ≠
        L.toFun i t + ((1 - u) * ε) • L.framing i t + u • (c ε t - L.toFun i t) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hJ 0 h0J
  by_contra hcon
  push Not at hcon
  have hk : ∀ k : ℕ, ∃ ε u s t, ε ∈ Ioc (0 : ℝ) (min (r / 2) (1 / (k + 1))) ∧
      u ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) (2 * Real.pi) ∧
      s ∈ Icc (-Real.pi) Real.pi ∧
      L.toFun i (t + s) =
        L.toFun i t + ((1 - u) * ε) • L.framing i t + u • (c ε t - L.toFun i t) := by
    intro k
    obtain ⟨ε, hε, u, hu, s, t, he⟩ := hcon (min (r / 2) (1 / (k + 1))) (by positivity)
    have hεJ : ε ∈ J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
      linarith [hε.2.trans (min_le_left _ _)])
    set t' := toIcoMod Real.two_pi_pos 0 t with ht'
    set h := toIcoMod Real.two_pi_pos (-Real.pi) (s - t) with hh
    have ht := toIcoMod_mem_Ico' Real.two_pi_pos t
    have hs := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (s - t)
    refine ⟨ε, u, h, t', hε, hu, ⟨ht.1, ht.2.le⟩, ⟨hs.1, by linarith [hs.2]⟩, ?_⟩
    have e1 : L.toFun i (t' + h) = L.toFun i s := by
      rw [ht', hh, toIcoMod, toIcoMod, show t - toIcoDiv Real.two_pi_pos 0 t • (2 * Real.pi) +
          (s - t - toIcoDiv Real.two_pi_pos (-Real.pi) (s - t) • (2 * Real.pi)) =
          s - (toIcoDiv Real.two_pi_pos 0 t + toIcoDiv Real.two_pi_pos (-Real.pi) (s - t)) •
            (2 * Real.pi) by rw [add_smul]; ring]
      exact (L.toLink.periodic i).sub_zsmul_eq _
    have e2 : L.toFun i t' = L.toFun i t ∧ L.framing i t' = L.framing i t ∧ c ε t' = c ε t := by
      rw [ht', toIcoMod]
      exact ⟨(L.toLink.periodic i).sub_zsmul_eq _, (L.periodic_framing i).sub_zsmul_eq _,
        (hper ε hεJ).sub_zsmul_eq _⟩
    rw [e1, e2.1, e2.2.1, e2.2.2]
    exact he
  choose ε u s t hε hu ht hs he using hk
  obtain ⟨⟨t₀, s₀⟩, ⟨-, hs₀⟩, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq fun k => (⟨ht k, hs k⟩ :
      (t k, s k) ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-Real.pi) Real.pi)
  have htlim : Tendsto (fun k => t (φ k)) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hlim
  have hslim : Tendsto (fun k => s (φ k)) atTop (𝓝 s₀) := (continuous_snd.tendsto _).comp hlim
  have hεlim : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => (hε _).1.le) (fun k => (hε _).2.trans (min_le_right _ _)) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hεJ : ∀ k, ε k ∈ J := fun k => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hε k).1]
    linarith [(hε k).2.trans (min_le_left _ _)])
  have hL : ContDiff ℝ ∞ (L.toFun i) := L.toLink.contDiff i
  have hf : ContDiff ℝ ∞ (L.framing i) := L.contDiff_framing i
  -- the family to first order
  have hcs : HasStrictFDerivAt (fun p : ℝ × ℝ => c p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) (0, t₀)) (0, t₀) :=
    (hc.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨h0J, mem_univ _⟩)).hasStrictFDerivAt
      (by norm_num)
  have hdir : fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) (0, t₀) (1, 0) = L.framing i t₀ := by
    have h := hcs.hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, t₀)) 0
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact h.unique (hvel t₀)
  have hq : Tendsto (fun k => (ε (φ k))⁻¹ • (c (ε (φ k)) (t (φ k)) - L.toFun i (t (φ k))))
      atTop (𝓝 (L.framing i t₀)) := by
    have hpair : Tendsto (fun k => ((ε (φ k), t (φ k)), ((0 : ℝ), t (φ k)))) atTop
        (𝓝 ((0, t₀), (0, t₀))) :=
      (hεlim.prodMk_nhds htlim).prodMk_nhds (tendsto_const_nhds.prodMk_nhds htlim)
    have h := hcs.isLittleO.comp_tendsto hpair
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h' : (fun k => c (ε (φ k)) (t (φ k)) - L.toFun i (t (φ k)) -
        ε (φ k) • L.framing i t₀) =o[atTop] fun k => ε (φ k) := by
      refine (h.congr' (Eventually.of_forall fun k => ?_)
        (Eventually.of_forall fun k => rfl)).trans_isBigO ?_
      · simp only [Function.comp_apply, Prod.mk_sub_mk, sub_zero, sub_self, ← h0, ← hdir,
          ← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
      · refine IsBigO.of_bound 1 (Eventually.of_forall fun k => ?_)
        simp [Prod.norm_def]
    refine (h'.tendsto_inv_smul_nhds_zero.norm.congr' (Eventually.of_forall fun k => ?_)).trans
      (by rw [norm_zero])
    rw [smul_sub, inv_smul_smul₀ (hε _).1.ne']
  -- the step to the family, in units of its size
  set V : ℕ → E3 := fun k => (1 - u (φ k)) • L.framing i (t (φ k)) +
    u (φ k) • (ε (φ k))⁻¹ • (c (ε (φ k)) (t (φ k)) - L.toFun i (t (φ k))) with hVdef
  have hV : Tendsto V atTop (𝓝 (L.framing i t₀)) := by
    have hft : Tendsto (fun k => L.framing i (t (φ k))) atTop (𝓝 (L.framing i t₀)) :=
      (hf.continuous.tendsto _).comp htlim
    rw [tendsto_iff_norm_sub_tendsto_zero] at hft hq ⊢
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (by simpa using hft.add hq)
    have h1 := hu (φ k)
    calc ‖V k - L.framing i t₀‖
        = ‖(1 - u (φ k)) • (L.framing i (t (φ k)) - L.framing i t₀) + u (φ k) •
            ((ε (φ k))⁻¹ • (c (ε (φ k)) (t (φ k)) - L.toFun i (t (φ k))) -
              L.framing i t₀)‖ := by
          congr 1
          simp only [hVdef]
          module
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [h1.2])]
              exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h1.1]))
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1.1]
              exact mul_le_of_le_one_left (norm_nonneg _) h1.2))
  have hstep : ∀ k, L.toFun i (t (φ k) + s (φ k)) - L.toFun i (t (φ k)) = ε (φ k) • V k :=
    fun k => by
      rw [he (φ k), hVdef]
      simp only [smul_add, smul_smul]
      rw [mul_comm (ε (φ k)) (1 - _), show ε (φ k) * (u (φ k) * (ε (φ k))⁻¹) = u (φ k) by
        field_simp [(hε (φ k)).1.ne']]
      abel
  -- the parameters come together
  have hs0 : s₀ = 0 := by
    have he0 : L.toFun i (t₀ + s₀) = L.toFun i t₀ := by
      rw [← sub_eq_zero]
      refine tendsto_nhds_unique (f := fun k => L.toFun i (t (φ k) + s (φ k)) -
        L.toFun i (t (φ k))) (((hL.continuous.tendsto _).comp (htlim.add hslim)).sub
          ((hL.continuous.tendsto _).comp htlim)) ?_
      simp only [hstep]
      simpa using hεlim.smul hV
    obtain ⟨-, m, hm⟩ := L.toLink.injective he0
    have hlt : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hs₀.1, hs₀.2, Real.pi_pos]
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    subst this
    simpa using hm
  subst hs0
  -- the velocity is then a multiple of the framing
  have hLd : HasStrictDerivAt (L.toFun i) (deriv (L.toFun i) t₀) t₀ :=
    hL.contDiffAt.hasStrictDerivAt (by simp)
  have hpair : Tendsto (fun k => (t (φ k) + s (φ k), t (φ k))) atTop (𝓝 (t₀, t₀)) :=
    (show Tendsto (fun k => t (φ k) + s (φ k)) atTop (𝓝 t₀) by simpa using htlim.add hslim)
      |>.prodMk_nhds htlim
  have hd : (fun k => ε (φ k) • V k - s (φ k) • deriv (L.toFun i) t₀) =o[atTop]
      fun k => s (φ k) :=
    (hLd.hasStrictFDerivAt.isLittleO.comp_tendsto hpair).congr'
      (Eventually.of_forall fun k => by simp [hstep])
      (Eventually.of_forall fun k => by simp)
  have hd' := hd.tendsto_inv_smul_nhds_zero
  have hne : ∀ᶠ k in atTop, s (φ k) ≠ 0 := by
    have hVne : ∀ᶠ k in atTop, V k ≠ 0 := hV.eventually_ne fun h => by
      have := L.not_tangent i t₀ 0
      simp [h] at this
    filter_upwards [hVne] with k hk h
    have := hstep k
    rw [h, add_zero, sub_self] at this
    exact hk ((smul_eq_zero.1 this.symm).resolve_left (hε _).1.ne')
  have hlim' : Tendsto (fun k => (ε (φ k) / s (φ k)) • V k) atTop
      (𝓝 (deriv (L.toFun i) t₀)) := by
    have := hd'.add_const (deriv (L.toFun i) t₀)
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hne] with k hk
    rw [smul_sub, inv_smul_smul₀ hk, sub_add_cancel, smul_smul, div_eq_inv_mul]
  have hf0 : L.framing i t₀ ≠ 0 := fun h => by
    have := L.not_tangent i t₀ 0
    simp [h] at this
  set v := L.framing i t₀
  have hvv : inner ℝ v v ≠ (0 : ℝ) := inner_self_ne_zero.2 hf0
  have hc' : Tendsto (fun k => ε (φ k) / s (φ k)) atTop
      (𝓝 (inner ℝ (deriv (L.toFun i) t₀) v / inner ℝ v v)) := by
    have h1 := (hlim'.inner (tendsto_const_nhds (x := v))).div
      ((hV.inner (tendsto_const_nhds (x := v))))
      hvv
    refine h1.congr' ?_
    filter_upwards [(hV.inner (tendsto_const_nhds (x := v))).eventually_ne hvv] with k hk
    rw [Pi.div_apply, real_inner_smul_left, mul_div_assoc, div_self hk, mul_one]
  set a := inner ℝ (deriv (L.toFun i) t₀) v / inner ℝ v v with ha
  have hcol : deriv (L.toFun i) t₀ = a • v := tendsto_nhds_unique hlim' (hc'.smul hV)
  rcases eq_or_ne a 0 with h | h
  · rw [h, zero_smul] at hcol
    exact L.toLink.deriv_ne_zero i t₀ hcol
  · exact L.not_tangent i t₀ a⁻¹ (by rw [hcol, inv_smul_smul₀ h])

/-- **The self-linking is read on any parallel reached by a family off the component.** -/
theorem exists_pos_forall_linkingIntegral_pushoff_eq (L : Knot.FramedLink E3 n) (i : Fin n)
    {J : Set ℝ} (hJ : IsOpen J) {δ : ℝ} (hδ : 0 < δ) (hδJ : Icc 0 δ ⊆ J) {c : ℝ → ℝ → E3}
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => c p.1 p.2) (J ×ˢ univ))
    (hper : ∀ a ∈ J, Function.Periodic (c a) (2 * Real.pi))
    (h0 : ∀ t, c 0 t = L.toFun i t)
    (hvel : ∀ t, HasDerivAt (fun a => c a t) (L.framing i t) 0)
    (hoff : ∀ a ∈ Ioc (0 : ℝ) δ, ∀ s t, L.toFun i s ≠ c a t) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (L.toFun i) (L.pushoff i ε) =
        Knot.linkingIntegral (L.toFun i) (c δ) := by
  obtain ⟨ε₀, hε₀, hseg⟩ :=
    exists_pos_forall_segment_ne L i hJ (hδJ ⟨le_rfl, hδ.le⟩) hc hper h0 hvel
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, fun ε hε hle => ?_⟩
  have hεJ : ε ∈ J := hδJ ⟨hε.le, hle.trans (min_le_right _ _)⟩
  have hce : ContDiff ℝ 2 (c ε) := contDiff_iff_contDiffAt.2 fun t =>
    (hc.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hεJ, mem_univ _⟩)).comp t
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => L.toFun i p.2 :=
    ((L.toLink.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out
  have hf : ContDiff ℝ 2 fun p : ℝ × ℝ => L.framing i p.2 :=
    ((L.contDiff_framing i).comp contDiff_snd).of_le ENat.LEInfty.out
  have first := Knot.linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => L.toFun i)
    (g₂ := fun u t =>
      L.toFun i t + ((1 - u) * ε) • L.framing i t + u • (c ε t - L.toFun i t))
    h1 ((h1.add (((contDiff_const.sub contDiff_fst).mul contDiff_const).smul hf)).add
      (contDiff_fst.smul ((hce.comp contDiff_snd).sub h1)))
    (fun _ t => L.toLink.periodic i t)
    (fun u t => by rw [L.toLink.periodic i t, L.periodic_framing i t, hper ε hεJ t])
    (u := 0) (u' := 1) (fun v hv s t => hseg ε ⟨hε, hle.trans (min_le_left _ _)⟩ v
      (by rwa [uIcc_of_le zero_le_one] at hv) s t)
  have e0 : (fun t => L.toFun i t + ((1 - (0 : ℝ)) * ε) • L.framing i t +
      (0 : ℝ) • (c ε t - L.toFun i t)) = L.pushoff i ε := funext fun t => by
    simp [Knot.FramedLink.pushoff]
  have e1 : (fun t => L.toFun i t + ((1 - (1 : ℝ)) * ε) • L.framing i t +
      (1 : ℝ) • (c ε t - L.toFun i t)) = c ε := funext fun t => by simp
  rw [e0, e1] at first
  rw [first]
  -- along the family from `ε` to `δ`
  have hmem : ∀ v : ℝ, ε + Real.smoothTransition v * (δ - ε) ∈ Icc ε δ := fun v =>
    ⟨by nlinarith [Real.smoothTransition.nonneg v, hle.trans (min_le_right ε₀ δ)],
      by nlinarith [Real.smoothTransition.le_one v, hle.trans (min_le_right ε₀ δ)]⟩
  have hg : ContDiff ℝ 2 fun p : ℝ × ℝ => c (ε + Real.smoothTransition p.1 * (δ - ε)) p.2 :=
    contDiff_iff_contDiffAt.2 fun p =>
      (hc.contDiffAt ((hJ.prod isOpen_univ).mem_nhds
        ⟨hδJ ⟨hε.le.trans (hmem p.1).1, (hmem p.1).2⟩, mem_univ _⟩)).comp p
      (f := fun p : ℝ × ℝ => (ε + Real.smoothTransition p.1 * (δ - ε), p.2))
      (((contDiff_const.add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)).prodMk
          contDiff_snd).contDiffAt)
  have second := Knot.linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => L.toFun i)
    (g₂ := fun v t => c (ε + Real.smoothTransition v * (δ - ε)) t) h1 hg
    (fun _ => L.toLink.periodic i)
    (fun v => hper _ (hδJ ⟨hε.le.trans (hmem v).1, (hmem v).2⟩))
    (fun v s t => hoff _ ⟨hε.trans_le (hmem v).1, (hmem v).2⟩ s t) 0 1
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using second

/-- **Framed links with isotopic links are isotopic if the linking integrals with one pair of
parallels of each component agree**, each parallel reached by a family off its component. -/
theorem isotopicB_of_linkingIntegral_parallels {L L' : Knot.FramedLink E3 n}
    (h : L.toLink.IsotopicB L'.toLink) {P P' : Fin n → ℝ → E3}
    (hP : ∀ i, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (L.toFun i) (L.pushoff i ε) = Knot.linkingIntegral (L.toFun i) (P i))
    (hP' : ∀ i, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (L'.toFun i) (L'.pushoff i ε) =
        Knot.linkingIntegral (L'.toFun i) (P' i))
    (heq : ∀ i, Knot.linkingIntegral (L.toFun i) (P i) =
      Knot.linkingIntegral (L'.toFun i) (P' i)) :
    L.IsotopicB L' := by
  choose a ha hPa using hP
  choose b hb hPb using hP'
  obtain ⟨m, hm, hle⟩ : ∃ m > 0, ∀ i, m ≤ a i ∧ m ≤ b i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun i => (hn.false i).elim⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => min (a i) (b i))
        Finset.univ_nonempty
      exact ⟨min (a j) (b j), lt_min (ha j) (hb j), fun i =>
        le_min_iff.1 (hj i (Finset.mem_univ i))⟩
  exact Knot.FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq.2
    ⟨h, m, hm, fun ε hε hεm i => by
      rw [hPa i ε hε (hεm.trans (hle i).1), hPb i ε hε (hεm.trans (hle i).2), heq i]⟩

end FarFloer.HaydenSundberg

end
