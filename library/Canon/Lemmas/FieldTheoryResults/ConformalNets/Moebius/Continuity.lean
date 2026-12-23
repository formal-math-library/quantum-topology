/-
The implementers of the Möbius transformations are strongly continuous.
-/
import Canon.Lemmas.ConformalNet.Continuity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.ArcActions

/-!
# Continuity of the implementers of the Möbius transformations

The transformations that fix the ends of the upper half are boosts along its axis. They depend
smoothly on the image of the middle, so the unitaries that keep the cone and implement them depend
continuously on it. Near the identity every transformation is a product of three such boosts, seen
in three intervals.

## Main results

* `FieldTheoryResults.ConformalNets.tendsto_apply_of_implements`: a representation of the Möbius group that
  implements on the vacuum circle is strongly continuous.
-/

open Filter Topology Set ConformalNet VonNeumannAlgebra
open scoped ContDiff Real ComplexConjugate

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {A : Net} {C : Net.CircleRep A} {S : StandardForm (A.alg upperHalf).alg}
  {R : S.space ≃ₗᵢ[ℂ] C.space}

/-- The derivatives in the second variable of a function that is smooth in two variables are smooth
in both. -/
theorem contDiffOn_iteratedDeriv {V : Set ℝ} (hV : IsOpen V) {Φ : ℝ → ℝ → ℝ}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (V ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv k (Φ p.1) p.2) (V ×ˢ univ) := by
  have hO : IsOpen (V ×ˢ (univ : Set ℝ)) := hV.prod isOpen_univ
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    refine ((ih.fderiv_of_isOpen hO (m := ∞) (by norm_num)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp => ?_
    have hd := ((ih.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    have hc : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    rw [iteratedDeriv_succ]
    exact (hd.comp_hasDerivAt p.2 hc).deriv

/-- They converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_iteratedDeriv {V : Set ℝ} (hV : IsOpen V) {Φ : ℝ → ℝ → ℝ}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (V ×ˢ univ)) (k : ℕ) {w : ℝ} (hw : w ∈ V)
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 w)) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => iteratedDeriv k (Φ (v n))) (iteratedDeriv k (Φ w)) atTop K := by
  intro u hu
  obtain ⟨O, hO, h'⟩ := hK.mem_uniformity_of_prod (f := fun w => iteratedDeriv k (Φ w))
    (((contDiffOn_iteratedDeriv hV h k).continuousOn).mono (prod_mono_right (subset_univ K))) hw
    (UniformSpace.symm hu)
  rw [hV.nhdsWithin_eq hw] at hO
  filter_upwards [hv hO] with n hn x hx using h' _ hn x hx

/-- Boosts belong to the universal cover of the Möbius group. -/
theorem exists_eq_boost {w : ℂ} (hw : ‖w‖ < 1) : ∃ σ : moebiusCover, ⇑σ.1 = boost w := by
  have h := isCircleDiffeo_boost hw
  obtain ⟨Ψ, -, -, hr⟩ := h.exists_inverse
  have e : ∀ s : ℝ, (Circle.exp (π / 2 * s) : ℂ) = circlePoint s := fun s => Circle.coe_exp _
  refine ⟨⟨h.strictMono.orderIsoOfRightInverse _ Ψ hr, 1, -w, by simpa using hw, fun t => ?_⟩, rfl⟩
  have hd : 1 - conj w * circlePoint t ≠ 0 := fun h₀ => by
    have := re_boostDenom_pos (w := conj w) (by rwa [RCLike.norm_conj]) t
    rw [h₀, Complex.zero_re] at this
    exact lt_irrefl _ this
  show (Circle.exp (π / 2 * boost w t) : ℂ) * _ = _
  rw [e, e, circlePoint_boost hw, map_neg, map_one, neg_mul, neg_add_eq_sub, div_mul_cancel₀ _ hd]
  ring

/-- A boost along the axis of the upper half. -/
theorem boost_mul_I {v : ℝ} (hv : |v| < 1) (t : ℝ) : boost (v * Complex.I) t =
    t - 4 / π * Real.arctan (v * Real.cos (π / 2 * t) / (1 - v * Real.sin (π / 2 * t))) := by
  rw [boost_eq (by simpa using hv)]
  simp [neg_div, Real.arctan_neg, sub_eq_add_neg]

/-- These boosts depend smoothly on the parameter. -/
theorem contDiffOn_boost :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => boost (p.1 * Complex.I) p.2) (Ioo (-1) 1 ×ˢ univ) := by
  refine ContDiffOn.congr (contDiff_snd.contDiffOn.sub (contDiffOn_const.mul
    (Real.contDiff_arctan.comp_contDiffOn (ContDiffOn.div (by fun_prop) (by fun_prop)
      fun p hp => ?_)))) fun p hp => boost_mul_I (abs_lt.2 hp.1) p.2
  have h₁ := Real.abs_sin_le_one (π / 2 * p.2)
  have h₂ : |p.1 * Real.sin (π / 2 * p.2)| < 1 := by
    rw [abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (abs_lt.2 hp.1) h₁
  exact (sub_pos.2 (abs_lt.1 h₂).2).ne'

/-- Two Möbius transformations that fix the ends of the upper half are equal if they move its middle
to the same point. -/
theorem eq_of_fixed {σ τ : moebiusCover} (h₁ : σ.1 (-1) = -1) (h₂ : σ.1 1 = 1) (h₁' : τ.1 (-1) = -1)
    (h₂' : τ.1 1 = 1) (h : σ.1 0 = τ.1 0) : σ = τ := by
  obtain ⟨s, hs, hl⟩ := exists_isMoebiusLift_of_apply_eq h₁ h₂
  obtain ⟨s', hs', hl'⟩ := exists_isMoebiusLift_of_apply_eq h₁' h₂'
  obtain ⟨r, hr, e₁, e₂⟩ := hl.exists_scale 0
  obtain ⟨r', hr', e₁', e₂'⟩ := hl'.exists_scale 0
  rw [h] at e₁ e₂
  have hp : 0 < lineSin (τ.1 0) := lineSin_pos (h₁' ▸ τ.1.lt_iff_lt.2 (by norm_num))
    ((τ.1.lt_iff_lt.2 one_pos).trans_eq h₂' |>.trans (by norm_num))
  have hr' : r = r' := mul_right_cancel₀ hp.ne' (e₂.symm.trans e₂')
  have hc : lineCos 0 ≠ 0 := by
    rw [lineCos, zero_add, mul_one, Real.cos_pi_div_four]
    positivity
  have hs : s = s' := mul_right_cancel₀ hc (by linear_combination e₁ - e₁' + lineCos (τ.1 0) * hr')
  subst hs
  exact Subtype.ext (DFunLike.coe_injective (hl.eq_of_apply_eq hl' (h₁.trans h₁'.symm)))

/-- For every image of the middle there is such a transformation, a boost along the axis. -/
theorem exists_boost_apply_zero {s : ℝ} (hs : |s| < 1) : ∃ v : ℝ, v = -Real.tan (π / 4 * s) ∧
    |v| < 1 ∧ ∃ σ : moebiusCover, ⇑σ.1 = boost (v * Complex.I) ∧ σ.1 (-1) = -1 ∧ σ.1 1 = 1 ∧
      σ.1 0 = s := by
  obtain ⟨l₁, l₂⟩ := abs_lt.1 hs
  have := Real.pi_pos
  obtain ⟨v, hv⟩ : ∃ v, v = -Real.tan (π / 4 * s) := ⟨_, rfl⟩
  have hv₁ : |v| < 1 := by
    rw [hv, abs_neg, ← Real.tan_pi_div_four, abs_lt, ← Real.tan_neg]
    exact ⟨Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by nlinarith) (by nlinarith),
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by nlinarith) (by linarith) (by nlinarith)⟩
  obtain ⟨τ, hτ⟩ := exists_eq_boost (w := v * Complex.I) (by simpa using hv₁)
  refine ⟨v, hv, hv₁, τ, hτ, ?_, ?_, ?_⟩
  · rw [hτ, boost_mul_I hv₁]
    simp
  · rw [hτ, boost_mul_I hv₁]
    simp
  · rw [hτ, boost_mul_I hv₁, hv]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, div_one]
    rw [Real.arctan_neg, Real.arctan_tan (by nlinarith) (by nlinarith)]
    field_simp
    ring

/-- A transformation that fixes the ends of the upper half is a boost along the axis. -/
theorem eq_boost_of_fixed {σ : moebiusCover} (h₁ : σ.1 (-1) = -1) (h₂ : σ.1 1 = 1) :
    |-Real.tan (π / 4 * σ.1 0)| < 1 ∧
      ⇑σ.1 = boost ((-Real.tan (π / 4 * σ.1 0) : ℝ) * Complex.I) := by
  obtain ⟨_, rfl, hv, τ, hτ, h₁', h₂', h₀⟩ := exists_boost_apply_zero (s := σ.1 0)
    (abs_lt.2 ⟨h₁ ▸ σ.1.lt_iff_lt.2 (by norm_num), (σ.1.lt_iff_lt.2 one_pos).trans_eq h₂⟩)
  exact ⟨hv, hτ ▸ congrArg (fun τ : moebiusCover => ⇑τ.1) (eq_of_fixed h₁ h₂ h₁' h₂' h₀.symm)⟩

/-- The parameter of the boost tends to zero with the image of the middle. -/
theorem tendsto_neg_tan : Tendsto (fun s => -Real.tan (π / 4 * s)) (𝓝 0) (𝓝 0) := by
  have : ContinuousAt (fun s => -Real.tan (π / 4 * s)) 0 :=
    ((Real.continuousAt_tan.2 (by simp)).comp (continuous_const_mul (π / 4)).continuousAt).neg
  simpa using this.tendsto

/-- **Dilations near the identity act by unitaries near the identity.** -/
theorem tendsto_of_fixed (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} (h : ∀ σ, C.Implements (onCircle R (U σ)) σ.1)
    {σ : ℕ → moebiusCover} (h₁ : ∀ n, (σ n).1 (-1) = -1) (h₂ : ∀ n, (σ n).1 1 = 1)
    (h₀ : Tendsto (fun n => (σ n).1 0) atTop (𝓝 0)) (v : S.space) :
    Tendsto (fun n => U (σ n) v) atTop (𝓝 v) := by
  choose k τ hk _ hG using fun n => isSqueezeUnitary_of_implements hA hR h
    ((exists_isMoebiusLift_of_apply_eq (h₁ n) (h₂ n)).choose_spec.2.isSqueeze (h₁ n))
  have hb := fun n => eq_boost_of_fixed (h₁ n) (h₂ n)
  have hd : ∀ {v : ℝ}, |v| < 1 → ContDiff ℝ ∞ (boost (v * Complex.I)) := fun hv =>
    (isCircleDiffeo_boost (by simpa using hv)).contDiff
  refine hA.tendsto_implementer (k := k) ⟨_, _, fun n => hd (hb n).1, hd (v := 0) (by simp),
    fun n t => ((hk n).1 t).trans (congrFun (hb n).2 t) |>.symm, fun t => ?_,
    fun j => tendstoUniformlyOn_iteratedDeriv (Φ := fun v : ℝ => boost (v * Complex.I)) isOpen_Ioo
      contDiffOn_boost j ⟨neg_one_lt_zero, one_pos⟩ (tendsto_neg_tan.comp h₀)
      isCompact_Icc⟩ (fun n x v => (hG n).1 x v |>.trans (by rw [(hk n).2])) (fun n => (hG n).2) v
  simp [boost_zero, Interval.Emb.id]

/-- Increasing bijections near the identity have inverses near the identity. -/
theorem tendsto_symm_apply {ι : Type*} {l : Filter ι} {f : ι → ℝ ≃o ℝ}
    (hf : ∀ t, Tendsto (fun i => f i t) l (𝓝 t)) {u : ι → ℝ} {t : ℝ} (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => (f i).symm (u i)) l (𝓝 t) :=
  tendsto_order.2 ⟨fun a ha => ((hf a).eventually_lt hu ha).mono fun i => (f i).lt_symm_apply.2,
    fun a ha => (hu.eventually_lt (hf a) ha).mono fun i => (f i).symm_apply_lt.2⟩

/-- **A representation that implements the Möbius transformations is strongly continuous.** -/
theorem tendsto_apply_of_implements (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} (h : ∀ σ, C.Implements (onCircle R (U σ)) σ.1)
    {ι : Type*} {l : Filter ι} {g : ι → moebiusCover} {g₀ : moebiusCover}
    (hg : ∀ t, Tendsto (fun i => (g i).1 t) l (𝓝 (g₀.1 t))) (v : S.space) :
    Tendsto (fun i => U (g i) v) l (𝓝 (U g₀ v)) := by
  -- the transformations that keep the upper half
  have hd : ∀ s, ∃ σ : moebiusCover, (σ.1 (-1) = -1 ∧ σ.1 1 = 1) ∧
      (|s| < 1 → σ.1 0 = s) := fun s => by
    by_cases hs : |s| < 1
    · obtain ⟨-, -, -, σ, -, h₁, h₂, h₀⟩ := exists_boost_apply_zero hs
      exact ⟨σ, ⟨h₁, h₂⟩, fun _ => h₀⟩
    · exact ⟨1, ⟨rfl, rfl⟩, fun h => absurd h hs⟩
  choose d hd hd₀ using hd
  have hlt : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 := continuous_abs.continuousAt.eventually_lt_const (by simp)
  have hdU : ∀ v, Tendsto (fun s => U (d s) v) (𝓝 0) (𝓝 v) := fun v =>
    tendsto_of_seq_tendsto fun s hs => tendsto_of_fixed hA hR h (fun n => (hd (s n)).1)
      (fun n => (hd (s n)).2) (hs.congr' ((hs.eventually hlt).mono fun n hn => (hd₀ _ hn).symm)) v
  have hdt : ∀ t, Tendsto (fun s => (d s).1 t) (𝓝 0) (𝓝 t) := fun t => by
    have hm : ((0 : ℝ), t) ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨⟨neg_one_lt_zero, one_pos⟩, mem_univ t⟩
    have hc := (contDiffOn_boost.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      hm)).tendsto.comp (tendsto_neg_tan.prodMk_nhds tendsto_const_nhds)
    simp only [Function.comp_def, Complex.ofReal_zero, zero_mul, boost_zero] at hc
    refine hc.congr' (hlt.mono fun s hs => ?_)
    show _ = (d s).1 t
    rw [(eq_boost_of_fixed (hd s).1 (hd s).2).2, hd₀ s hs]
  have key : ∀ (p : moebiusCover) {z : ℝ}, p.1 z = 0 → ∀ {x : ι → ℝ}, Tendsto x l (𝓝 z) →
      ∃ B : ι → moebiusCover, (∀ w, Tendsto (fun i => U (B i) w) l (𝓝 w)) ∧
        (∀ t, Tendsto (fun i => (B i).1 t) l (𝓝 t)) ∧ (∀ᶠ i in l, (B i).1 z = x i) ∧
          ∀ i t, p.1 t = -1 ∨ p.1 t = 1 → (B i).1 t = t := fun p {z} hz {x} hx => by
    have hpx : Tendsto (fun i => p.1 (x i)) l (𝓝 0) :=
      hz ▸ (p.1.continuous.tendsto z).comp hx
    refine ⟨fun i => p⁻¹ * (d (p.1 (x i)) * p), fun w => ?_, fun t => ?_, ?_, fun i t ht => ?_⟩
    · have := ((U p⁻¹).continuous.tendsto _).comp ((hdU (U p w)).comp hpx)
      rw [show U p⁻¹ (U p w) = w from (DFunLike.congr_fun (U.map_mul p⁻¹ p) w).symm.trans
        (by rw [inv_mul_cancel, map_one]; rfl)] at this
      simp only [map_mul]
      exact this
    · have := (p⁻¹.1.continuous.tendsto _).comp ((hdt (p.1 t)).comp hpx)
      rwa [show p⁻¹.1 (p.1 t) = t from p.1.symm_apply_apply t] at this
    · filter_upwards [hpx.eventually hlt] with i hi
      show p.1.symm ((d _).1 (p.1 z)) = x i
      rw [hz, hd₀ _ hi, p.1.symm_apply_apply]
    · show p.1.symm ((d _).1 (p.1 t)) = t
      rcases ht with ht | ht
      · rw [ht, (hd _).1, ← ht, p.1.symm_apply_apply]
      · rw [ht, (hd _).2, ← ht, p.1.symm_apply_apply]
  have comp : ∀ {B : ι → moebiusCover}, (∀ w, Tendsto (fun i => U (B i) w) l (𝓝 w)) →
      ∀ {a : ι → S.space} {b : S.space}, Tendsto a l (𝓝 b) → Tendsto (fun i => U (B i) (a i)) l
        (𝓝 b) := fun {B} hB {a b} ha =>
    tendsto_apply_apply_of_norm_le (A := fun i => (U (B i) : S.space →L[ℂ] S.space))
      (fun i v => ((U (B i)).norm_map v).le) hB ha
  -- a transformation that fixes `-1` and moves `1` to `0`
  obtain ⟨N, hN₁, hN₂⟩ : ∃ N : moebiusCover, N.1 (-1) = -1 ∧ N.1 1 = 0 := by
    obtain ⟨N, hN, hN₁⟩ := exists_triangularLift one_pos 1
    have hq : lineSin 0 = lineCos 0 := by
      rw [lineCos, lineSin, zero_add, mul_one, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hq₀ := lineSin_pos (t := 0) (by norm_num) (by norm_num)
    exact ⟨N, hN₁, hN.apply_eq hN₁ (inv_pos.2 hq₀) (by norm_num) (by norm_num)
      (by rw [lineCos_one, lineSin_one, ← hq, inv_mul_cancel₀ hq₀.ne']; ring)
      (by rw [lineCos_one, lineSin_one, inv_mul_cancel₀ hq₀.ne']; ring)⟩
  have one : ∀ {g : ι → moebiusCover}, (∀ t, Tendsto (fun i => (g i).1 t) l (𝓝 t)) →
      ∀ w, Tendsto (fun i => U (g i) w) l (𝓝 w) := fun {g} hg w => by
    obtain ⟨B, hB, hBt, hB₁, -⟩ := key ⟨OrderIso.addRight 1, addRight_mem_moebiusCover 1⟩
      (neg_add_cancel (1 : ℝ)) (hg (-1))
    obtain ⟨A, hA, hAt, hA₁, hA₂⟩ := key N hN₂ (tendsto_symm_apply hBt (hg 1))
    have hD := tendsto_symm_apply hAt (tendsto_symm_apply hBt (hg 0))
    refine (comp hB (comp hA ((hdU w).comp hD))).congr' ?_
    filter_upwards [hB₁, hA₁, hD.eventually hlt] with i hi₁ hi₂ hi₃
    have e : (A i)⁻¹ * ((B i)⁻¹ * g i) = d ((A i).1.symm ((B i).1.symm ((g i).1 0))) := by
      refine eq_of_fixed ?_ ?_ (hd _).1 (hd _).2 (hd₀ _ hi₃).symm
      · show (A i).1.symm ((B i).1.symm ((g i).1 (-1))) = -1
        rw [← hi₁, (B i).1.symm_apply_apply, (A i).1.symm_apply_eq, hA₂ i _ (.inl hN₁)]
      · show (A i).1.symm ((B i).1.symm ((g i).1 1)) = 1
        rw [← hi₂, (A i).1.symm_apply_apply]
    rw [show g i = B i * (A i * ((A i)⁻¹ * ((B i)⁻¹ * g i))) by group, e, map_mul, map_mul]
    rfl
  have e : ∀ i, U (g i) v = U (g i * g₀⁻¹) (U g₀ v) := fun i =>
    (DFunLike.congr_fun (congrArg U (inv_mul_cancel_right (g i) g₀).symm) v).trans
      (DFunLike.congr_fun (U.map_mul _ _) v)
  simp_rw [e]
  refine one (fun t => ?_) _
  have := hg (g₀.1.symm t)
  rwa [g₀.1.apply_symm_apply] at this

end FieldTheoryResults.ConformalNets
