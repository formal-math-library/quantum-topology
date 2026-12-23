/-
Square integrable weak solutions of systems of Dirac type have derivatives in square mean.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.Analysis.DiracSystem.WeakDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The lemma of Friedrichs

If a square integrable `w` with compact support is carried by a system of Dirac type, weakly, to
a square integrable `f`, then the images of the mollifications of `w` stay bounded in square
mean, the commutator of the system with the mollification being bounded. With the a priori
inequality this gives `w` weak derivatives in square mean.

## Main results

* `DiracSystem.tendsto_integral_norm_sq_mollify_sub`: mollifications converge in square mean.
* `DiracSystem.exists_hasWeakDeriv_of_bound`: the criterion for a weak derivative.
* `DiracSystem.IsWeakImage.exists_mollify_image_sq_le`: the bound of Friedrichs.
* `DiracSystem.IsWeakImage.memSobolevOn_one`: the first step of regularity.
-/

open MeasureTheory Filter Metric
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Mollifications of a square integrable function converge to it in square mean. -/
theorem tendsto_integral_norm_sq_mollify_sub {w : E → F} (hw : MemLp w 2 μ) :
    Tendsto (fun ε : ℝ => ∫ x, ‖mollify μ ε w x - w x‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set s : ℝ := Real.sqrt (η / 24) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  obtain ⟨g, hgs, hge, hgc, hg2⟩ :=
    hw.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ε := ENNReal.ofReal s)
      (by simpa using hs)
  have hd : MemLp (fun x => w x - g x) 2 μ := hw.sub hg2
  have hge2 : ∫ x, ‖w x - g x‖ ^ 2 ∂μ ≤ η / 24 := by
    have e := hge
    rw [show w - g = fun x => w x - g x from rfl,
      hd.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.ofReal_le_ofReal_iff hs.le] at e
    have e0 : 0 ≤ ∫ x, ‖w x - g x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at e
    exact (Real.sqrt_le_sqrt_iff (by linarith)).1 (hs_def ▸ e)
  set K := cthickening 1 (tsupport g) with hKdef
  have hK : IsCompact K := hgs.isCompact.cthickening
  set c : ℝ := Real.sqrt (η / (6 * (μ.real K + 1))) with hc_def
  have hpos : 0 < μ.real K + 1 := by positivity
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.1
    (hgs.isCompact_range hgc |> fun _ => hgc.uniformContinuous_of_tendsto_cocompact
      (x := 0) hgs.is_zero_at_infty) c hc
  refine ⟨min δ 1, lt_min hδ one_pos, fun ε (hε : 0 < ε) hεd => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hεd
  have hε1 : ε ≤ 1 := hεd.le.trans (min_le_right _ _)
  have h1 := memLp_mollify hε hd
  have hex : ∀ {f : E → F}, MemLp f 2 μ → ∀ x,
      Integrable (fun t => mollifier μ ε t • f (x - t)) μ :=
    fun hf x => (hasCompactSupport_mollifier hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollifier ε).continuous
      (hf.locallyIntegrable one_le_two) x
  have hmid : ∀ x, ‖mollify μ ε g x - g x‖ ^ 2 ≤ K.indicator (fun _ => c ^ 2) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have e : mollify μ ε g x - g x = ∫ t, mollifier μ ε t • (g (x - t) - g x) ∂μ := by
        simp_rw [smul_sub]
        rw [integral_sub (hex hg2 x) (((contDiff_mollifier ε).continuous
          |>.integrable_of_hasCompactSupport (hasCompactSupport_mollifier hε)).smul_const _),
          integral_smul_const, integral_mollifier hε, one_smul]
        rfl
      rw [e]
      refine (norm_integral_le_of_norm_le (g := fun t => mollifier μ ε t * c)
        (((contDiff_mollifier ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_mollifier hε)).mul_const _) (ae_of_all _ fun t => ?_)).trans_eq
        (by rw [integral_mul_const, integral_mollifier hε, one_mul])
      rcases lt_or_ge ‖t‖ ε with ht | ht
      · rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε t), ← dist_eq_norm]
        refine mul_le_mul_of_nonneg_left (hgδ ?_).le (mollifier_nonneg hε t)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact ht.trans (hεd.trans_le (min_le_left _ _))
      · simp [mollifier_eq_zero (μ := μ) hε ht]
    · rw [Set.indicator_of_notMem hx]
      have hgx : g x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (self_subset_cthickening _ h)
      have hm : mollify μ ε g x = 0 := mollify_eq_zero hε fun y hy =>
        image_eq_zero_of_notMem_tsupport fun h => hx (mem_cthickening_of_dist_le x y 1 _ h
          (by rw [dist_eq_norm]; exact (hy.trans_le hε1).le))
      simp [hgx, hm]
  have hpt : ∀ x, ‖mollify μ ε w x - w x‖ ^ 2 ≤ 3 * ‖mollify μ ε (fun y => w y - g y) x‖ ^ 2 +
      (3 * K.indicator (fun _ => c ^ 2) x + 3 * ‖w x - g x‖ ^ 2) := by
    intro x
    have e : mollify μ ε w x =
        mollify μ ε (fun y => w y - g y) x + mollify μ ε g x := by
      simp only [mollify_apply]
      rw [← integral_add (hex hd x) (hex hg2 x)]
      simp [smul_sub]
    have t := norm_add₃_le (a := mollify μ ε (fun y => w y - g y) x)
      (b := mollify μ ε g x - g x) (c := g x - w x)
    rw [show mollify μ ε (fun y => w y - g y) x + (mollify μ ε g x - g x) + (g x - w x) =
      mollify μ ε w x - w x by rw [e]; abel, norm_sub_rev (g x)] at t
    refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
    nlinarith [hmid x, sq_nonneg (‖mollify μ ε (fun y => w y - g y) x‖ -
      ‖mollify μ ε g x - g x‖), sq_nonneg (‖mollify μ ε g x - g x‖ - ‖w x - g x‖),
      sq_nonneg (‖mollify μ ε (fun y => w y - g y) x‖ - ‖w x - g x‖)]
  have i0 : Integrable (fun x => ‖mollify μ ε w x - w x‖ ^ 2) μ :=
    ((memLp_mollify hε hw).1.sub hw).norm.integrable_sq
  have i1 := h1.1.norm.integrable_sq.const_mul 3
  have i2 : Integrable (fun x => 3 * K.indicator (fun _ => c ^ 2) x) μ :=
    ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
      hK.measurableSet).const_mul 3
  have i3 := hd.norm.integrable_sq.const_mul 3
  have key := integral_mono i0 (i1.add (i2.add i3)) hpt
  simp only [Pi.add_apply] at key
  rw [integral_add i1 (g := fun x => 3 * K.indicator (fun _ => c ^ 2) x + 3 * ‖w x - g x‖ ^ 2)
      (i2.add i3), integral_add i2 i3, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator_const _ hK.measurableSet, smul_eq_mul] at key
  have hc2 : μ.real K * c ^ 2 ≤ η / 6 := by
    rw [hc_def, Real.sq_sqrt (by positivity)]
    calc μ.real K * (η / (6 * (μ.real K + 1))) ≤ (μ.real K + 1) * (η / (6 * (μ.real K + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η / 6 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith [h1.2]

omit [FiniteDimensional ℝ E] in
/-- A functional bound on the pairings with derivatives of test functions gives a weak
derivative. -/
theorem exists_hasWeakDeriv_of_bound {w : E → F} (hw : MemLp w 2 μ) {v : E} {C : ℝ}
    (hb : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      |∫ x, ⟪fderiv ℝ ψ x v, w x⟫ ∂μ| ≤ C * Real.sqrt (∫ x, ‖ψ x‖ ^ 2 ∂μ)) :
    ∃ g : E → F, MemLp g 2 μ ∧ HasWeakDeriv μ w v g := by
  set S : Set (Lp F 2 μ) :=
    {u | ∃ ψ : E → F, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ u =ᵐ[μ] ψ}
  let P : Submodule ℝ (Lp F 2 μ) :=
    { carrier := S
      add_mem' := by
        rintro u u' ⟨ψ, h1, h2, h3⟩ ⟨ψ', h1', h2', h3'⟩
        exact ⟨ψ + ψ', h1.add h1', h2.add h2', (Lp.coeFn_add u u').trans (h3.add h3')⟩
      zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero _ _ _⟩
      smul_mem' := by
        rintro c u ⟨ψ, h1, h2, h3⟩
        exact ⟨c • ψ, h1.const_smul c, h2.smul_left, (Lp.coeFn_smul c u).trans (h3.const_smul c)⟩ }
  choose ψ hψ hψs hψe using fun u : P => u.2
  have huniq : ∀ (u : P) (φ : E → F), ContDiff ℝ ∞ φ → u.1 =ᵐ[μ] φ → ψ u = φ := fun u φ hφ he =>
    Measure.eq_of_ae_eq ((hψe u).symm.trans he) (hψ u).continuous hφ.continuous
  have hadd : ∀ u u' : P, ψ (u + u') = ψ u + ψ u' := fun u u' =>
    huniq _ _ ((hψ u).add (hψ u')) ((Lp.coeFn_add u.1 u'.1).trans ((hψe u).add (hψe u')))
  have hsmul : ∀ (c : ℝ) (u : P), ψ (c • u) = c • ψ u := fun c u =>
    huniq _ _ ((hψ u).const_smul c) ((Lp.coeFn_smul c u.1).trans ((hψe u).const_smul c))
  have hi : ∀ u : P, Integrable (fun x => ⟪fderiv ℝ (ψ u) x v, w x⟫) μ := fun u =>
    integrable_inner_test (contDiff_fderiv_apply (hψ u) v).continuous
      ((hψs u).fderiv_apply ℝ v) hw
  let Λ : P →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, ⟪fderiv ℝ (ψ u) x v, w x⟫ ∂μ
      map_add' := fun u u' => by
        rw [hadd, ← integral_add (hi u) (hi u')]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [fderiv_add ((hψ u).differentiable (by simp) x) ((hψ u').differentiable (by simp) x),
          inner_add_left]
      map_smul' := fun c u => by
        rw [hsmul, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [fderiv_const_smul ((hψ u).differentiable (by simp) x), inner_smul_left] }
  have hbound : ∀ u : P, ‖Λ u‖ ≤ C * ‖u‖ := by
    intro u
    have e : ‖u.1‖ = Real.sqrt (∫ x, ‖ψ u x‖ ^ 2 ∂μ) := by
      rw [← Real.sqrt_sq (norm_nonneg u.1), ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine congrArg _ (integral_congr_ae ((hψe u).mono fun x hx => ?_))
      simp [hx]
    rw [Submodule.coe_norm, e, Real.norm_eq_abs]
    exact hb _ (hψ u) (hψs u)
  obtain ⟨Φ, hΦ, -⟩ := exists_extension_norm_eq P (Λ.mkContinuous C hbound)
  set G := (InnerProductSpace.toDual ℝ (Lp F 2 μ)).symm Φ
  refine ⟨fun x => -G x, (Lp.memLp G).neg, fun φ hφ hφs => ?_⟩
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφs
  set u := hφ2.toLp φ
  have hu : u ∈ P := ⟨φ, hφ, hφs, hφ2.coeFn_toLp⟩
  have h1 := hΦ ⟨u, hu⟩
  rw [LinearMap.mkContinuous_apply] at h1
  have h2 : Λ ⟨u, hu⟩ = ∫ x, ⟪fderiv ℝ φ x v, w x⟫ ∂μ := by
    show ∫ x, ⟪fderiv ℝ (ψ ⟨u, hu⟩) x v, w x⟫ ∂μ = _
    rw [huniq ⟨u, hu⟩ φ hφ (hφ2.coeFn_toLp)]
  have h3 : Φ u = ∫ x, ⟪G x, u x⟫ ∂μ := by
    rw [← L2.inner_def, InnerProductSpace.toDual_symm_apply]
  simp only [inner_neg_right, integral_neg, neg_neg]
  rw [← h2, ← h1, h3]
  exact integral_congr_ae (hφ2.coeFn_toLp.mono fun x hx => by
    simp only [u, hx, real_inner_comm])

variable {ι : Type*} [Fintype ι] {v : ι → E} {a : ι → E → F →L[ℝ] F} {w f : E → F} {K : Set E}

/-- The image of a mollification is the mollification of the image and a commutator. -/
theorem IsWeakImage.inner_mollify_eq (h : IsWeakImage μ v a w f) (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) (x : E) (e : F) :
    ⟪e, mollify μ ε f x⟫ =
      ∑ i, ∫ t, (fderiv ℝ (mollifier μ ε) t (v i) * ⟪e, a i (x - t) (w (x - t))⟫ -
        mollifier μ ε t * ⟪e, fderiv ℝ (a i) (x - t) (v i) (w (x - t))⟫) ∂μ := by
  set ρ : E → ℝ := mollifier μ ε with hρ_def
  have hρ : ContDiff ℝ ∞ ρ := contDiff_mollifier ε
  have hφ : ContDiff ℝ ∞ fun y => ρ (x - y) • e :=
    (hρ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hφs : HasCompactSupport fun y => ρ (x - y) • e := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall x ε)) fun y hy => ?_
    rw [hρ_def, mollifier_eq_zero hε, zero_smul]
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hy
    exact (not_le.1 hy).le
  have hd : ∀ y u, fderiv ℝ (fun y => ρ (x - y) • e) y u =
      (-(fderiv ℝ ρ (x - y) u)) • e := fun y u => by
    have h1 := (((hρ.differentiable (by simp) (x - y)).hasFDerivAt).comp y
      ((hasFDerivAt_id y).const_sub x)).smul_const e
    rw [HasFDerivAt.fderiv (by simpa [Function.comp_def] using h1)]
    simp
  have h0 := h _ hφ hφs
  simp only [hd, inner_smul_left, conj_trivial] at h0
  have hLHS : ∫ y, ρ (x - y) * ⟪e, f y⟫ ∂μ = ⟪e, mollify μ ε f x⟫ := by
    rw [mollify_apply, ← integral_inner (f := fun t => ρ t • f (x - t))
      ((hasCompactSupport_mollifier hε).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) hρ.continuous (hf.locallyIntegrable one_le_two) x) e,
      ← integral_sub_left_eq_self _ μ x]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [inner_smul_right]
  rw [← hLHS, h0, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_neg, ← integral_sub_left_eq_self _ μ x]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [sub_sub_cancel]
  ring

variable {B : ι → ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The integrand of the commutator of a coefficient with a mollification is small. -/
theorem abs_commutator_le {a : E → F →L[ℝ] F} {R M ε r : ℝ} (ha : Differentiable ℝ a)
    (hM : ∀ z ∈ closedBall (0 : E) R, ‖fderiv ℝ a z‖ ≤ M) {x t : E}
    (hx : x ∈ closedBall (0 : E) R) (hy : x - t ∈ closedBall (0 : E) R) (ht : ‖t‖ ≤ ε)
    (hr : 0 ≤ r) (L : E →L[ℝ] ℝ) (v : E) (u e : F) :
    |L v * ⟪e, a x u - a (x - t) u⟫ + r * ⟪e, fderiv ℝ a (x - t) v u⟫| ≤
      ‖e‖ * ((|M| * ‖v‖) * ε * ‖L‖ + (|M| * ‖v‖) * r) * ‖u‖ := by
  have hlip : ‖a x - a (x - t)‖ ≤ |M| * ‖t‖ := by
    have := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (f := a)
      (fun z _ => ha z) (fun z hz => (hM z hz).trans (le_abs_self _)) hy hx
    rwa [sub_sub_cancel] at this
  have e1 : |⟪e, a x u - a (x - t) u⟫| ≤ ‖e‖ * (|M| * ε * ‖u‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hlip.trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))) (norm_nonneg _))
  have e2 : |⟪e, fderiv ℝ a (x - t) v u⟫| ≤ ‖e‖ * (|M| * ‖v‖ * ‖u‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (((fderiv ℝ a (x - t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hM _ hy).trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _))
  have e3 : |L v| ≤ ‖L‖ * ‖v‖ := by simpa using L.le_opNorm v
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hr]
  calc _ ≤ ‖L‖ * ‖v‖ * (‖e‖ * (|M| * ε * ‖u‖)) + r * (‖e‖ * (|M| * ‖v‖ * ‖u‖)) :=
        add_le_add (mul_le_mul e3 e1 (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left e2 hr)
    _ = _ := by ring

/-- The commutator of the system with a mollification, paired with a vector. -/
theorem IsWeakImage.inner_commutator_eq (hK : IsCompact K) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : IsWeakImage μ v a w f) (hw : MemLp w 2 μ) (hw0 : ∀ x ∉ K, w x = 0) (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) (x : E) (e : F) :
    ⟪e, (∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i))) - mollify μ ε f x⟫ =
      ∑ i, ∫ t, (fderiv ℝ (mollifier μ ε) t (v i) *
        ⟪e, a i x (w (x - t)) - a i (x - t) (w (x - t))⟫ +
        mollifier μ ε t * ⟪e, fderiv ℝ (a i) (x - t) (v i) (w (x - t))⟫) ∂μ ∧
    ∀ i, Integrable (fun t => fderiv ℝ (mollifier μ ε) t (v i) *
        ⟪e, a i x (w (x - t)) - a i (x - t) (w (x - t))⟫ +
        mollifier μ ε t * ⟪e, fderiv ℝ (a i) (x - t) (v i) (w (x - t))⟫) μ := by
  have hρ : ContDiff ℝ ∞ (mollifier μ ε : E → ℝ) := contDiff_mollifier ε
  have hwl := hw.locallyIntegrable one_le_two
  have hJ : ∀ i, Integrable (fun t => fderiv ℝ (mollifier μ ε) t (v i) • w (x - t)) μ :=
    fun i => ((hasCompactSupport_mollifier hε).fderiv_apply ℝ _).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_fderiv_apply hρ _).continuous hwl x
  have hA : ∀ i, Integrable (fun t => fderiv ℝ (mollifier μ ε) t (v i) *
      ⟪e, a i (x - t) (w (x - t))⟫ -
      mollifier μ ε t * ⟪e, fderiv ℝ (a i) (x - t) (v i) (w (x - t))⟫) μ := by
    intro i
    have l1 := ((hasCompactSupport_mollifier hε).fderiv_apply ℝ (v i)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ) (contDiff_fderiv_apply hρ (v i)).continuous
      ((memLp_clm_apply hK (ha i).continuous hw hw0).locallyIntegrable one_le_two) x
    have l2 := (hasCompactSupport_mollifier hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hρ.continuous
      ((memLp_clm_apply hK (contDiff_fderiv_apply (ha i) (v i)).continuous hw
        hw0).locallyIntegrable one_le_two) x
    refine (((innerSL ℝ e).integrable_comp l1).sub
      ((innerSL ℝ e).integrable_comp l2)).congr (ae_of_all _ fun t => ?_)
    simp
  have hB : ∀ i, Integrable (fun t =>
      ((innerSL ℝ e).comp (a i x)) (fderiv ℝ (mollifier μ ε) t (v i) • w (x - t))) μ :=
    fun i => ((innerSL ℝ e).comp (a i x)).integrable_comp (hJ i)
  have hcomb : ∀ i t, ((innerSL ℝ e).comp (a i x))
      (fderiv ℝ (mollifier μ ε) t (v i) • w (x - t)) -
      (fderiv ℝ (mollifier μ ε) t (v i) * ⟪e, a i (x - t) (w (x - t))⟫ -
        mollifier μ ε t * ⟪e, fderiv ℝ (a i) (x - t) (v i) (w (x - t))⟫) =
      fderiv ℝ (mollifier μ ε) t (v i) * ⟪e, a i x (w (x - t)) - a i (x - t) (w (x - t))⟫ +
        mollifier μ ε t * ⟪e, fderiv ℝ (a i) (x - t) (v i) (w (x - t))⟫ := fun i t => by
    simp [inner_sub_right]
    ring
  refine ⟨?_, fun i => ((hB i).sub (hA i)).congr (ae_of_all _ (hcomb i))⟩
  rw [inner_sub_right, inner_sum, h.inner_mollify_eq hf hε x e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_mollify_apply hε hwl]
  refine Eq.trans ?_ ((integral_sub (hB i) (hA i)).symm.trans (integral_congr_ae
    (ae_of_all _ (hcomb i))))
  rw [ContinuousLinearMap.integral_comp_comm _ (hJ i), ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]

/-- The commutator of the system with a mollification is bounded by a kernel of bounded mass. -/
theorem IsWeakImage.norm_commutator_le (hK : IsCompact K) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : IsWeakImage μ v a w f) (hw : MemLp w 2 μ) (hw0 : ∀ x ∉ K, w x = 0) (hf : MemLp f 2 μ)
    {R : ℝ} (hR : cthickening 1 K ⊆ closedBall 0 R) {M : ι → ℝ}
    (hM : ∀ i, ∀ z ∈ closedBall (0 : E) R, ‖fderiv ℝ (a i) z‖ ≤ M i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : E) :
    ‖(∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i))) - mollify μ ε f x‖ ≤
      ∫ t, ((∑ i, |M i| * ‖v i‖) * ε * ‖fderiv ℝ (mollifier μ ε) t‖ +
        (∑ i, |M i| * ‖v i‖) * mollifier μ ε t) * ‖w (x - t)‖ ∂μ := by
  set A : ℝ := ∑ i, |M i| * ‖v i‖ with hA_def
  set k : E → ℝ := fun t => A * ε * ‖fderiv ℝ (mollifier μ ε) t‖ + A * mollifier μ ε t
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hρ : ContDiff ℝ ∞ (mollifier μ ε : E → ℝ) := contDiff_mollifier ε
  have hkc : Continuous k := (continuous_const.mul (hρ.continuous_fderiv (by simp)).norm).add
    (continuous_const.mul hρ.continuous)
  have hkz : ∀ t, ε < ‖t‖ → k t = 0 := fun t ht => by
    have hz : fderiv ℝ (mollifier μ ε) t = 0 := fderiv_of_notMem_tsupport ℝ fun hm =>
      ht.not_ge (mem_closedBall_zero_iff.1 (tsupport_mollifier_subset hε hm))
    simp [k, hz, mollifier_eq_zero (μ := μ) hε ht.le]
  have hks : HasCompactSupport k := HasCompactSupport.intro (isCompact_closedBall 0 ε) fun t ht =>
    hkz t (by simpa [mem_closedBall_zero_iff] using ht)
  have hI : Integrable (fun t => k t * ‖w (x - t)‖) μ :=
    hks.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hkc
      (hw.norm.locallyIntegrable one_le_two) x
  set D := (∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i))) - mollify μ ε f x
  obtain ⟨heq, hi⟩ := h.inner_commutator_eq hK ha hw hw0 hf hε x D
  have hb : ∀ t, ∑ i, |fderiv ℝ (mollifier μ ε) t (v i) *
      ⟪D, a i x (w (x - t)) - a i (x - t) (w (x - t))⟫ +
      mollifier μ ε t * ⟪D, fderiv ℝ (a i) (x - t) (v i) (w (x - t))⟫| ≤
      ‖D‖ * (k t * ‖w (x - t)‖) := by
    intro t
    rcases lt_or_ge ε ‖t‖ with ht | ht
    · have hz : fderiv ℝ (mollifier μ ε) t = 0 := fderiv_of_notMem_tsupport ℝ fun hm =>
        ht.not_ge (mem_closedBall_zero_iff.1 (tsupport_mollifier_subset hε hm))
      simp [hz, hkz t ht, mollifier_eq_zero (μ := μ) hε ht.le]
    by_cases hwt : w (x - t) = 0
    · simp [hwt]
    have hyK : x - t ∈ K := by_contra fun hn => hwt (hw0 _ hn)
    have hy : x - t ∈ closedBall (0 : E) R := hR (self_subset_cthickening _ hyK)
    have hx : x ∈ closedBall (0 : E) R := hR (mem_cthickening_of_dist_le x (x - t) 1 _ hyK
      (by rw [dist_eq_norm, sub_sub_cancel]; exact ht.trans hε1))
    rw [show ‖D‖ * (k t * ‖w (x - t)‖) = ∑ i, ‖D‖ * ((|M i| * ‖v i‖) * ε *
        ‖fderiv ℝ (mollifier μ ε) t‖ + (|M i| * ‖v i‖) * mollifier μ ε t) * ‖w (x - t)‖ by
      simp only [k, A, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring]
    exact Finset.sum_le_sum fun i _ => abs_commutator_le ((ha i).differentiable (by simp))
      (hM i) hx hy ht (mollifier_nonneg hε t) _ (v i) _ D
  have hsq : ‖D‖ * ‖D‖ ≤ ‖D‖ * ∫ t, k t * ‖w (x - t)‖ ∂μ := by
    rw [← real_inner_self_eq_norm_mul_norm, ← integral_const_mul, heq]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs).trans ?_))
    rw [← integral_finsetSum _ fun i _ => (hi i).abs]
    exact integral_mono (integrable_finsetSum _ fun i _ => (hi i).abs) (hI.const_mul _) hb
  rcases eq_or_lt_of_le (norm_nonneg D) with h0 | h0
  · rw [← h0]
    exact integral_nonneg fun t => mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hA hε.le)
      (norm_nonneg _)) (mul_nonneg hA (mollifier_nonneg hε t))) (norm_nonneg _)
  · exact le_of_mul_le_mul_left hsq h0

/-- **The lemma of Friedrichs**: the images of the mollifications of a weak solution are bounded
in square mean. -/
theorem IsWeakImage.exists_mollify_image_sq_le (hK : IsCompact K) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : IsWeakImage μ v a w f) (hw : MemLp w 2 μ) (hw0 : ∀ x ∉ K, w x = 0) (hf : MemLp f 2 μ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ x, ‖∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i))‖ ^ 2 ∂μ ≤ C := by
  obtain ⟨R, hR⟩ := (hK.cthickening (r := 1)).isBounded.subset_closedBall 0
  choose M hM using fun i => (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (((ha i).continuous_fderiv (by simp)).continuousOn)
  obtain ⟨C₀, hC₀, hC₀'⟩ := integral_norm_fderiv_mollifier (E := E) μ
  set A : ℝ := ∑ i, |M i| * ‖v i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ⟨2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + 2 * ((A * C₀ + A) ^ 2 * ∫ x, ‖w x‖ ^ 2 ∂μ),
    fun ε hε hε1 => ?_⟩
  set k : E → ℝ := fun t => A * ε * ‖fderiv ℝ (mollifier μ ε) t‖ + A * mollifier μ ε t
  have hρ : ContDiff ℝ ∞ (mollifier μ ε : E → ℝ) := contDiff_mollifier ε
  have hρi : Integrable (mollifier μ ε : E → ℝ) μ :=
    hρ.continuous.integrable_of_hasCompactSupport (hasCompactSupport_mollifier hε)
  have hDρc : Continuous fun t => ‖fderiv ℝ (mollifier μ ε : E → ℝ) t‖ :=
    (hρ.continuous_fderiv (by simp)).norm
  have hkc : Continuous k :=
    (continuous_const.mul hDρc).add (continuous_const.mul hρ.continuous)
  have hkz : ∀ t, ε < ‖t‖ → k t = 0 := fun t ht => by
    have hz : fderiv ℝ (mollifier μ ε) t = 0 := fderiv_of_notMem_tsupport ℝ fun hm =>
      ht.not_ge (mem_closedBall_zero_iff.1 (tsupport_mollifier_subset hε hm))
    simp [k, hz, mollifier_eq_zero (μ := μ) hε ht.le]
  have hks : HasCompactSupport k := HasCompactSupport.intro (isCompact_closedBall 0 ε) fun t ht =>
    hkz t (by simpa [mem_closedBall_zero_iff] using ht)
  have hk0 : ∀ t, 0 ≤ k t := fun t => add_nonneg
    (mul_nonneg (mul_nonneg hA hε.le) (norm_nonneg _)) (mul_nonneg hA (mollifier_nonneg hε t))
  have hint : ∫ t, k t ∂μ = A * C₀ + A := by
    have i1 : Integrable (fun t => ‖fderiv ℝ (mollifier μ ε : E → ℝ) t‖) μ :=
      hDρc.integrable_of_hasCompactSupport
        (HasCompactSupport.intro ((hasCompactSupport_mollifier (μ := μ) hε).fderiv ℝ)
          fun t ht => by rw [image_eq_zero_of_notMem_tsupport ht, norm_zero])
    rw [integral_add (i1.const_mul _) (hρi.const_mul _), integral_const_mul, integral_const_mul,
      integral_mollifier hε, hC₀' ε hε]
    field_simp
  set D : E → F := fun x =>
    (∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i))) - mollify μ ε f x
  have hwl := hw.locallyIntegrable one_le_two
  have hcl : Continuous fun x => ∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i)) :=
    continuous_finsetSum _ fun i _ => (ha i).continuous.clm_apply
      (((contDiff_mollify hε hwl).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hDc : Continuous D :=
    hcl.sub (contDiff_mollify hε (hf.locallyIntegrable one_le_two)).continuous
  have hDle : ∀ x, ‖D x‖ ≤ ∫ t, k t * ‖w (x - t)‖ ∂μ :=
    h.norm_commutator_le hK ha hw hw0 hf hR hM hε hε1
  obtain ⟨hD2, hDb⟩ := integral_norm_sq_le_of_kernel hkc hks hk0 hw.norm
    hDc.aestronglyMeasurable hDle
  obtain ⟨hf2, hfb⟩ := memLp_mollify hε hf
  rw [hint] at hDb
  have hpt : ∀ x, ‖∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i))‖ ^ 2 ≤
      2 * ‖mollify μ ε f x‖ ^ 2 + 2 * ‖D x‖ ^ 2 := fun x => by
    have t := norm_add_le (mollify μ ε f x) (D x)
    rw [show mollify μ ε f x + D x = ∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i)) by
      simp [D]] at t
    nlinarith [norm_nonneg (∑ i, a i x (fderiv ℝ (mollify μ ε w) x (v i))),
      sq_nonneg (‖mollify μ ε f x‖ - ‖D x‖)]
  have i1 := hf2.norm.integrable_sq.const_mul 2
  have i2 := hD2.norm.integrable_sq.const_mul 2
  refine (integral_mono ((i1.add i2).mono' (hcl.norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hpt x)) (i1.add i2) hpt).trans ?_
  rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
  linarith

/-- The first step of regularity: a square integrable weak solution with compact support of a
system of Dirac type has square integrable weak derivatives. -/
theorem IsWeakImage.memSobolevOn_one (hK : IsCompact K) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hab : ∀ i j x p q, ⟪a i x p, a j x q⟫ = ⟪p, B i j x q⟫)
    (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (hG : ∀ i j, ContDiff ℝ 1 (G i j))
    (hBG : ∀ i j x, B i j x + B j i x = (2 * G i j x) • ContinuousLinearMap.id ℝ F)
    (hpos : ∀ x ∈ cthickening δ K, ∀ p : ι → F,
      c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    (h : IsWeakImage μ v a w f) (hw : MemLp w 2 μ) (hw0 : ∀ x ∉ K, w x = 0) (hf : MemLp f 2 μ) :
    MemSobolevOn μ v K 1 w := by
  refine ⟨⟨hw, hw0⟩, fun l => ?_⟩
  obtain ⟨C₁, hC₁, hgard⟩ := exists_sum_integral_sq_le (μ := μ) (hK.cthickening (r := δ)) v hab hB
    hG hBG hc hpos
  obtain ⟨C₂, hC₂⟩ := h.exists_mollify_image_sq_le hK ha hw hw0 hf
  set C : ℝ := 2 / c * (C₂ + C₁ * ∫ x, ‖w x‖ ^ 2 ∂μ)
  have hwl := hw.locallyIntegrable one_le_two
  have hb : ∀ ε, 0 < ε → ε ≤ min δ 1 →
      ∫ x, ‖fderiv ℝ (mollify μ ε w) x (v l)‖ ^ 2 ∂μ ≤ C := by
    intro ε hε hεm
    have hsub : tsupport (mollify μ ε w) ⊆ cthickening δ K :=
      closure_minimal (fun x hx => by
        by_contra hn
        exact hx (mollify_eq_zero hε fun y hy => hw0 y fun hyK => hn
          (mem_cthickening_of_dist_le x y δ K hyK
            (by rw [dist_eq_norm]; exact (hy.trans_le (hεm.trans (min_le_left _ _))).le))))
        isClosed_cthickening
    have g1 := hgard _ ((contDiff_mollify hε hwl).of_le (WithTop.coe_le_coe.2 le_top)) hsub
    have g2 := hC₂ ε hε (hεm.trans (min_le_right _ _))
    have g3 := mul_le_mul_of_nonneg_left (memLp_mollify hε hw).2 hC₁
    have g4 : ∫ x, ‖fderiv ℝ (mollify μ ε w) x (v l)‖ ^ 2 ∂μ ≤
        ∑ i, ∫ x, ‖fderiv ℝ (mollify μ ε w) x (v i)‖ ^ 2 ∂μ :=
      Finset.single_le_sum (f := fun i => ∫ x, ‖fderiv ℝ (mollify μ ε w) x (v i)‖ ^ 2 ∂μ)
        (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ l)
    rw [show C = (C₂ + C₁ * ∫ x, ‖w x‖ ^ 2 ∂μ) / (c / 2) by simp only [C]; field_simp,
      le_div_iff₀ (by linarith)]
    nlinarith
  suffices hbd : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      |∫ x, ⟪fderiv ℝ ψ x (v l), w x⟫ ∂μ| ≤ Real.sqrt C * Real.sqrt (∫ x, ‖ψ x‖ ^ 2 ∂μ) by
    obtain ⟨g, hg2, hg⟩ := exists_hasWeakDeriv_of_bound hw hbd
    exact ⟨K.indicator g, hg.congr (by
      filter_upwards [hg.ae_eq_zero hK.isClosed hg2 hw0] with x hx
      by_cases hxK : x ∈ K <;> simp [hxK, hx]),
      hg2.indicator hK.measurableSet, fun x hx => Set.indicator_of_notMem hx _⟩
  intro ψ hψ hψs
  set S : ℝ := Real.sqrt (∫ x, ‖fderiv ℝ ψ x (v l)‖ ^ 2 ∂μ)
  have cs : ∀ {p q : E → F}, MemLp p 2 μ → MemLp q 2 μ →
      |∫ x, ⟪p x, q x⟫ ∂μ| ≤
        Real.sqrt (∫ x, ‖p x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖q x‖ ^ 2 ∂μ) := by
    intro p q hp hq
    have hn : ∀ {r : E → F} (hr : MemLp r 2 μ),
        ‖hr.toLp r‖ = Real.sqrt (∫ x, ‖r x‖ ^ 2 ∂μ) := fun {r} hr => by
      rw [← Real.sqrt_sq (norm_nonneg (hr.toLp r)), ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact congrArg _ (integral_congr_ae (hr.coeFn_toLp.mono fun x hx => by
        simp [hx]))
    rw [← hn hp, ← hn hq, show ∫ x, ⟪p x, q x⟫ ∂μ = ⟪hp.toLp p, hq.toLp q⟫ from
      (L2.inner_def (𝕜 := ℝ) (hp.toLp p) (hq.toLp q)).symm ▸ integral_congr_ae (by
        filter_upwards [hp.coeFn_toLp, hq.coeFn_toLp] with x h1 h2; simp [h1, h2])]
    exact abs_real_inner_le_norm _ _
  have hψ2 : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hψs
  have hd2 : MemLp (fun x => fderiv ℝ ψ x (v l)) 2 μ :=
    (contDiff_fderiv_apply hψ _).continuous.memLp_of_hasCompactSupport (hψs.fderiv_apply ℝ _)
  have key : ∀ ε, 0 < ε → ε ≤ min δ 1 → |∫ x, ⟪fderiv ℝ ψ x (v l), w x⟫ ∂μ| ≤
      Real.sqrt C * Real.sqrt (∫ x, ‖ψ x‖ ^ 2 ∂μ) +
        S * Real.sqrt (∫ x, ‖mollify μ ε w x - w x‖ ^ 2 ∂μ) := by
    intro ε hε hεm
    have hme := (memLp_mollify hε hw).1
    have hmd : MemLp (fun x => fderiv ℝ (mollify μ ε w) x (v l)) 2 μ :=
      (contDiff_fderiv_apply (contDiff_mollify hε hwl) _).continuous.memLp_of_hasCompactSupport
        ((HasCompactSupport.intro (hK.cthickening (r := ε)) fun x hx =>
          mollify_eq_zero hε fun y hy => hw0 y fun hyK => hx
            (mem_cthickening_of_dist_le x y ε K hyK
              (by rw [dist_eq_norm]; exact hy.le))).fderiv_apply ℝ _)
    have ibp : ∫ x, ⟪fderiv ℝ ψ x (v l), mollify μ ε w x⟫ ∂μ =
        -∫ x, ⟪ψ x, fderiv ℝ (mollify μ ε w) x (v l)⟫ ∂μ := by
      have e := integral_inner_fderiv_eq (μ := μ) (hψ.of_le (by simp))
        ((contDiff_mollify hε hwl).of_le (by simp))
        (contDiff_const (c := ContinuousLinearMap.id ℝ F)) hψs (v l)
      simpa using e
    have split : ∫ x, ⟪fderiv ℝ ψ x (v l), w x⟫ ∂μ =
        -(∫ x, ⟪ψ x, fderiv ℝ (mollify μ ε w) x (v l)⟫ ∂μ) -
          ∫ x, ⟪fderiv ℝ ψ x (v l), mollify μ ε w x - w x⟫ ∂μ := by
      simp only [inner_sub_right]
      rw [integral_sub (integrable_inner_test (contDiff_fderiv_apply hψ _).continuous
        (hψs.fderiv_apply ℝ _) hme) (integrable_inner_test
          (contDiff_fderiv_apply hψ _).continuous (hψs.fderiv_apply ℝ _) hw), ibp]
      ring
    rw [split]
    refine (abs_sub _ _).trans (add_le_add ?_ (cs hd2 (hme.sub hw)))
    rw [abs_neg, mul_comm (Real.sqrt C)]
    exact (cs hψ2 hmd).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb ε hε hεm))
      (Real.sqrt_nonneg _))
  have hlim : Tendsto (fun ε : ℝ => Real.sqrt C * Real.sqrt (∫ x, ‖ψ x‖ ^ 2 ∂μ) +
      S * Real.sqrt (∫ x, ‖mollify μ ε w x - w x‖ ^ 2 ∂μ)) (𝓝[>] 0)
      (𝓝 (Real.sqrt C * Real.sqrt (∫ x, ‖ψ x‖ ^ 2 ∂μ))) := by
    have := (((tendsto_integral_norm_sq_mollify_sub hw).sqrt).const_mul S).const_add
      (Real.sqrt C * Real.sqrt (∫ x, ‖ψ x‖ ^ 2 ∂μ))
    simpa using this
  exact ge_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (lt_min hδ one_pos)] with ε hε using key ε hε.1 hε.2)

end DiracSystem
