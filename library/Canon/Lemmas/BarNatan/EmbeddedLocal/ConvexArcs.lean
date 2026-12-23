/-
Disjoint arcs across a convex part of the plane moved to the segments between their ends.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.BarNatan.EmbeddedLocal.StraightLine
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Arcs across a convex set

Disjoint smooth arcs lie in an open convex set, have their end points outside and run along the
segments between them near the ends.  A family of diffeomorphisms with compact support in the set
carries all of them to the segments.

One arc together with the rest of its line is straightened in the plane.  The support becomes small
when the arc is first contracted towards the middle of the segment.  The other arcs lie on the sides
of this segment then, which are convex.

## Main definitions

* `RefinedNotions.EmbeddedLocal.IsArcAcross Ω a b A`: the arcs.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_isSupportedFamily_openSegment`: the family.
-/

open Set Manifold Function Metric Filter Topology
open scoped ContDiff NNReal

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- A compact set that is star-shaped about the origin is contracted inside an open set by a family
that keeps the real axis. -/
theorem exists_isSupportedFamily_contraction {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (h0 : ∀ z ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, r • z ∈ K) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ F : ℝ → ℂ → ℂ, IsSupportedFamily Ω F ∧ (∀ z ∈ K, F 1 z = r • z) ∧
      ∀ z, (F 1 z).im = 0 ↔ z.im = 0 := by
  obtain ⟨ρ, C, hρ, hC, hCΩ, hρK, hρC⟩ := exists_cutoff_of_isCompact hK hΩ hKΩ
  let X : ℂ → ℂ := fun z => -ρ z • z
  have hXC : ∀ z ∉ C, X z = 0 := fun z hz => by simp only [X, hρC z hz, neg_zero, zero_smul]
  have hX : ContDiff ℝ ∞ X := hρ.neg.smul contDiff_id
  have hXc : HasCompactSupport X := HasCompactSupport.intro hC hXC
  obtain ⟨Θ, hΘ, hΘ0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hX hXc
  obtain ⟨k, -, hk, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hX.of_le (by simp)) hXc
  have hs : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr.1.le hr.2)
  have hΘs : IsSupportedFamily Ω Θ := ⟨hΘ, hΘ0, ⟨fun t => Θ (-t),
    hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd), fun t z =>
      ⟨(hadd _ _ _).symm.trans (by rw [neg_add_cancel, hΘ0]),
        (hadd _ _ _).symm.trans (by rw [add_neg_cancel, hΘ0])⟩⟩, C, hC, hCΩ,
    fun t z hz => hfix t z (hXC z hz)⟩
  refine ⟨fun t => Θ (-Real.log r * t),
    hΘs.reparam (contDiff_const.mul contDiff_id) (mul_zero _), fun z hz => ?_, fun z => ?_⟩
  · have h1 := ODE_solution_unique (v := fun _ => X) (a := 0) (b := -Real.log r)
      (f := fun s => Θ s z) (g := fun s => Real.exp (-s) • z)
      (fun _ => hk) (fun s _ => (hd s z).continuousAt.continuousWithinAt)
      (fun s _ => (hd s z).hasDerivWithinAt) (by fun_prop) (fun s hs => ?_) (by simp [hΘ0])
      ⟨hs, le_rfl⟩
    · simpa [Real.exp_log hr.1] using h1
    · have h2 := hρK _ (h0 z hz _
        ⟨(Real.exp_pos (-s)).le, Real.exp_le_one_iff.2 (neg_nonpos.2 hs.1)⟩)
      refine ((hasDerivAt_neg s).exp.smul_const z).hasDerivWithinAt.congr_deriv ?_
      simp only [X, h2, mul_neg, mul_one, neg_smul, one_smul]
  · obtain ⟨c, hc⟩ := hC.exists_bound_of_continuousOn hρ.continuous.continuousOn
    have hb : ∀ w, |ρ w| ≤ c.toNNReal := fun w => by
      by_cases hw : w ∈ C
      · exact (hc w hw).trans (Real.le_coe_toNNReal c)
      · rw [hρC w hw, abs_zero]
        exact NNReal.coe_nonneg _
    have h1 : ∀ t, HasDerivAt (fun t => (Θ t z).im) (-ρ (Θ t z) * (Θ t z).im) t := fun t =>
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t z)).congr_deriv
        (Complex.smul_im (-ρ (Θ t z)) (Θ t z))
    have h2 : ∀ t₀, (Θ t₀ z).im = 0 → ∀ t, (Θ t z).im = 0 := fun t₀ h => by
      refine congrFun (ODE_solution_unique_univ (v := fun t y => -ρ (Θ t z) * y)
        (s := fun _ => univ) (K := c.toNNReal) (g := fun _ => 0) (t₀ := t₀) (fun t => ?_)
        (fun t => ⟨h1 t, mem_univ _⟩)
        (fun t => ⟨by simpa using hasDerivAt_const t (0 : ℝ), mem_univ _⟩) h)
      refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
    have h3 := h2 0
    rw [hΘ0] at h3
    exact ⟨fun h => by simpa [hΘ0] using h2 _ h 0, fun h => h3 h _⟩


/-- **An arc across a convex set**, from `-1` to `1`, is moved to the real axis inside the set. -/
theorem exists_isSupportedFamily_im_eq_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (h0 : (0 : ℂ) ∈ Ω) (hre : ∀ z ∈ Ω, z.im = 0 → z.re ∈ Ioo (-1) 1) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hi : InjOn u (Icc 0 1)) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t ≠ 0)
    (hu0 : u 0 = -1) (hu1 : u 1 = 1) (huΩ : ∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ Ω) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → (u t).im = 0) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily Ω Θ ∧ ∀ z, (Θ 1 z).im = 0 ↔
      z ∈ u '' Icc 0 1 ∨ z.im = 0 ∧ z.re ∉ Ioo (-1) 1 := by
  wlog hδ1 : δ ≤ 1 / 2 generalizing δ
  · exact this (half_pos one_pos) (fun t ht h => hr t ht (h.imp (fun h => by linarith)
      fun h => by linarith)) le_rfl
  have e0 : (u 0).re = -1 := by simp [hu0]
  have e1 : (u 1).re = 1 := by simp [hu1]
  obtain ⟨Ψ, hΨ, hL⟩ := exists_isSupportedFamily_straighten hu hi hd hδ hr (by linarith)
    fun t ht h => by simpa only [e0, e1] using hre _ (huΩ t ht) h
  simp only [e0, e1] at hL
  set L : Set ℂ := {z | z ∈ u '' Icc 0 1 ∨ z.im = 0 ∧ z.re ∉ Ioo (-1) 1}
  -- the family that straightens the line, made small
  obtain ⟨a1, a2, a3, C, hC, -, hid⟩ := id hΨ
  obtain ⟨M, hM, hCM⟩ := hC.isBounded.subset_ball_lt 0 0
  have hΨM : IsSupportedFamily (ball 0 M) Ψ := ⟨a1, a2, a3, C, hC, hCM, hid⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ 0 h0
  obtain ⟨l, hl, hlM⟩ : ∃ l ∈ Ioc (0 : ℝ) 1, l * M ≤ ε :=
    ⟨min 1 (ε / M), ⟨lt_min one_pos (by positivity), min_le_left _ _⟩,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq (div_mul_cancel₀ _ hM.ne')⟩
  have hinj : Injective fun z : ℂ => l • z := smul_right_injective ℂ hl.1.ne'
  obtain ⟨R, hR, hRl⟩ := hΨM.exists_conj isOpen_ball (φ := fun z => l • z)
    (contDiff_const.smul contDiff_id).contDiffOn hinj.injOn fun z _ => by
      rw [show (fun z : ℂ => l • z) = ⇑(l • ContinuousLinearMap.id ℝ ℂ) from rfl,
        ContinuousLinearMap.fderiv]
      exact ⟨hinj, fun w => ⟨l⁻¹ • w, smul_inv_smul₀ hl.1.ne' w⟩⟩
  have hRΩ : (fun z : ℂ => l • z) '' ball 0 M ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    refine hεΩ (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hl.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hl.1).trans_le hlM
  have hRz : ∀ z, R 1 (l • z) = l • Ψ 1 z := fun z => by
    by_cases hz : z ∈ ball 0 M
    · exact hRl 1 z hz
    · rw [hΨM.eq_of_notMem 1 hz]
      exact hR.eq_of_notMem 1 fun h => hz (hinj.mem_set_image.1 h)
  -- the contraction
  let K : Set ℂ := (fun p : ℝ × ℝ => p.1 • u p.2) '' (Icc 0 1 ×ˢ Icc δ (1 - δ))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
    (continuous_fst.smul (hu.continuous.comp continuous_snd))
  obtain ⟨F, hF, hFK, hFi⟩ := exists_isSupportedFamily_contraction hΩ hK (by
    rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    exact hc.smul_mem_of_zero_mem h0 (huΩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hr) (by
    rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩ s hs
    exact ⟨(s * r, t), ⟨⟨mul_nonneg hs.1 hr.1, mul_le_one₀ hs.2 hr.1 hr.2⟩, ht⟩, mul_smul _ _ _⟩) hl
  have hKL : ∀ z ∉ K, z ∈ L ↔ z.im = 0 := fun z hz => by
    constructor
    · rintro (⟨t, ht, rfl⟩ | h)
      · refine hr t ht ?_
        by_contra! h
        exact hz ⟨(1, t), ⟨⟨zero_le_one, le_rfl⟩, h.1.le, h.2.le⟩, one_smul ℝ _⟩
      · exact h.1
    · intro h
      by_contra hzL
      simp only [L, mem_ofPred_eq, not_or, not_and, not_not] at hzL
      have hzI := hzL.2 h
      have hre' : Continuous fun t => (u t).re := Complex.continuous_re.comp hu.continuous
      have h1 : (u δ).re < z.re := by
        by_contra! hle
        obtain ⟨t, ht, he⟩ := intermediate_value_Icc hδ.le hre'.continuousOn
          ⟨e0.trans_le hzI.1.le, hle⟩
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
        exact hzL.1 ⟨t, ht', Complex.ext he (by rw [hr t ht' (Or.inl ht.2), h])⟩
      have h2 : z.re < (u (1 - δ)).re := by
        by_contra! hle
        obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show 1 - δ ≤ 1 by linarith)
          hre'.continuousOn ⟨hle, hzI.2.le.trans_eq e1.symm⟩
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
        exact hzL.1 ⟨t, ht', Complex.ext he (by rw [hr t ht' (Or.inr ht.1), h])⟩
      have key : ∀ t ∈ Icc δ (1 - δ), (t ≤ δ ∨ 1 - δ ≤ t) → ∀ r ∈ Icc (0 : ℝ) 1,
          z.re ≠ r * (u t).re := fun t ht h3 r hr' he => hz ⟨(r, t), ⟨hr', ht⟩, Complex.ext
        (by simp [he]) (by simp [h, hr t ⟨by linarith [ht.1], by linarith [ht.2]⟩ h3])⟩
      rcases le_or_gt 0 z.re with h3 | h3
      · have h4 : 0 < (u (1 - δ)).re := h3.trans_lt h2
        exact key (1 - δ) ⟨by linarith, le_rfl⟩ (Or.inr le_rfl) (z.re / (u (1 - δ)).re)
          ⟨div_nonneg h3 h4.le, (div_le_one h4).2 h2.le⟩ (div_mul_cancel₀ _ h4.ne').symm
      · have h4 : (u δ).re < 0 := h1.trans h3
        exact key δ ⟨le_rfl, by linarith⟩ (Or.inl le_rfl) (z.re / (u δ).re)
          ⟨div_nonneg_of_nonpos h3.le h4.le, (div_le_one_of_neg h4).2 h1.le⟩
          (div_mul_cancel₀ _ h4.ne).symm
  refine ⟨fun t z => R t (F t z), (hR.mono hRΩ).comp hF, fun z => ?_⟩
  have h1 : F 1 z = l • (l⁻¹ • F 1 z) := (smul_inv_smul₀ hl.1.ne' _).symm
  have h2 : (R 1 (F 1 z)).im = 0 ↔ l⁻¹ • F 1 z ∈ L := by
    rw [h1, hRz, Complex.smul_im, smul_eq_mul, mul_eq_zero_iff_left hl.1.ne', hL,
      smul_inv_smul₀ hl.1.ne']
    rfl
  refine h2.trans (Iff.trans ?_ (Iff.rfl : z ∈ L ↔ _))
  by_cases hz : z ∈ K
  · rw [hFK z hz, inv_smul_smul₀ hl.1.ne']
  · rw [hKL z hz, hKL _ fun h => hz ?_, Complex.smul_im, smul_eq_mul,
      mul_eq_zero_iff_left (inv_ne_zero hl.1.ne'), hFi]
    have h3 := hFK _ h
    rw [← h1] at h3
    rwa [(hF.bijective 1).1 h3] at h


/-- A moved curve is regular where the curve is. -/
theorem deriv_comp_ne_zero {O : Set ℂ} {Ψ : ℝ → ℂ → ℂ} (hΨ : IsSupportedFamily O Ψ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) {t : ℝ} (ht : deriv u t ≠ 0) : deriv (Ψ 1 ∘ u) t ≠ 0 := by
  have h := ((hΨ.contDiff 1).differentiable (by simp) (u t)).hasFDerivAt.comp_hasDerivAt t
    (hu.differentiable (by simp) t).hasDerivAt
  rw [h.deriv]
  exact fun h => ht ((hΨ.bijective_fderiv 1 (u t)).1 (h.trans (map_zero _).symm))

/-- The set `A` is a smooth arc from `a` to `b`, without these points, that lies in `Ω` and runs
along the segment near its ends. -/
def IsArcAcross (Ω : Set ℂ) (a b : ℂ) (A : Set ℂ) : Prop :=
  ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ InjOn u (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, deriv u t ≠ 0) ∧
    u 0 = a ∧ u 1 = b ∧ (∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ Ω) ∧ u '' Ioo 0 1 = A ∧
      ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → u t ∈ segment ℝ a b

namespace IsArcAcross

variable {Ω A : Set ℂ} {a b : ℂ}

/-- The end points are different. -/
theorem ne (h : IsArcAcross Ω a b A) : a ≠ b := by
  obtain ⟨u, -, hi, -, rfl, rfl, -⟩ := h
  exact fun h => zero_ne_one (hi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)

/-- The line through the end points of an arc across a convex set meets the set in the segment. -/
theorem lineMap_preimage (h : IsArcAcross Ω a b A) (hc : Convex ℝ Ω) (ha : a ∉ Ω) (hb : b ∉ Ω) :
    AffineMap.lineMap a b ⁻¹' Ω = Ioo (0 : ℝ) 1 := by
  have hab := sub_ne_zero.2 h.ne.symm
  have hT := (hc.affine_preimage (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] ℂ)).ordConnected
  set T : Set ℝ := AffineMap.lineMap a b ⁻¹' Ω
  have hT0 : (0 : ℝ) ∉ T := fun h => ha (by simpa [T] using h)
  have hT1 : (1 : ℝ) ∉ T := fun h => hb (by simpa [T] using h)
  obtain ⟨u, hu, -, -, h0, h1, huΩ, -, δ, hδ, hs⟩ := h
  let r : ℝ → ℝ := fun t => ((u t - a) / (b - a)).re
  have hr : Continuous r :=
    Complex.continuous_re.comp ((hu.continuous.sub continuous_const).div_const _)
  have hrT : ∀ t ∈ Ioo (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → r t ∈ T := fun t ht h => by
    have h2 := hs t (Ioo_subset_Icc_self ht) h
    rw [segment_eq_image_lineMap] at h2
    obtain ⟨θ, -, hθ⟩ := h2
    have h3 : r t = θ := by
      simp only [r, ← hθ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        Complex.real_smul, mul_div_cancel_right₀ _ hab, Complex.ofReal_re]
    show AffineMap.lineMap a b (r t) ∈ Ω
    rw [h3, hθ]
    exact huΩ t ht
  have hlow : ∀ θ > (0 : ℝ), ∃ x ∈ T, x < θ := fun θ hθ => by
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), r t < θ :=
      (hr.tendsto' 0 0 (by simp [r, h0])).eventually_lt_const hθ |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, ht'⟩ := (h2.and (Ioo_mem_nhdsGT (lt_min hδ one_pos))).exists
    exact ⟨r t, hrT t ⟨ht'.1, ht'.2.trans_le (min_le_right _ _)⟩
      (Or.inl (ht'.2.le.trans (min_le_left _ _))), ht⟩
  have hhigh : ∀ θ < (1 : ℝ), ∃ x ∈ T, θ < x := fun θ hθ => by
    have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), θ < r t :=
      (hr.tendsto' 1 1 (by simp [r, h1, hab])).eventually_const_lt hθ
        |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, ht'⟩ := (h2.and (Ioo_mem_nhdsLT (max_lt (sub_lt_self 1 hδ) one_pos))).exists
    exact ⟨r t, hrT t ⟨(le_max_right _ _).trans_lt ht'.1, ht'.2⟩
      (Or.inr ((le_max_left _ _).trans ht'.1.le)), ht⟩
  refine Subset.antisymm (fun θ hθ => ⟨?_, ?_⟩) fun θ hθ => ?_
  · by_contra! h
    obtain ⟨x, hx, hx0⟩ := hhigh 0 one_pos
    exact hT0 (hT.out hθ hx ⟨h, hx0.le⟩)
  · by_contra! h
    obtain ⟨x, hx, hx1⟩ := hlow 1 one_pos
    exact hT1 (hT.out hx hθ ⟨hx1.le, h⟩)
  · obtain ⟨x, hx, hxθ⟩ := hlow θ hθ.1
    obtain ⟨y, hy, hyθ⟩ := hhigh θ hθ.2
    exact hT.out hx hy ⟨hxθ.le, hyθ.le⟩

/-- The segment between the end points of an arc across a convex set lies in the set. -/
theorem openSegment_subset (h : IsArcAcross Ω a b A) (hc : Convex ℝ Ω) (ha : a ∉ Ω) (hb : b ∉ Ω) :
    openSegment ℝ a b ⊆ Ω := by
  rw [openSegment_eq_image_lineMap, ← h.lineMap_preimage hc ha hb]
  exact image_preimage_subset _ _

/-- **One arc** across a convex set is moved to the segment inside the set. -/
theorem exists_isSupportedFamily (h : IsArcAcross Ω a b A) (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (ha : a ∉ Ω) (hb : b ∉ Ω) :
    ∃ Ψ : ℝ → ℂ → ℂ, IsSupportedFamily Ω Ψ ∧ Ψ 1 '' A = openSegment ℝ a b := by
  have hab := sub_ne_zero.2 h.ne.symm
  have hline : ∀ θ : ℝ, AffineMap.lineMap a b θ ∈ Ω ↔ θ ∈ Ioo (0 : ℝ) 1 := fun θ => by
    rw [← h.lineMap_preimage hc ha hb]
    rfl
  obtain ⟨u, hu, hi, hd, h0, h1, huΩ, rfl, δ, hδ, hs⟩ := h
  -- the segment becomes the interval between `-1` and `1`
  let φ : ℂ → ℂ := fun z => a + (z + 1) / 2 * (b - a)
  let ψ : ℂ → ℂ := fun z => 2 * ((z - a) / (b - a)) - 1
  have hφψ : ∀ z, φ (ψ z) = z := fun z => by
    simp only [φ, ψ]
    field_simp
    ring
  have hψφ : ∀ z, ψ (φ z) = z := fun z => by
    simp only [φ, ψ]
    field_simp
    ring
  have hφr : ∀ x : ℝ, φ x = AffineMap.lineMap a b ((x + 1) / 2) := fun x => by
    simp only [φ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    push_cast
    ring
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.add (((contDiff_id.add contDiff_const).div_const _).mul contDiff_const)
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)).sub contDiff_const
  have hφd : ∀ z, Bijective (fderiv ℝ φ z) := fun z => by
    have h2 : HasDerivAt φ ((b - a) / 2) z :=
      ((((hasDerivAt_id z).add_const 1).div_const 2).mul_const (b - a)).const_add a
        |>.congr_deriv (by ring)
    have h3 : (b - a) / 2 ≠ 0 := div_ne_zero hab two_ne_zero
    rw [h2.complexToReal_fderiv.fderiv]
    exact ⟨fun v w h => mul_left_cancel₀ h3 h, fun w => ⟨w / ((b - a) / 2), mul_div_cancel₀ w h3⟩⟩
  have hψd : ∀ t ∈ Icc (0 : ℝ) 1, deriv (ψ ∘ u) t ≠ 0 := fun t ht => by
    have h2 := (((((hu.differentiable (by simp) t).hasDerivAt).sub_const a).div_const
      (b - a)).const_mul 2).sub_const 1
    rw [show ψ ∘ u = fun t => 2 * ((u t - a) / (b - a)) - 1 from rfl, h2.deriv]
    exact mul_ne_zero two_ne_zero (div_ne_zero (hd t ht) hab)
  have hre : ∀ z ∈ φ ⁻¹' Ω, z.im = 0 → z.re ∈ Ioo (-1) 1 := fun z hz h => by
    rw [mem_preimage, show z = (z.re : ℂ) from Complex.ext rfl h, hφr, hline] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hc' : Convex ℝ (φ ⁻¹' Ω) := fun x hx y hy s t hs ht hst => by
    have h2 : φ (s • x + t • y) = s • φ x + t • φ y := by
      obtain rfl : t = 1 - s := by linarith
      simp only [φ, Complex.real_smul]
      push_cast
      ring
    rw [mem_preimage, h2]
    exact hc hx hy hs ht hst
  have hψu : ∀ t, φ ((ψ ∘ u) t) = u t := fun t => hφψ _
  obtain ⟨Θ, hΘ, hz⟩ := exists_isSupportedFamily_im_eq_zero (hΩ.preimage hφ.continuous) hc'
    (by
      rw [mem_preimage, ← Complex.ofReal_zero, hφr, hline]
      norm_num) hre (hψ.comp hu)
    (fun s hs t ht h => hi hs ht (by rw [← hψu s, ← hψu t, h])) hψd
    (by simp [ψ, h0]) (by simp only [comp_apply, ψ, h1, div_self hab]; norm_num)
    (fun t ht => by rw [mem_preimage, hψu]; exact huΩ t ht) hδ fun t ht h => by
      have h2 := hs t ht h
      rw [segment_eq_image_lineMap] at h2
      obtain ⟨θ, -, hθ⟩ := h2
      have h3 : (ψ ∘ u) t = ((2 * θ - 1 : ℝ) : ℂ) := by
        rw [← hψφ ((2 * θ - 1 : ℝ) : ℂ), hφr, comp_apply, ← hθ]
        congr 2
        ring
      rw [h3, Complex.ofReal_im]
  obtain ⟨R, hR, hRφ⟩ := hΘ.exists_conj (hΩ.preimage hφ.continuous) hφ.contDiffOn
    (LeftInverse.injective hψφ).injOn fun z _ => hφd z
  rw [image_preimage_eq _ (RightInverse.surjective hφψ)] at hR
  have hRu : ∀ t ∈ Ioo (0 : ℝ) 1, R 1 (u t) = φ (Θ 1 ((ψ ∘ u) t)) := fun t ht => by
    rw [← hRφ 1 _ (by rw [mem_preimage, hψu]; exact huΩ t ht), hψu]
  refine ⟨R, hR, ?_⟩
  rw [openSegment_eq_image_lineMap]
  ext x
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h2 : (Θ 1 ((ψ ∘ u) t)).im = 0 := (hz _).2 (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    have h3 : R 1 (u t) ∈ Ω := hR.mapsTo 1 (huΩ t ht)
    rw [hRu t ht, show Θ 1 ((ψ ∘ u) t) = ((Θ 1 ((ψ ∘ u) t)).re : ℂ) from Complex.ext rfl h2,
      hφr] at h3 ⊢
    exact ⟨_, (hline _).1 h3, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    have h2 : φ ((2 * θ - 1 : ℝ) : ℂ) = AffineMap.lineMap a b θ := by
      rw [hφr]
      congr 1
      ring
    obtain ⟨w, hw⟩ := (hΘ.bijective 1).2 ((2 * θ - 1 : ℝ) : ℂ)
    have hwΩ : w ∈ φ ⁻¹' Ω := by
      rw [← hΘ.mem_iff 1, hw, mem_preimage, h2, hline]
      exact hθ
    rcases (hz w).1 (by rw [hw, Complex.ofReal_im]) with ⟨t, ht, rfl⟩ | h
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := by
        rw [mem_preimage, hψu] at hwΩ
        refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
        · rintro rfl
          exact ha (h0 ▸ hwΩ)
        · rintro rfl
          exact hb (h1 ▸ hwΩ)
      exact ⟨u t, ⟨t, ht', rfl⟩, by rw [hRu t ht', hw, h2]⟩
    · exact absurd (hre w hwΩ h.1) h.2

/-- An arc lies across every set that contains it. -/
theorem of_subset (h : IsArcAcross Ω a b A) {O : Set ℂ} (hA : A ⊆ O) : IsArcAcross O a b A := by
  obtain ⟨u, hu, hi, hd, h0, h1, -, rfl, hs⟩ := h
  exact ⟨u, hu, hi, hd, h0, h1, fun t ht => hA ⟨t, ht, rfl⟩, rfl, hs⟩

/-- An arc is connected. -/
theorem isPreconnected (h : IsArcAcross Ω a b A) : IsPreconnected A := by
  obtain ⟨u, hu, -, -, -, -, -, rfl, -⟩ := h
  exact isPreconnected_Ioo.image u hu.continuous.continuousOn

/-- An arc lies in its set. -/
theorem subset (h : IsArcAcross Ω a b A) : A ⊆ Ω := by
  obtain ⟨u, -, -, -, -, -, hΩ, rfl, -⟩ := h
  rintro _ ⟨t, ht, rfl⟩
  exact hΩ t ht

/-- An arc moved inside its set is an arc with the same ends. -/
theorem image (h : IsArcAcross Ω a b A) (ha : a ∉ Ω) (hb : b ∉ Ω) {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsSupportedFamily Ω Ψ) : IsArcAcross Ω a b (Ψ 1 '' A) := by
  obtain ⟨u, hu, hi, hd, h0, h1, huΩ, rfl, δ, hδ, hs⟩ := h
  obtain ⟨-, -, -, C, hC, hCΩ, hid⟩ := id hΨ
  have hC' := hC.isClosed.isOpen_compl.preimage hu.continuous
  obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hC' 0 fun h => ha (h0 ▸ hCΩ h)
  obtain ⟨ε', hε', hεC'⟩ := Metric.isOpen_iff.1 hC' 1 fun h => hb (h1 ▸ hCΩ h)
  refine ⟨Ψ 1 ∘ u, (hΨ.contDiff 1).comp hu, (hΨ.bijective 1).1.comp_injOn hi, fun t ht => ?_,
    by rw [comp_apply, h0, hΨ.eq_of_notMem 1 ha], by rw [comp_apply, h1, hΨ.eq_of_notMem 1 hb],
    fun t ht => hΨ.mapsTo 1 (huΩ t ht), image_comp _ _ _, min δ (min ε ε' / 2),
    lt_min hδ (half_pos (lt_min hε hε')), fun t ht h => ?_⟩
  · exact deriv_comp_ne_zero hΨ hu (hd t ht)
  · have h2 := min_le_left δ (min ε ε' / 2)
    have h3 := min_le_right δ (min ε ε' / 2)
    have h4 := min_le_left ε ε'
    have h5 := min_le_right ε ε'
    have h6 := lt_min hε hε'
    rw [comp_apply, hid 1]
    · exact hs t ht (h.imp (fun h => by linarith) fun h => by linarith)
    · rcases h with h | h
      · exact hεC (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
      · exact hεC' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])

end IsArcAcross

/-- **Disjoint arcs** across a convex set are moved to the segments inside the set. -/
theorem exists_isSupportedFamily_openSegment {ι : Type*} (s : Finset ι) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {a b : ι → ℂ} {A : ι → Set ℂ} (ha : ∀ i ∈ s, a i ∉ Ω)
    (hb : ∀ i ∈ s, b i ∉ Ω) (hA : ∀ i ∈ s, IsArcAcross Ω (a i) (b i) (A i))
    (hd : (s : Set ι).PairwiseDisjoint A) :
    ∃ Ψ : ℝ → ℂ → ℂ, IsSupportedFamily Ω Ψ ∧ ∀ i ∈ s, Ψ 1 '' A i = openSegment ℝ (a i) (b i) := by
  classical
  induction s using Finset.strongInduction generalizing Ω A with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact ⟨_, .refl _, by simp⟩
    obtain ⟨Ψ, hΨ, hΨA⟩ := (hA i₀ hi₀).exists_isSupportedFamily hΩ hc (ha i₀ hi₀) (hb i₀ hi₀)
    have hA' := fun i hi => (hA i hi).image (ha i hi) (hb i hi) hΨ
    -- the two sides of the segment
    let f : ℂ → ℝ := fun z => (z / (b i₀ - a i₀)).im
    have hf : IsLinearMap ℝ f := ⟨fun x y => by simp [f, add_div], fun r x => by
      simp [f, mul_div_assoc]⟩
    have hfc : Continuous f := Complex.continuous_im.comp (continuous_id.div_const _)
    have hline : ∀ z ∈ Ω, f z = f (a i₀) → z ∈ openSegment ℝ (a i₀) (b i₀) := fun z hz h => by
      have hab := sub_ne_zero.2 (hA i₀ hi₀).ne.symm
      have h1 : z = AffineMap.lineMap (a i₀) (b i₀) ((z - a i₀) / (b i₀ - a i₀)).re := by
        have h2 : ((((z - a i₀) / (b i₀ - a i₀)).re : ℝ) : ℂ) = (z - a i₀) / (b i₀ - a i₀) :=
          Complex.ext rfl (by
            rw [Complex.ofReal_im, sub_div, Complex.sub_im]
            exact (sub_eq_zero.2 h).symm)
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, h2,
          div_mul_cancel₀ _ hab, sub_add_cancel]
      rw [h1] at hz ⊢
      rw [openSegment_eq_image_lineMap]
      exact ⟨_, ((hA i₀ hi₀).lineMap_preimage hc (ha i₀ hi₀) (hb i₀ hi₀)).subset hz, rfl⟩
    have hS : ∀ z ∈ openSegment ℝ (a i₀) (b i₀), f z = f (a i₀) := fun z hz => by
      rw [openSegment_eq_image_lineMap] at hz
      obtain ⟨θ, -, rfl⟩ := hz
      have hab := sub_ne_zero.2 (hA i₀ hi₀).ne.symm
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hf.map_add, hf.map_smul]
      simp [f, hab]
    -- the arcs on one side, moved there
    have side : ∀ P : Set ℂ, IsOpen P → Convex ℝ P → ∃ Φ : ℝ → ℂ → ℂ, IsSupportedFamily (Ω ∩ P) Φ ∧
        ∀ i ∈ s.erase i₀, Ψ 1 '' A i ⊆ P → Φ 1 '' (Ψ 1 '' A i) = openSegment ℝ (a i) (b i) ∧
          openSegment ℝ (a i) (b i) ⊆ P := fun P hP hPc => by
      have hs : ∀ {i}, i ∈ (s.erase i₀).filter (fun i => Ψ 1 '' A i ⊆ P) → i ∈ s := fun hi =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hi)
      have hA'' : ∀ i ∈ (s.erase i₀).filter (fun i => Ψ 1 '' A i ⊆ P),
          IsArcAcross (Ω ∩ P) (a i) (b i) (Ψ 1 '' A i) := fun i hi =>
        (hA' i (hs hi)).of_subset (subset_inter (hA' i (hs hi)).subset (Finset.mem_filter.1 hi).2)
      obtain ⟨Φ, hΦ, hΦA⟩ := ih ((s.erase i₀).filter fun i => Ψ 1 '' A i ⊆ P)
        ((Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hi₀)) (hΩ.inter hP)
        (hc.inter hPc) (fun i hi h => ha i (hs hi) h.1) (fun i hi h => hb i (hs hi) h.1) hA''
        fun i hi j hj hne => (disjoint_image_iff (hΨ.bijective 1).1).2 (hd (hs hi) (hs hj) hne)
      refine ⟨Φ, hΦ, fun i hi h => ?_⟩
      have hi' : i ∈ (s.erase i₀).filter fun i => Ψ 1 '' A i ⊆ P := Finset.mem_filter.2 ⟨hi, h⟩
      exact ⟨hΦA i hi', ((hA'' i hi').openSegment_subset (hc.inter hPc)
        (fun h => ha i (hs hi') h.1) fun h => hb i (hs hi') h.1).trans inter_subset_right⟩
    obtain ⟨Φ, hΦ, hΦA⟩ := side {z | f z < f (a i₀)} (isOpen_lt hfc continuous_const)
      (convex_halfSpace_lt hf _)
    obtain ⟨Φ', hΦ', hΦA'⟩ := side {z | f (a i₀) < f z} (isOpen_lt continuous_const hfc)
      (convex_halfSpace_gt hf _)
    refine ⟨fun t z => Φ' t (Φ t (Ψ t z)), (hΦ'.mono inter_subset_left).comp
      ((hΦ.mono inter_subset_left).comp hΨ), fun i hi => ?_⟩
    have e : (fun z => Φ' 1 (Φ 1 (Ψ 1 z))) '' A i = Φ' 1 '' (Φ 1 '' (Ψ 1 '' A i)) := by
      simp only [image_image]
    have hfix : ∀ {X : Set ℂ}, (∀ z ∈ X, f (a i₀) ≤ f z) → Φ 1 '' X = X := fun {X} h =>
      (image_congr fun z hz => hΦ.eq_of_notMem 1 fun h' => (h z hz).not_gt h'.2).trans (image_id' X)
    have hfix' : ∀ {X : Set ℂ}, (∀ z ∈ X, f z ≤ f (a i₀)) → Φ' 1 '' X = X := fun {X} h =>
      (image_congr fun z hz => hΦ'.eq_of_notMem 1 fun h' => (h z hz).not_gt h'.2).trans
        (image_id' X)
    show (fun z => Φ' 1 (Φ 1 (Ψ 1 z))) '' A i = _
    rw [e]
    rcases eq_or_ne i i₀ with rfl | hne
    · rw [hΨA, hfix fun z hz => (hS z hz).ge, hfix' fun z hz => (hS z hz).le]
    have hi' := Finset.mem_erase.2 ⟨hne, hi⟩
    have hoff : Ψ 1 '' A i ⊆ {z | f z < f (a i₀)} ∪ {z | f (a i₀) < f z} := fun z hz =>
      lt_or_gt_of_ne fun h => disjoint_left.1
        ((disjoint_image_iff (hΨ.bijective 1).1).2 (hd hi hi₀ hne)) hz
        (hΨA.symm.subset (hline z ((hA' i hi).subset hz) h))
    rcases (hA' i hi).isPreconnected.subset_or_subset (isOpen_lt hfc continuous_const)
      (isOpen_lt continuous_const hfc) (disjoint_left.2 fun z (h : f z < _) h' => h.asymm h') hoff
      with h | h
    · rw [(hΦA i hi' h).1, hfix' fun z hz => ((hΦA i hi' h).2 hz).le]
    · rw [hfix fun z hz => (h hz).le, (hΦA' i hi' h).1]

end RefinedNotions.EmbeddedLocal
