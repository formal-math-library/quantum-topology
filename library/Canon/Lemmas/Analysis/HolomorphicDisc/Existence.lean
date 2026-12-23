/-
Holomorphic discs with a given point and a given tangent vector.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.FixedPoint
import Canon.Lemmas.Analysis.HolomorphicDisc.Solution

/-!
# Holomorphic discs

For an almost complex structure `J` near the origin of a complex vector space that is standard at
the origin, there are small holomorphic discs with a given point and a given tangent vector, which
depend smoothly on the point, the vector and a periodic parameter of `J`.

## Main results

* `HolomorphicDisc.exists_family`: the solutions of the equation of small discs.
* `HolomorphicDisc.exists_periodic_holomorphicDiscs`: holomorphic discs with a given point and a
  given tangent vector.
-/

open MeasureTheory Set Metric ContinuousLinearMap Complex
open scoped ENNReal Topology ContDiff

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

universe u

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] {J : ℝ × W → W →L[ℝ] W} {r : ℝ}

/-- Small discs are a smooth family; for the scale zero they are affine. -/
theorem exists_family (hr : 0 < r) (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 r))
    (hJp : ∀ θ w, J (θ + 1, w) = J (θ, w)) (h0 : ∀ θ u, J (θ, 0) u = I • u) :
    ∃ ε > 0, ∃ U : ℝ × Param W → W, ContDiffOn ℝ ∞ U (univ ×ˢ ball 0 ε) ∧
      (∀ θ q, U (θ + 1, q) = U (θ, q)) ∧
      (∀ θ ρ t, ‖((ρ, t, 0, 0) : Param W)‖ < ε → U (θ, ρ, t, 0, 0) = 0) ∧
      (∀ θ t p v, ‖((0, t, p, v) : Param W)‖ < ε → U (θ, 0, t, p, v) = p + t • v) ∧
      ∀ θ ρ t p v, ‖((ρ, t, p, v) : Param W)‖ < ε → ‖ρ • U (θ, ρ, t, p, v)‖ < r ∧
        fderiv ℝ (fun t => U (θ, ρ, t, p, v)) t I =
          J (θ, ρ • U (θ, ρ, t, p, v)) (fderiv ℝ (fun t => U (θ, ρ, t, p, v)) t 1) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  set s := min 1 (r / 7) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsr : 7 * s ≤ r := by linarith [min_le_right 1 (r / 7)]
  have hJs : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 (7 * s)) :=
    hJ.mono (prod_mono le_rfl (ball_subset_ball hsr))
  obtain ⟨ε₁, hε₁, hb, hΦ, hΦ0⟩ := exists_contDiffOn_discMap hs0 hs1 hJs h0
  obtain ⟨ε₂, hε₂, e21, ε₃, hε₃, e32, φ, hφ, hφp, hφe⟩ := exists_periodic_fixedPoint hε₁ hΦ
    (fun θ x => by simp only [hJp]) (fun θ => (hΦ0 θ).1) fun θ => (hΦ0 θ).2
  set ε := min ε₃ (1 / 2) with hε
  have e3 : ε ≤ ε₃ := min_le_left _ _
  have e4 : ε ≤ 1 / 2 := min_le_right _ _
  have hε0 : 0 < ε := lt_min hε₃ (by norm_num)
  have hg := isSmoothFibreFamily_coefficient_left hs1 hJs
  have harg : ∀ (q : Param W) (f : Lp W 4 (volume : Measure ℂ)), ‖q‖ < ε → ‖f‖ < ε₂ →
      ‖argument W (q, f)‖ < s := fun q f hq hf => hb _ (by
    rw [Prod.norm_mk]
    exact max_lt (by linarith) (hf.trans_le e21))
  -- the solutions for other times are translates
  have htr : ∀ θ ρ t p v, ‖((ρ, t, p, v) : Param W)‖ < ε →
      φ (θ, ρ, t, p, v) = translate t (φ (θ, ρ, 0, p, v)) := fun θ ρ t p v hq => by
    have hq0 : ‖((ρ, 0, p, v) : Param W)‖ < ε := by
      simp only [Prod.norm_mk, max_lt_iff, norm_zero] at hq ⊢
      exact ⟨hq.1, hε0, hq.2.2⟩
    have ht : ‖t‖ ≤ 1 := by
      simp only [Prod.norm_mk, max_lt_iff] at hq
      linarith [hq.2.1]
    obtain ⟨hn, he, -⟩ := hφe θ _ (hq0.trans_le e3)
    have hn' : ‖translate t (φ (θ, ρ, 0, p, v))‖ < ε₂ := by rwa [LinearIsometry.norm_map]
    exact (hφe θ _ (hq.trans_le e3)).2.2 _ hn'
      (discMap_translate (hg θ) ht (harg _ _ hq0 hn) (harg _ _ hq hn') he)
  have hz : ∀ θ ρ t p v, ‖((ρ, t, p, v) : Param W)‖ < ε → (ρ = 0 ∨ v = 0) →
      φ (θ, ρ, t, p, v) = 0 := fun θ ρ t p v hq h => by
    refine (hφe θ _ (hq.trans_le e3)).2.2 _ (by rwa [norm_zero]) (Lp.ext ?_)
    filter_upwards [coeFn_discMap (hg θ) (harg _ 0 hq (by rwa [norm_zero])),
      Lp.coeFn_zero W 4 (volume : Measure ℂ)] with z h1 h2
    rw [h1, h2]
    rcases h with rfl | rfl
    · rw [coefficient_eq_zero (h0 θ) rfl]
      rfl
    · simp only [map_zero, h2, indicator_zero, Pi.zero_apply, add_zero]
  have hUs : ContDiffOn ℝ ∞ (fun q : ℝ × Param W =>
      q.2.2.2.1 + q.2.2.1 • q.2.2.2.2 + potential (φ q) 0) (univ ×ˢ ball 0 ε) := by
    refine ContDiffOn.add (ContDiff.contDiffOn (by fun_prop)) ?_
    exact (BoundedContinuousFunction.evalCLM ℝ (0 : ℂ) ∘L potential).contDiff.comp_contDiffOn
      (hφ.mono (prod_mono le_rfl (ball_subset_ball e3)))
  refine ⟨ε, hε0, fun q => q.2.2.2.1 + q.2.2.1 • q.2.2.2.2 + potential (φ q) 0, hUs,
    fun θ q => by simp only [hφp], fun θ ρ t hq => ?_, fun θ t p v hq => ?_,
    fun θ ρ t₀ p v hq => ?_⟩
  · simp [hz θ ρ t 0 0 hq (Or.inr rfl)]
  · simp [hz θ 0 t p v hq (Or.inl rfl)]
  -- the bound for the values
  have hbd : ∀ t, ‖((ρ, t, p, v) : Param W)‖ < ε →
      ‖ρ • (p + t • v + potential (φ (θ, ρ, t, p, v)) 0)‖ < 7 * s := fun t hq => by
    have h := (BoundedContinuousFunction.norm_coe_le_norm _ 0).trans_lt
      (harg _ _ hq (hφe θ _ (hq.trans_le e3)).1)
    rw [argument_apply] at h
    simp only [Prod.norm_mk, max_lt_iff] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    have h6 : ‖t • v‖ ≤ s := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h2.le.trans hs1)).trans h4.le
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (h1.le.trans hs1)).trans_lt ?_
    exact norm_add₃_le.trans_lt (by linarith)
  refine ⟨(hbd t₀ hq).trans_le hsr, ?_⟩
  have hqt : ∀ t ∈ ball (0 : ℂ) ε, ‖((ρ, t, p, v) : Param W)‖ < ε := fun t ht => by
    simp only [Prod.norm_mk, max_lt_iff] at hq ⊢
    exact ⟨hq.1, mem_ball_zero_iff.1 ht, hq.2.2⟩
  have hq0 := hqt 0 (mem_ball_self hε0)
  have hc : ContDiff ℝ ∞ fun t : ℂ => (θ, ((ρ, t, p, v) : Param W)) := by fun_prop
  have hφt : ContDiffOn ℝ ∞ (fun t => φ (θ, ρ, t, p, v)) (ball 0 ε) :=
    hφ.comp hc.contDiffOn fun t ht =>
      ⟨mem_univ _, mem_ball_zero_iff.2 ((hqt t ht).trans_le e3)⟩
  have hus : ContinuousOn (fun t => p + t • v + potential (φ (θ, ρ, t, p, v)) 0) (ball 0 ε) :=
    hUs.continuousOn.comp hc.continuous.continuousOn fun t ht =>
      ⟨mem_univ _, mem_ball_zero_iff.2 (hqt t ht)⟩
  refine fderiv_I_of_translate (φ := fun t => φ (θ, ρ, t, p, v)) (hg θ) e4 hφt
    (harg _ _ hq0 (hφe θ _ (hq0.trans_le e3)).1) (hφe θ _ (hq0.trans_le e3)).2.1
    (fun t ht => htr θ ρ t p v (hqt t ht)) ?_ (mem_ball_zero_iff.2 ?_)
  · exact hJs.continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.smul hus))
      fun t ht => ⟨mem_univ _, mem_ball_zero_iff.2 (hbd t (hqt t ht))⟩
  · simp only [Prod.norm_mk, max_lt_iff] at hq
    exact hq.2.1

/-- **Holomorphic discs** with a given point near the origin and a given small tangent vector, for
an almost complex structure that depends on a periodic parameter. -/
theorem exists_periodic_holomorphicDiscs (hr : 0 < r) (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ball 0 r))
    (hJp : ∀ θ w, J (θ + 1, w) = J (θ, w)) (h0 : ∀ θ u, J (θ, 0) u = I • u) :
    ∃ ε > 0, ∃ G : ℝ × ℂ × W × W → W, ContDiffOn ℝ ∞ G (univ ×ˢ ball 0 ε) ∧
      (∀ θ q, G (θ + 1, q) = G (θ, q)) ∧ MapsTo G (univ ×ˢ ball 0 ε) (ball 0 r) ∧
      ∀ θ z y, ‖(z, y)‖ < ε → G (θ, 0, y) = y.1 ∧ fderiv ℝ (fun z => G (θ, z, y)) 0 1 = y.2 ∧
        fderiv ℝ (fun z => G (θ, z, y)) z I =
          J (θ, G (θ, z, y)) (fderiv ℝ (fun z => G (θ, z, y)) z 1) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨ε, hε, U, hU, hUp, hUz, hU0, hUJ⟩ := exists_family hr hJ hJp h0
  have hUc : ∀ θ (q : Param W), ‖q‖ < ε → ContDiffAt ℝ ∞ U (θ, q) := fun θ q hq =>
    hU.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩)
  have hdt : ∀ θ (q : Param W), ‖q‖ < ε → ∀ a,
      fderiv ℝ (fun t => U (θ, q.1, t, q.2.2)) q.2.1 a = fderiv ℝ U (θ, q) (0, 0, a, 0) := by
    intro θ q hq a
    have h1 : HasFDerivAt (fun t : ℂ => (θ, q.1, t, q.2.2))
        ((0 : ℂ →L[ℝ] ℝ).prod ((0 : ℂ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℂ).prod
          (0 : ℂ →L[ℝ] W × W)))) q.2.1 :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))
    have h2 : HasFDerivAt U (fderiv ℝ U (θ, q)) (θ, q.1, q.2.1, q.2.2) :=
      ((hUc θ q hq).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun
      (HasFDerivAt.comp (f := fun t : ℂ => (θ, q.1, t, q.2.2)) q.2.1 h2 h1).fderiv a
  -- the value and the derivative at the time zero
  let N : ℝ × ℝ × W × W → W × W := fun x =>
    (U (x.1, x.2.1, 0, x.2.2), fderiv ℝ (fun t => U (x.1, x.2.1, t, x.2.2)) 0 1)
  let c : ℝ × ℝ × W × W → ℝ × Param W := fun x => (x.1, x.2.1, 0, x.2.2)
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hcn : ∀ x, ‖(c x).2‖ = ‖x.2‖ := fun x => by simp [c, Prod.norm_def]
  have hNs : ∀ x : ℝ × ℝ × W × W, ‖x.2‖ < ε → ContDiffAt ℝ ∞ N x := fun x hx => by
    have h1 := (hU.fderiv_of_isOpen (m := ∞) (isOpen_univ.prod isOpen_ball) (by simp)).contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds
        (⟨mem_univ _, mem_ball_zero_iff.2 (by rwa [hcn])⟩ : c x ∈ univ ×ˢ ball 0 ε))
    refine ((hUc _ _ ((hcn x).trans_lt hx)).comp x hc.contDiffAt).prodMk
      (((h1.comp x hc.contDiffAt).clm_apply (contDiffAt_const
        (c := ((0, 0, 1, 0) : ℝ × Param W)))).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_snd.norm.tendsto x).eventually (gt_mem_nhds hx)] with x' hx'
    exact hdt x'.1 (c x').2 ((hcn x').trans_lt hx') 1
  have hN0 : ∀ θ (y : W × W), ‖y‖ < ε → N (θ, 0, y) = y := fun θ y hy => by
    have h1 : (fun t : ℂ => U (θ, 0, t, y)) =ᶠ[𝓝 0] fun t => y.1 + t • y.2 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
      refine hU0 θ t y.1 y.2 ?_
      simpa [Prod.norm_def] using ⟨mem_ball_zero_iff.1 ht, max_lt_iff.1 hy⟩
    have h2 : HasFDerivAt (fun t : ℂ => y.1 + t • y.2) ((lsmul ℝ ℂ).flip y.2) (0 : ℂ) :=
      ((lsmul ℝ ℂ).flip y.2).hasFDerivAt.const_add y.1
    refine Prod.ext (h1.self_of_nhds.trans (by simp)) ?_
    exact (DFunLike.congr_fun (h2.congr_of_eventuallyEq h1).fderiv 1).trans (one_smul ℂ y.2)
  have hNz : ∀ θ ρ, |ρ| < ε → N (θ, ρ, 0) = 0 := fun θ ρ hρ => by
    have h1 : (fun t : ℂ => U (θ, ρ, t, 0, 0)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
      refine hUz θ ρ t ?_
      simpa [Prod.norm_def] using ⟨hρ, mem_ball_zero_iff.1 ht⟩
    refine Prod.ext h1.self_of_nhds ?_
    exact (DFunLike.congr_fun ((hasFDerivAt_const (0 : W) (0 : ℂ)).congr_of_eventuallyEq h1).fderiv
      1).trans rfl
  let Ψ : ℝ × (ℝ × W × W) × W × W → W × W := fun x =>
    x.2.1.2 + x.2.2 - N (x.1, x.2.1.1, x.2.1.2 + x.2.2)
  have hn : ∀ x : (ℝ × W × W) × W × W, ‖x‖ < ε / 2 → ‖(x.1.1, x.1.2 + x.2)‖ < ε := fun x hx => by
    rw [Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff] at hx
    rw [Prod.norm_mk]
    exact max_lt (by linarith [hx.1.1]) ((norm_add_le _ _).trans_lt (by linarith [hx.1.2, hx.2]))
  have hΨs : ContDiffOn ℝ ∞ Ψ (univ ×ˢ ball 0 (ε / 2)) := fun x hx => by
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.sub (ContDiff.contDiffAt (by fun_prop)) ?_)
    exact (hNs _ (hn x.2 (mem_ball_zero_iff.1 hx.2))).comp
      (f := fun x : ℝ × (ℝ × W × W) × W × W => (x.1, x.2.1.1, x.2.1.2 + x.2.2)) x
      (ContDiff.contDiffAt (by fun_prop))
  have hΨd : ∀ θ, HasFDerivAt (fun x => Ψ (θ, x)) (0 : (ℝ × W × W) × W × W →L[ℝ] W × W) 0 := by
    intro θ
    have h1 : HasFDerivAt (fun x : ℝ × W × W => N (θ, x)) (fderiv ℝ (fun x => N (θ, x)) 0) 0 :=
      (((hNs (θ, 0) (by simpa)).comp (0 : ℝ × W × W) (contDiffAt_const.prodMk
        contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ (fun x => N (θ, x)) 0 = snd ℝ ℝ (W × W) := by
      refine ContinuousLinearMap.ext fun x => ?_
      have h3 : HasFDerivAt (fun ρ : ℝ => N (θ, ρ, 0)) _ 0 :=
        HasFDerivAt.comp (f := fun ρ : ℝ => (ρ, (0 : W × W))) 0 h1 (inl ℝ ℝ (W × W)).hasFDerivAt
      have h4 : (fun ρ : ℝ => N (θ, ρ, 0)) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ball_mem_nhds (0 : ℝ) hε] with ρ hρ
        exact hNz θ ρ (mem_ball_zero_iff.1 hρ)
      have h5 : HasFDerivAt (fun y : W × W => N (θ, 0, y)) _ 0 :=
        HasFDerivAt.comp (f := fun y : W × W => ((0 : ℝ), y)) 0 h1 (inr ℝ ℝ (W × W)).hasFDerivAt
      have h6 : (fun y : W × W => N (θ, 0, y)) =ᶠ[𝓝 0] id := by
        filter_upwards [ball_mem_nhds (0 : W × W) hε] with y hy
        exact hN0 θ y (mem_ball_zero_iff.1 hy)
      have h7 := DFunLike.congr_fun
        (h3.unique ((hasFDerivAt_const (0 : W × W) (0 : ℝ)).congr_of_eventuallyEq h4)) x.1
      have h8 := DFunLike.congr_fun (h5.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq h6)) x.2
      rw [ContinuousLinearMap.comp_apply, inl_apply] at h7
      rw [ContinuousLinearMap.comp_apply, inr_apply] at h8
      rw [← Prod.fst_add_snd x, map_add, h7, h8]
      simp
    rw [h2] at h1
    let L : (ℝ × W × W) × W × W →L[ℝ] ℝ × W × W :=
      (fst ℝ ℝ (W × W) ∘L fst ℝ (ℝ × W × W) (W × W)).prod
        (snd ℝ ℝ (W × W) ∘L fst ℝ (ℝ × W × W) (W × W) + snd ℝ (ℝ × W × W) (W × W))
    have h3 : HasFDerivAt (fun x => N (θ, x)) (snd ℝ ℝ (W × W)) (L 0) := by rwa [map_zero]
    exact ((snd ℝ ℝ (W × W) ∘L L).hasFDerivAt.sub (h3.comp 0 L.hasFDerivAt)).congr_fderiv
      (sub_self _)
  obtain ⟨δ, hδ, hδε, η, hη, hηδ, φ, hφ, hφp, hφe⟩ := exists_periodic_fixedPoint (half_pos hε) hΨs
    (fun θ x => by simp only [Ψ, N, hUp]) (fun θ => by
      simp only [Ψ, Prod.fst_zero, Prod.snd_zero, add_zero, hNz θ 0 (by simpa using hε), sub_zero])
    hΨd
  -- the discs for a fixed small scale
  obtain ⟨d, hd, hdη⟩ := exists_between hη
  let P : ℝ × W × W → W × W := fun x => x.2 + φ (x.1, d, x.2)
  have hP : ∀ θ (y : W × W), ‖y‖ < η → ‖P (θ, y)‖ < ε ∧ N (θ, d, P (θ, y)) = y := fun θ y hy => by
    obtain ⟨h1, h2, -⟩ := hφe θ (d, y) (by
      rw [Prod.norm_mk, Real.norm_of_nonneg hd.le]
      exact max_lt hdη hy)
    refine ⟨(norm_add_le _ _).trans_lt (by linarith), ?_⟩
    have h3 : y + φ (θ, d, y) - N (θ, d, P (θ, y)) = φ (θ, d, y) := h2
    rw [sub_eq_iff_eq_add, add_comm (φ _), add_left_inj] at h3
    exact h3.symm
  have hκ : 0 < min ε (d * η) := lt_min hε (mul_pos hd hη)
  have hy : ∀ y : W × W, ‖y‖ < min ε (d * η) → ‖d⁻¹ • y‖ < η := fun y hy => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_lt_iff₀ hd]
    exact hy.trans_le (min_le_right _ _)
  have hq : ∀ θ (z : ℂ) (y : W × W), ‖z‖ < ε → ‖y‖ < min ε (d * η) →
      ‖((d, z, P (θ, d⁻¹ • y)) : Param W)‖ < ε := fun θ z y hz hy' => by
    rw [Prod.norm_mk, Prod.norm_mk, Real.norm_of_nonneg hd.le]
    exact max_lt (by linarith) (max_lt hz (hP θ _ (hy y hy')).1)
  have hd' : ∀ θ (z a : ℂ) (y : W × W), ‖z‖ < ε → ‖y‖ < min ε (d * η) →
      fderiv ℝ (fun z => d • U (θ, d, z, P (θ, d⁻¹ • y))) z a =
        d • fderiv ℝ (fun z => U (θ, d, z, P (θ, d⁻¹ • y))) z a := fun θ z a y hz hy' => by
    have h7 : ContDiffAt ℝ ∞ (fun t : ℂ => U (θ, d, t, P (θ, d⁻¹ • y))) z :=
      (hUc θ _ (hq θ z y hz hy')).comp
        (f := fun t : ℂ => (θ, ((d, t, P (θ, d⁻¹ • y)) : Param W))) z (contDiffAt_const.prodMk
          (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
    exact DFunLike.congr_fun (fderiv_fun_const_smul (h7.differentiableAt (by simp)) d) a
  have hn' : ∀ q : ℂ × W × W, ‖q‖ < min ε (d * η) → ‖q.1‖ < ε ∧ ‖q.2‖ < min ε (d * η) :=
    fun q hq => ⟨((norm_fst_le q).trans_lt hq).trans_le (min_le_left _ _),
      (norm_snd_le q).trans_lt hq⟩
  refine ⟨min ε (d * η), hκ, fun x => d • U (x.1, d, x.2.1, P (x.1, d⁻¹ • x.2.2)), fun x hx => ?_,
    fun θ q => by simp only [P, hφp, hUp], fun x hx => ?_, fun θ z y hzy => ?_⟩
  · obtain ⟨h1, h2⟩ := hn' _ (mem_ball_zero_iff.1 hx.2)
    have h3 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × W × W => (x.1, d, d⁻¹ • x.2.2)) x :=
      ContDiff.contDiffAt (by fun_prop)
    have h4 : ContDiffAt ℝ ∞ φ (x.1, d, d⁻¹ • x.2.2) :=
      hφ.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_zero_iff.2 (by
        rw [Prod.norm_mk, Real.norm_of_nonneg hd.le]
        exact max_lt hdη (hy _ h2))⟩)
    have h5 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × W × W => P (x.1, d⁻¹ • x.2.2)) x :=
      (ContDiff.contDiffAt (by fun_prop)).add (h4.comp x h3)
    exact (((hUc _ _ (hq x.1 x.2.1 x.2.2 h1 h2)).comp
      (f := fun x : ℝ × ℂ × W × W => (x.1, ((d, x.2.1, P (x.1, d⁻¹ • x.2.2)) : Param W))) x
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk (contDiffAt_snd.fst.prodMk
        h5)))).const_smul d).contDiffWithinAt
  · obtain ⟨h1, h2⟩ := hn' _ (mem_ball_zero_iff.1 hx.2)
    exact mem_ball_zero_iff.2 (hUJ _ _ _ _ _ (hq x.1 x.2.1 x.2.2 h1 h2)).1
  · obtain ⟨h1, h2⟩ := hn' _ hzy
    have h3 := (hP θ _ (hy y h2)).2
    refine ⟨?_, ?_, ?_⟩
    · exact (congrArg (d • ·) (congrArg Prod.fst h3)).trans (smul_inv_smul₀ hd.ne' _)
    · rw [hd' θ 0 1 y (by simpa) h2]
      exact (congrArg (d • ·) (congrArg Prod.snd h3)).trans (smul_inv_smul₀ hd.ne' _)
    · rw [hd' θ z I y h1 h2, hd' θ z 1 y h1 h2, map_smul]
      exact congrArg (d • ·) (hUJ _ _ _ _ _ (hq θ z y h1 h2)).2

end HolomorphicDisc
