/-
Families of embedded discs joined to their Riemann maps.
-/
import Canon.Lemmas.FactorizationHomology.SmoothPaths.Proofs.DiscFamilies
import Canon.Lemmas.FactorizationHomology.SmoothPaths.Proofs.TurnedDisc

/-!
# Families of embedded discs joined to their Riemann maps

A continuous family of embeddings of the closed disc, smooth inside, one of them linear, is joined
through such embeddings to the family of its normalised Riemann maps. First the embeddings are
joined to those with the same boundary values that are the Riemann maps after turning by harmonic
functions, then the turning is undone.

## Main results

* `FactorizationHomology.Bridge.isTurning_angleShift`
* `FactorizationHomology.Bridge.exists_homotopies_normalised`
-/

open BareCurves.Sheets Filter Metric Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {T : Type*} [TopologicalSpace T] {e F : T → ℂ → ℂ}

/-- A smooth embedding of the open disc that preserves the orientation, as one of the plane. -/
theorem isPlaneEmbedding_comp_squeeze {E : ℂ → ℂ} (hs : ContDiffOn ℝ ∞ E (ball 0 1))
    (hi : InjOn E (ball 0 1))
    (hd : ∀ z ∈ ball (0 : ℂ) 1, 0 < LinearMap.det (fderiv ℝ E z : ℂ →ₗ[ℝ] ℂ)) :
    IsPlaneEmbedding (E ∘ squeeze 1) := by
  have hq : ∀ v, squeeze 1 v ∈ ball (0 : ℂ) 1 := fun v =>
    mem_ball_zero_iff.2 (norm_squeeze_one_lt v)
  refine ⟨hs.comp_contDiff isPlaneEmbedding_squeeze_one.contDiff hq, fun v w h =>
    isPlaneEmbedding_squeeze_one.injective (hi (hq v) (hq w) h), fun v => ?_⟩
  rw [fderiv_comp v ((hs.differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds (hq v))) (isPlaneEmbedding_squeeze_one.differentiable v)]
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (hd _ (hq v)) (isPlaneEmbedding_squeeze_one.det_pos v)

theorem fderiv_eq_realLinear {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    fderiv ℝ f z = realLinear f' 0 := by
  refine (h.hasFDerivAt.restrictScalars ℝ).fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
  simp [mul_comm]

/-- Normalised Riemann maps are embeddings of the plane. -/
theorem isPlaneEmbedding_normalised {e F : ℂ → ℂ} (hF : Canon.IsNormalisedDiscMap e F)
    (he : IsOpen (e '' ball 0 1)) : IsPlaneEmbedding (F ∘ squeeze 1) := by
  refine isPlaneEmbedding_comp_squeeze ((hF.differentiableOn.contDiffOn isOpen_ball
    ).restrict_scalars ℝ) (hF.injOn.mono ball_subset_closedBall) fun z hz => ?_
  obtain ⟨g, hg, hgF, -⟩ := hF.exists_inverse
  have h1 := (hF.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h2 := (hg.differentiableAt (he.mem_nhds
    (hF.image_ball.subset (mem_image_of_mem F hz)))).hasDerivAt.comp z h1
  have h3 := h2.congr_of_eventuallyEq (f₁ := id)
    (eventually_of_mem (isOpen_ball.mem_nhds hz) fun x hx => (hgF hx).symm)
  have h4 : deriv F z ≠ 0 := fun h => by simpa [h] using h3.unique (hasDerivAt_id z)
  rw [fderiv_eq_realLinear h1, det_realLinear, map_zero, sub_zero]
  exact Complex.normSq_pos.2 h4

/-- The change of angle of a map of the circle fixing `1` that is joined to the identity. -/
theorem isTurning_angleShift [PreconnectedSpace T] {g : T → ℂ → ℂ}
    (hc : ContinuousOn (fun p : T × ℂ => g p.1 p.2) (univ ×ˢ sphere 0 1))
    (hm : ∀ t, MapsTo (g t) (sphere 0 1) (sphere 0 1)) (hi : ∀ t, InjOn (g t) (sphere 0 1))
    (h1 : ∀ t, g t 1 = 1) {t₀ : T} (h0 : EqOn (g t₀) id (sphere 0 1)) (t : T) :
    IsTurning (Canon.angleShift (g t)) := by
  refine ⟨(Canon.continuousOn_angleShift hc hm hi h1 h0).comp (f := fun z => (t, z)) (by fun_prop)
    fun z hz => ⟨mem_univ _, hz⟩, fun ζ hζ h hh => ?_⟩
  have hζ' : ζ * Complex.exp (h * Complex.I) ∈ sphere (0 : ℂ) 1 := by
    rwa [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← mem_sphere_zero_iff_norm]
  have hs : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → ‖z‖ = 1 := mem_sphere_zero_iff_norm.1
  have hne : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ≠ 1 → g t z ≠ 1 := fun hz hz1 h =>
    hz1 (hi t hz (by simp) (h.trans (h1 t).symm))
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Complex.arg (-ζ) + h =
      Complex.arg (-(ζ * Complex.exp (h * Complex.I))) + n * (2 * Real.pi) := by
    have h2 : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → Complex.exp (Complex.arg (-z) * Complex.I) = -z :=
      fun {z} hz => by
        have := Complex.norm_mul_exp_arg_mul_I (-z)
        rwa [norm_neg, hs hz, Complex.ofReal_one, one_mul] at this
    have h3 := (h2 hζ').trans (neg_mul _ _).symm
    rw [← h2 hζ, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at h3
    obtain ⟨n, hn⟩ := h3
    refine ⟨-n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    push_cast
    linarith
  simp only [Canon.angleShift]
  generalize ζ * Complex.exp (h * Complex.I) = ζ' at *
  have hπ := Real.pi_pos
  have h2 := Complex.arg_mem_Ioc (-g t ζ)
  have h3 := Complex.arg_mem_Ioc (-g t ζ')
  have h4 := Complex.arg_mem_Ioc (-ζ)
  have h5 := Complex.arg_mem_Ioc (-ζ')
  have h6 : (-1 : ℝ) < n := by nlinarith [h4.1, h5.2]
  have h7 : (0 : ℤ) ≤ n := by
    have : (-1 : ℤ) < n := by exact_mod_cast h6
    omega
  rcases h7.eq_or_lt with rfl | h8
  · rw [Int.cast_zero, zero_mul, add_zero] at hn
    have h8 : ζ ≠ 1 := by
      rintro rfl
      rw [Complex.arg_neg_one] at hn
      linarith [h5.2]
    have h9 := Canon.arg_neg_mem_Ioo (hs hζ) h8
    suffices Complex.arg (-g t ζ) < Complex.arg (-g t ζ') by linarith
    rcases eq_or_ne ζ' 1 with rfl | h10
    · rw [h1, Complex.arg_neg_one]
      exact (Canon.arg_neg_mem_Ioo (hs (hm t hζ)) (hne hζ h8)).2
    · simpa only [Canon.antipodalExp_arg_neg (hs hζ), Canon.antipodalExp_arg_neg (hs hζ')] using
        Canon.strictMonoOn_angle hc hm hi h1 h0 t h9 (Canon.arg_neg_mem_Ioo (hs hζ') h10)
          (by linarith)
  · have h9 : (1 : ℝ) ≤ n := by exact_mod_cast h8
    nlinarith [h2.2, h3.1]

theorem abs_poisson_sub_poisson_le {φ ψ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1))
    (hψ : ContinuousOn ψ (sphere 0 1)) {ε : ℝ} (h : ∀ ζ ∈ sphere (0 : ℂ) 1, |φ ζ - ψ ζ| ≤ ε) {z : ℂ}
    (hz : z ∈ closedBall 0 1) : |poisson φ 1 z - poisson ψ 1 z| ≤ ε := by
  have key : ∀ {φ ψ : ℂ → ℝ}, ContinuousOn φ (sphere 0 1) → ContinuousOn ψ (sphere 0 1) →
      (∀ ζ ∈ sphere (0 : ℂ) 1, φ ζ ≤ ψ ζ + ε) → poisson φ 1 z ≤ poisson ψ 1 z + ε :=
    fun {φ ψ} hφ hψ h => by
      have e := poisson_add (z := z) (φ' := fun _ => ε) hψ continuousOn_const
      rw [poisson_const] at e
      exact e ▸ poisson_mono hφ (hψ.add continuousOn_const) h hz
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [key hψ hφ fun ζ hζ => by linarith [(abs_le.1 (h ζ hζ)).1]]
  · linarith [key hφ hψ fun ζ hζ => by linarith [(abs_le.1 (h ζ hζ)).2]]

/-- The harmonic extensions of a continuous family are a continuous family. -/
theorem continuousOn_poisson_family {φ : T → ℂ → ℝ}
    (hφ : ContinuousOn (fun p : T × ℂ => φ p.1 p.2) (univ ×ˢ sphere 0 1)) :
    ContinuousOn (fun p : T × ℂ => poisson (φ p.1) 1 p.2) (univ ×ˢ closedBall 0 1) := by
  have hc : ∀ t, ContinuousOn (φ t) (sphere 0 1) := fun t =>
    hφ.comp (f := fun z => (t, z)) (by fun_prop) fun z hz => ⟨mem_univ _, hz⟩
  rintro ⟨t, z⟩ ⟨-, hz⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨v, hv, hvε⟩ := (isCompact_sphere (0 : ℂ) 1).mem_uniformity_of_prod (f := φ) hφ
    (mem_univ t) (Metric.dist_mem_uniformity (half_pos hε))
  rw [nhdsWithin_univ] at hv
  have h1 := (Metric.tendsto_nhds.1 (continuousOn_poisson (hc t) z hz) (ε / 2) (half_pos hε))
  have h2 : Tendsto Prod.snd (𝓝[univ ×ˢ closedBall (0 : ℂ) 1] (t, z)) (𝓝[closedBall 0 1] z) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (continuous_snd.tendsto _),
      eventually_nhdsWithin_of_forall fun p hp => hp.2⟩
  filter_upwards [h2.eventually h1, nhdsWithin_le_nhds
    (continuous_fst.continuousAt.preimage_mem_nhds hv), self_mem_nhdsWithin] with p hp1 hp2 hp3
  have h3 := abs_poisson_sub_poisson_le (hc p.1) (hc t) (ε := ε / 2)
    (fun ζ hζ => (hvε p.1 hp2 ζ hζ).le) hp3.2
  calc dist (poisson (φ p.1) 1 p.2) (poisson (φ t) 1 z)
      ≤ dist (poisson (φ p.1) 1 p.2) (poisson (φ t) 1 p.2) +
        dist (poisson (φ t) 1 p.2) (poisson (φ t) 1 z) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h3 hp1
    _ = ε := add_halves ε

theorem isPlaneEmbedding_turn {φ : ℂ → ℝ} (hφ : IsTurning φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsPlaneEmbedding (turn (fun z => u * poisson φ 1 z) ∘ squeeze 1) :=
  isPlaneEmbedding_comp_squeeze (hφ.contDiffOn_turn u)
    ((hφ.injOn_turn hu).mono ball_subset_closedBall) fun _ hz => hφ.det_fderiv_turn_pos hu hz

theorem continuousOn_turn {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1)) (u : ℝ) :
    ContinuousOn (turn fun z => u * poisson φ 1 z) (closedBall 0 1) :=
  continuousOn_id.mul ((Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul (continuousOn_poisson hφ))).mul continuousOn_const).cexp

/-- Turning by a harmonic function takes the disc onto itself. -/
theorem image_turn_ball {φ : ℂ → ℝ} (hφ : IsTurning φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    turn (fun z => u * poisson φ 1 z) '' ball 0 1 = ball 0 1 := by
  have hc := continuousOn_turn hφ.continuousOn u
  refine subset_antisymm (image_subset_iff.2 fun z hz => ?_)
    ((convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
      (Canon.isOpen_image_of_continuousOn_injOn isOpen_ball (hc.mono ball_subset_closedBall)
        ((hφ.injOn_turn hu).mono ball_subset_closedBall)) ⟨0, by simp, 0, by simp, by simp [turn]⟩
          fun x hx => ?_)
  · rwa [mem_preimage, mem_ball_zero_iff, norm_turn, ← mem_ball_zero_iff]
  · obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed hx.1
    have hz' := hx.2
    rw [mem_ball_zero_iff, norm_turn, ← mem_ball_zero_iff] at hz'
    exact mem_image_of_mem _ hz'

theorem turn_of_eqOn_zero {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1))
    (h : ∀ ζ ∈ sphere (0 : ℂ) 1, φ ζ = 0) (u : ℝ) {z : ℂ} (hz : z ∈ closedBall 0 1) :
    turn (fun z => u * poisson φ 1 z) z = z := by
  have h1 := abs_poisson_sub_poisson_le hφ (continuousOn_const (c := (0 : ℝ))) (ε := 0)
    (fun ζ hζ => by simp [h ζ hζ]) hz
  rw [poisson_const, sub_zero] at h1
  rw [turn, abs_nonpos_iff.1 h1]
  simp

/-- **A family of discs with a linear member is joined to its Riemann maps**, in two steps through
embeddings of the plane that are constant where the discs are linear. -/
theorem exists_homotopies_normalised [CompactSpace T] [PreconnectedSpace T]
    (hc : ContinuousOn (fun p : T × ℂ => e p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hi : ∀ t, InjOn (e t) (closedBall 0 1)) (h0 : ∀ t, e t 0 = 0)
    (he : ∀ t, IsPlaneEmbedding (e t ∘ squeeze 1)) {t₀ : T} {c₀ : ℂ}
    (hl₀ : Canon.IsLinearOnDisc (e t₀) c₀) :
    ∃ (F : T → ℂ → ℂ) (H K : I × T → ℂ → ℂ), (∀ t, Canon.IsNormalisedDiscMap (e t) (F t)) ∧
      IsPlaneFamily (fun p => e p.2 '' ball 0 1) H ∧
      IsPlaneFamily (fun p => e p.2 '' ball 0 1) K ∧ (∀ t, H (0, t) = e t ∘ squeeze 1) ∧
      (∀ t, H (1, t) = K (0, t)) ∧ (∀ t, K (1, t) = F t ∘ squeeze 1) ∧
      ∀ s t c, Canon.IsLinearOnDisc (e t) c →
        H (s, t) = e t ∘ squeeze 1 ∧ K (s, t) = e t ∘ squeeze 1 := by
  have hec : ∀ t, ContinuousOn (e t) (closedBall 0 1) := fun t =>
    hc.comp (f := fun x => (t, x)) (by fun_prop) fun x hx => ⟨mem_univ t, hx⟩
  choose F hF using fun t => Canon.IsNormalisedDiscMap.exists_of_injOn (hec t) (hi t) (h0 t)
  have hFc := Canon.IsNormalisedDiscMap.continuousOn_uncurry hc hi h0 hF
  obtain ⟨h, hhc, hhb, hhs, hFh⟩ := exists_transition hc hFc (fun t => (hF t).injOn)
    (fun t => (hF t).image_ball) fun t => (hF t).image_sphere
  have hcb : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ∈ closedBall (0 : ℂ) 1 :=
    fun hz => sphere_subset_closedBall hz
  have hq : ∀ v, squeeze 1 v ∈ ball (0 : ℂ) 1 := fun v =>
    mem_ball_zero_iff.2 (norm_squeeze_one_lt v)
  have hqc := isPlaneEmbedding_squeeze_one.contDiff.continuous
  have hSc := hhc.mono (prod_mono subset_rfl (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1)))
  have hSi : ∀ t, InjOn (h t) (sphere 0 1) := fun t x hx y hy hxy =>
    hi t (hcb hx) (hcb hy) (by rw [← hFh t x (hcb hx), hxy, hFh t y (hcb hy)])
  have hone : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have h1 : ∀ t, h t 1 = 1 := fun t => (hF t).injOn (hcb (hhs t hone)) (hcb hone)
    ((hFh t 1 (hcb hone)).trans (hF t).apply_one.symm)
  have hlin : ∀ t c, Canon.IsLinearOnDisc (e t) c → EqOn (F t) (e t) (closedBall 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, h t z = z := by
    intro t c hl
    have hcl : EqOn (e t) (fun z => c * z) (closedBall 0 1) :=
      EqOn.of_subset_closure hl (hec t) (by fun_prop) ball_subset_closedBall
        (by rw [closure_ball _ one_ne_zero])
    have hne : c ≠ 0 := fun hc0 => one_ne_zero (hi t (hcb hone) (mem_closedBall_self zero_le_one)
      (by rw [hcl (hcb hone), h0, hc0]; exact zero_mul _))
    have hFe := (Canon.eqOn_normalised_of_linear hne hcl (hF t)).trans hcl.symm
    exact ⟨hFe, fun z hz => (hF t).injOn (hcb (hhs t hz)) (hcb hz)
      ((hFh t z (hcb hz)).trans (hFe (hcb hz)).symm)⟩
  have hS0 : EqOn (h t₀) id (sphere 0 1) := (hlin t₀ c₀ hl₀).2
  let φ : T → ℂ → ℝ := fun t => Canon.angleShift (h t)
  have hφ : ∀ t, IsTurning (φ t) := isTurning_angleShift hSc hhs hSi h1 hS0
  have hφc : ContinuousOn (fun p : T × ℂ => poisson (φ p.1) 1 p.2) (univ ×ˢ closedBall 0 1) :=
    continuousOn_poisson_family (Canon.continuousOn_angleShift hSc hhs hSi h1 hS0)
  have hI : ∀ s : I, 1 - (s : ℝ) ∈ Icc (0 : ℝ) 1 := fun s => (unitInterval.symm s).2
  have hI0 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let A : ℝ → T → ℂ → ℂ := fun u t => turn fun z => u * poisson (φ t) 1 z
  have hAb : ∀ u t, MapsTo (A u t) (closedBall 0 1) (closedBall 0 1) := fun u t z hz => by
    rwa [mem_closedBall_zero_iff, norm_turn, ← mem_closedBall_zero_iff]
  have hAc : ContinuousOn (fun q : (ℝ × T) × ℂ => A q.1.1 q.1.2 q.2) (univ ×ˢ closedBall 0 1) :=
    continuousOn_snd.mul ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_fst.fst.mul
      (hφc.comp (f := fun q : (ℝ × T) × ℂ => (q.1.2, q.2)) (by fun_prop)
        fun q hq => ⟨mem_univ _, hq.2⟩))).mul continuousOn_const).cexp
  have hFA : ContinuousOn (fun q : (ℝ × T) × ℂ => F q.1.2 (A q.1.1 q.1.2 q.2))
      (univ ×ˢ closedBall 0 1) :=
    hFc.comp (f := fun q : (ℝ × T) × ℂ => (q.1.2, A q.1.1 q.1.2 q.2))
      (continuousOn_fst.snd.prodMk hAc) fun q hq => ⟨mem_univ _, hAb _ _ hq.2⟩
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, IsPlaneEmbedding (F t ∘ A u t ∘ squeeze 1) := fun u hu t => by
    have hn : ∀ v, ‖(A u t ∘ squeeze 1) v‖ < 1 := fun v => by
      rw [Function.comp_apply, norm_turn]
      exact norm_squeeze_one_lt v
    rw [show F t ∘ A u t ∘ squeeze 1 = (F t ∘ squeeze 1) ∘ (spreadBall ∘ (A u t ∘ squeeze 1)) from
      funext fun v => (congrArg (F t) (squeeze_spreadBall (hn v))).symm]
    exact (isPlaneEmbedding_normalised (hF t) (Canon.isOpen_image_unitBall (hec t) (hi t))).comp
      ((isPlaneEmbedding_turn (hφ t) hu).spreadBall hn)
  have hAF : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (F t ∘ A u t) '' ball 0 1 = e t '' ball 0 1 :=
    fun u hu t => by
    rw [image_comp, image_turn_ball (hφ t) hu, (hF t).image_ball]
  have hA0 : ∀ u t c, Canon.IsLinearOnDisc (e t) c → EqOn (F t ∘ A u t) (e t) (ball 0 1) :=
    fun u t c hl z hz => (congrArg (F t) (turn_of_eqOn_zero (hφ t).continuousOn (fun ζ hζ => by
      simp [φ, Canon.angleShift, (hlin t c hl).2 ζ hζ]) u (ball_subset_closedBall hz))).trans
        ((hlin t c hl).1 (ball_subset_closedBall hz))
  obtain ⟨H, hH, hH0, hH1, hHl⟩ := exists_homotopy_of_eqOn_sphere (F := fun t => F t ∘ A 1 t) hc
    (hFA.comp (f := fun p : T × ℂ => (((1 : ℝ), p.1), p.2)) (by fun_prop)
      fun p hp => ⟨mem_univ _, hp.2⟩)
    (fun t => (hF t).injOn.comp ((hφ t).injOn_turn hI0) (hAb 1 t)) (hAF 1 hI0)
    (fun t ζ hζ => by
      have h2 := Canon.interpolatedRotation_zero hhs t hζ
      rw [Canon.interpolatedRotation, sub_zero] at h2
      simp only [Function.comp_apply, A, turn, poisson_of_mem_sphere hζ]
      rw [h2, hFh t ζ (hcb hζ)]) he (hA 1 hI0)
  refine ⟨F, H, fun p => F p.2 ∘ A (1 - p.1) p.2 ∘ squeeze 1, hF, hH,
    ⟨fun p => hA _ (hI p.1) p.2, fun p v => (hAF _ (hI p.1) p.2).subset (mem_image_of_mem _ (hq v)),
      hFA.comp_continuous (f := fun q : (I × T) × ℂ => ((1 - (q.1.1 : ℝ), q.1.2), squeeze 1 q.2))
        (by fun_prop) fun q => ⟨mem_univ _, ball_subset_closedBall (hq _)⟩⟩, hH0, fun t => ?_,
          fun t => ?_, fun s t c hl => ⟨hHl s t (hA0 1 t c hl), ?_⟩⟩
  · simp [hH1, Function.comp_assoc]
  · funext v
    simp [A, turn]
  · funext v
    exact hA0 _ t c hl (hq v)

end FactorizationHomology.Bridge

end
