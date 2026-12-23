/-
The free function of a curve near pairs, from the product and the twisted sum.
-/
import Canon.Lemmas.Analysis.Complex.SimpleZero
import Canon.Lemmas.FloerAnalysis.LINK.FreeClassification
import Canon.Lemmas.FloerAnalysis.LINK.FreeCrossingBound

/-!
# The glued function

Off small discs about points of the quadrant let `E` have its edges on the two circles and no
zero; on larger discs about them let `F`, without zeros, and `Z` be holomorphic with `Z` close to
a function with a simple zero and `F = E Z` on the annuli.  Then each `Z` has one zero, and `E`
continued by `F / Z` is a free function with the zeros as poles: it is large in the small discs,
takes large values once in each and never a small one.

## Main results

* `FloerAnalysis.Link.exists_glued_free_function`: the function.
-/

open Filter Topology Set Metric Complex Bornology

noncomputable section

namespace FloerAnalysis.Link

variable {c : ℕ} {p : Fin c → ℂ}

/-- **The glued function.** -/
theorem exists_glued_free_function (hp : Function.Injective p) (hq : ∀ i, p i ∈ quadrant)
    {g : Fin c → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) (p i)) (hg0 : ∀ i, g i (p i) = 0)
    (hg1 : ∀ i, deriv (g i) (p i) ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ τ : ℝ, τ ≠ 0 → ∃ C : ℝ, ∀ R : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ ε > 0,
      ∀ (σ : ℂ) (E : ℂ → ℂ) (F a Z : Fin c → ℂ → ℂ), ‖σ‖ = 1 →
        ContinuousOn E (closedQuadrant \ ⋃ i, ball (p i) r) →
        DifferentiableOn ℂ E (quadrant \ ⋃ i, closedBall (p i) r) →
        (∀ z ∈ closedQuadrant \ ⋃ i, ball (p i) r, E z ≠ 0) →
        (∀ x : ℝ, 0 ≤ x → 2 * (σ * E x).im + τ * (normSq (σ * E x) - 1) = 0) →
        (∀ y : ℝ, 0 ≤ y → normSq (σ * E (y * I)) - 2 * τ * (σ * E (y * I)).im = 1) →
        Tendsto (fun z => σ * E z) (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 1) →
        (∀ i, DiffContOnCl ℂ (F i) (ball (p i) ρ)) →
        (∀ i, ∀ z ∈ closedBall (p i) ρ, F i z ≠ 0) →
        (∀ i, DiffContOnCl ℂ (Z i) (ball (p i) ρ)) →
        (∀ i z, r ≤ dist z (p i) → dist z (p i) ≤ ρ →
          ‖a i z - g i z‖ ≤ ε ∧ F i z = E z * a i z ∧ Z i z = a i z) →
        (∀ i, ∀ z ∈ closedBall (p i) ρ, ‖F i z‖ ≤ C ∧ ‖(F i z)⁻¹‖ ≤ C) ∧
        ∃ (q : Fin c → ℂ) (G : ℂ → ℂ), (∀ i, dist (q i) (p i) < r ∧ Z i (q i) = 0) ∧
          EqOn G E (closedQuadrant \ ⋃ i, ball (p i) r) ∧
          (∀ i, ∀ z ∈ ball (p i) ρ, z ≠ q i → Z i z ≠ 0 ∧ G z = F i z / Z i z) ∧
          (∀ i, ∀ z ∈ ball (p i) r, z ≠ q i → R < ‖G z‖) ∧
          IsFreeFunction τ (Finset.univ.image q) (fun z => σ * G z) ∧
          (∀ᶠ w in cobounded ℂ,
            {z ∈ quadrant \ ↑(Finset.univ.image q) | σ * G z = w}.Finite ∧
              {z ∈ quadrant \ ↑(Finset.univ.image q) | σ * G z = w}.ncard ≤ c) ∧
          ∀ᶠ w in 𝓝 (0 : ℂ),
            {z ∈ quadrant \ ↑(Finset.univ.image q) | σ * G z = w} = ∅ := by
  classical
  obtain ⟨m, hm, M, hcomp⟩ := exists_compare_dist hp hq hg hg0 hg1
  have hball : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, closedBall (p i) ρ ⊆ quadrant := eventually_all.2
    fun i => eventually_nhdsWithin_of_eventually_nhds
      (eventually_closedBall_subset (isOpen_quadrant.mem_nhds (hq i)))
  have hsep : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ < dist (p i) (p j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2)).mono_left
            nhdsWithin_le_nhds
        exact (this.eventually_lt_const (dist_pos.2 (hp.ne hij))).mono fun _ h _ => h
  filter_upwards [exists_bound_product hp hq hg hg0 hg1, hcomp, hball, hsep, self_mem_nhdsWithin]
    with ρ hbound hρc hρq hρs (hρ : 0 < ρ) τ hτ
  set K : ℝ := 2 + 2 / |τ| + 2 * |τ| with hKdef
  have hK2 : 2 ≤ K := by
    have : 0 ≤ 2 / |τ| + 2 * |τ| := by positivity
    rw [hKdef]; linarith
  obtain ⟨C, hC⟩ := hbound K
  refine ⟨C, fun R => ?_⟩
  set C₁ := max C 1
  have hC₁ : 0 < C₁ := lt_max_of_lt_right one_pos
  set R₁ := max R 0 + 1
  have hR₁ : 0 < R₁ := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  have hzero := eventually_all.2 fun i =>
    Complex.exists_forall_existsUnique_simple_zero (hg i) (hg0 i) (hg1 i)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * (|M| + m) * C₁ * R₁ * r < 1 := by
    have h : Tendsto (fun r : ℝ => 2 * (|M| + m) * C₁ * R₁ * r) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const one_pos
  filter_upwards [hC, hzero, hsmall, Ioo_mem_nhdsGT hρ] with r hr hz hrs ⟨hr0, hrρ⟩
  obtain ⟨ε₁, hε₁, hCε⟩ := hr
  choose ε' hε' hz using hz
  obtain ⟨ε₂, hε₂, hle⟩ : ∃ ε₂ > 0, ∀ i, ε₂ ≤ ε' i := by
    have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
    obtain ⟨e, h1, h2⟩ := (hpos.and (eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hε' i)))).exists
    exact ⟨e, h1, h2⟩
  refine ⟨min (min ε₁ (ε₂ / 2)) (m * r / 2), by positivity,
    fun σ E F a Z hσ hEc hEd hE0 hre him hlim hF hF0 hZ ha => ?_⟩
  have hann : ∀ i z, r ≤ dist z (p i) → dist z (p i) ≤ ρ →
      ‖Z i z - g i z‖ ≤ ε₂ / 2 ∧ ‖Z i z - g i z‖ ≤ m * r / 2 ∧ F i z = E z * Z i z ∧
        Z i z ≠ 0 := fun i z h1 h2 => by
    obtain ⟨h, hFE, hZa⟩ := ha i z h1 h2
    rw [hZa]
    refine ⟨h.trans ((min_le_left _ _).trans (min_le_right _ _)), h.trans (min_le_right _ _),
      hFE, fun h0 => ?_⟩
    rw [h0, zero_sub, norm_neg] at h
    have h3 : m * r ≤ m * dist z (p i) := by gcongr
    have h4 := (hρc i z (mem_closedBall.2 h2)).1.1
    have h5 := h.trans (min_le_right _ _)
    nlinarith [mul_pos hm hr0]
  have hσ0 : σ ≠ 0 := norm_pos_iff.1 (by rw [hσ]; exact one_pos)
  have hKax : ∀ z ∈ closedQuadrant, z.re = 0 ∨ z.im = 0 → ‖E z‖ ≤ K ∧ ‖(E z)⁻¹‖ ≤ K := by
    intro z hzq h
    have key : 2 * (σ * E z).im + τ * (normSq (σ * E z) - 1) = 0 ∨
        normSq (σ * E z) - 2 * τ * (σ * E z).im = 1 := by
      rcases h with h | h
      · rw [show z = (z.im : ℂ) * I from Complex.ext (by simp [h]) (by simp)]
        exact Or.inr (him _ hzq.2)
      · rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [h])]
        exact Or.inl (hre _ hzq.1)
    simpa [norm_mul, norm_inv, hσ] using norm_edge_le hτ key
  have hKinf : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 closedQuadrant, ‖E z‖ ≤ K ∧ ‖(E z)⁻¹‖ ≤ K := by
    have h := hlim.norm
    rw [norm_one] at h
    simp only [norm_mul, hσ, one_mul] at h
    filter_upwards [h.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
      h.eventually_lt_const one_lt_two] with z h1 h2
    refine ⟨h2.le.trans hK2, le_trans ?_ hK2⟩
    rw [norm_inv, inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hCF : ∀ i, ∀ z ∈ closedBall (p i) ρ, ‖F i z‖ ≤ C ∧ ‖(F i z)⁻¹‖ ≤ C :=
    hCε E F a hEc hEd hE0 hKax hKinf hF hF0 fun i z h1 h2 =>
      ⟨(ha i z h1 h2).1.trans ((min_le_left _ _).trans (min_le_left _ _)), (ha i z h1 h2).2.1⟩
  refine ⟨hCF, ?_⟩
  have hsub : ∀ i, ball (p i) r ⊆ ball (p i) ρ := fun i => ball_subset_ball hrρ.le
  have huniq : ∀ {i j : Fin c} {z : ℂ}, dist z (p i) ≤ ρ → dist z (p j) ≤ ρ → i = j :=
    fun {i j z} h1 h2 => by
      by_contra hij
      linarith [hρs i j hij, dist_triangle_left (p i) (p j) z]
  have hsphere : ∀ i, ∀ z ∈ sphere (p i) r, ‖Z i z - g i z‖ ≤ ε₂ / 2 := fun i z hzr =>
    (hann i z (mem_sphere.1 hzr).ge ((mem_sphere.1 hzr).le.trans hrρ.le)).1
  choose q hqr hq0 hqd hqu using fun i => hz i (Z i) ((hZ i).mono (hsub i))
    fun z hzr => (hsphere i z hzr).trans (by linarith [hle i])
  have hZne : ∀ i z, dist z (p i) ≤ ρ → z ≠ q i → Z i z ≠ 0 := fun i z h1 hne h0 => by
    rcases le_or_gt r (dist z (p i)) with h | h
    · exact (hann i z h h1).2.2.2 h0
    · exact hne (hqu i z (mem_closedBall.2 h.le) h0)
  -- the function
  set G : ℂ → ℂ := fun z => if h : ∃ i, z ∈ ball (p i) r then F h.choose z / Z h.choose z else E z
    with hG
  have hGE : EqOn G E (closedQuadrant \ ⋃ i, ball (p i) r) := fun z hz => by
    rw [hG]
    exact dif_neg fun ⟨i, hi⟩ => hz.2 (mem_iUnion.2 ⟨i, hi⟩)
  have hGball : ∀ i, ∀ z ∈ ball (p i) ρ, z ≠ q i → Z i z ≠ 0 ∧ G z = F i z / Z i z := by
    intro i z hzi hne
    refine ⟨hZne i z (mem_ball.1 hzi).le hne, ?_⟩
    by_cases h : ∃ j, z ∈ ball (p j) r
    · have hj := huniq (mem_ball.1 (hsub _ h.choose_spec)).le (mem_ball.1 hzi).le
      rw [hG]
      simp only [dif_pos h, hj]
    · obtain ⟨-, -, hFE, hZ0⟩ := hann i z (not_lt.1 fun hlt => h ⟨i, mem_ball.2 hlt⟩)
        (mem_ball.1 hzi).le
      rw [hG]
      simp only [dif_neg h, hFE, mul_div_assoc, div_self hZ0, mul_one]
  have hbig : ∀ i, ∀ z ∈ ball (p i) r, z ≠ q i → R₁ ≤ ‖G z‖ := by
    intro i z hzi hne
    obtain ⟨hZ0, hGz⟩ := hGball i z (hsub i hzi) hne
    have hZle : ‖Z i z‖ ≤ 2 * (|M| + m) * r := by
      refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball ((hZ i).mono (hsub i))
        (fun y hy => ?_) (subset_closure hzi)
      rw [frontier_ball (p i) hr0.ne', mem_sphere] at hy
      obtain ⟨-, h2, -⟩ := hann i y hy.ge (hy.le.trans hrρ.le)
      have h3 := (hρc i y (mem_closedBall.2 (hy.le.trans hrρ.le))).1.2
      rw [hy] at h3
      have h4 : M * r ≤ |M| * r := by gcongr; exact le_abs_self M
      nlinarith [norm_sub_norm_le (Z i y) (g i y), mul_pos hm hr0, abs_nonneg M]
    have hFle : (C₁)⁻¹ ≤ ‖F i z‖ := by
      have hFp : 0 < ‖F i z‖ :=
        norm_pos_iff.2 (hF0 i z (mem_closedBall.2 (mem_ball.1 (hsub i hzi)).le))
      have h := ((hCF i z (mem_closedBall.2 (mem_ball.1 (hsub i hzi)).le)).2).trans
        (le_max_left C 1)
      rw [norm_inv] at h
      exact inv_le_of_inv_le₀ hFp h
    rw [hGz, norm_div, le_div_iff₀ (norm_pos_iff.2 hZ0)]
    calc R₁ * ‖Z i z‖ ≤ R₁ * (2 * (|M| + m) * r) := by gcongr
      _ ≤ C₁⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hC₁]
        linarith
      _ ≤ ‖F i z‖ := hFle
  set S : Finset ℂ := Finset.univ.image q with hS
  have hqρ : ∀ i, q i ∈ ball (p i) ρ := fun i => hsub i (hqr i)
  have hlocal : ∀ z ∈ closedQuadrant, z ∉ S →
      (∃ i, z ∈ ball (p i) ρ ∧ ∀ᶠ y in 𝓝 z, y ∈ ball (p i) ρ ∧ G y = F i y / Z i y) ∨
      ((z ∈ closedQuadrant \ ⋃ i, ball (p i) r) ∧ ∀ᶠ y in 𝓝 z, ∀ i, r < dist y (p i)) := by
    intro z hzq hzS
    by_cases h : ∃ i, z ∈ ball (p i) ρ
    · obtain ⟨i, hi⟩ := h
      refine Or.inl ⟨i, hi, ?_⟩
      have hne : z ≠ q i := fun e => hzS (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      filter_upwards [isOpen_ball.mem_nhds hi, isOpen_ne.mem_nhds hne] with y hy hy'
      exact ⟨hy, (hGball i y hy hy').2⟩
    · push Not at h
      refine Or.inr ⟨⟨hzq, fun h' => ?_⟩, eventually_all.2 fun i => ?_⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exact h i (hsub i hi)
      · exact (continuous_id.dist continuous_const).continuousAt.eventually_const_lt
          (hrρ.trans_le (not_lt.1 fun hlt => h i (mem_ball.2 hlt)))
  have hfree : IsFreeFunction τ S (fun z => σ * G z) := by
    refine ⟨fun z hz => ?_, continuousOn_const.mul fun z hz => ?_, ?_, fun w hw => ?_,
      fun x hx => ?_, fun y hy => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact hρq i (ball_subset_closedBall (hqρ i))
    · rcases hlocal z hz.1 hz.2 with ⟨i, hi, hev⟩ | ⟨hzo, hev⟩
      · have hne : z ≠ q i := fun e =>
          hz.2 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact ((((hF i).continuousOn.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hi)
          subset_closure)).div ((hZ i).continuousOn.continuousAt (mem_of_superset
            (isOpen_ball.mem_nhds hi) subset_closure)) (hGball i z hi hne).1).congr
          (hev.mono fun y hy => hy.2.symm)).continuousWithinAt
      · have hmem : ∀ᶠ y in 𝓝[closedQuadrant \ ↑S] z,
            y ∈ closedQuadrant \ ⋃ i, ball (p i) r := by
          filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with y hy hy'
          refine ⟨hy.1, fun h' => ?_⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 h'
          exact absurd (mem_ball.1 hi) (not_lt.2 (hy' i).le)
        refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (hmem.mono fun y hy => hGE hy) (hGE hzo)
        exact (hEc z hzo).mono_of_mem_nhdsWithin hmem
    · intro z hz
      refine ((differentiableAt_const σ).mul ?_).differentiableWithinAt
      rcases hlocal z ⟨hz.1.1.le, hz.1.2.le⟩ hz.2 with ⟨i, hi, hev⟩ | ⟨hzo, hev⟩
      · exact (((hF i).differentiableAt isOpen_ball hi).div ((hZ i).differentiableAt isOpen_ball hi)
          (hGball i z hi fun e => hz.2 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))).1
          ).congr_of_eventuallyEq (hev.mono fun y hy => hy.2)
      · have hopen : ∀ᶠ y in 𝓝 z, y ∈ quadrant \ ⋃ i, closedBall (p i) r := by
          filter_upwards [isOpen_quadrant.mem_nhds hz.1, hev] with y hy hy'
          refine ⟨hy, fun h' => ?_⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 h'
          exact absurd (mem_closedBall.1 hi) (not_le.2 (hy' i))
        refine (hEd.differentiableAt hopen).congr_of_eventuallyEq ?_
        filter_upwards [hopen] with y hy
        exact hGE ⟨⟨hy.1.1.le, hy.1.2.le⟩, fun h' => hy.2
          (iUnion_mono (fun i => ball_subset_closedBall) h')⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      rw [← tendsto_norm_atTop_iff_cobounded]
      have hc : closure (ball (p i) ρ) ∈ 𝓝 (q i) :=
        mem_of_superset (isOpen_ball.mem_nhds (hqρ i)) subset_closure
      have hFp : 0 < ‖F i (q i)‖ :=
        norm_pos_iff.2 (hF0 i _ (mem_closedBall.2 (mem_ball.1 (hqρ i)).le))
      have h1 : Tendsto (fun y => ‖Z i y‖) (𝓝[≠] q i) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := ((hZ i).continuousOn.continuousAt hc).norm.tendsto
          rw [hq0 i, norm_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hqρ i))] with y hy hy'
          exact norm_pos_iff.2 (hZne i y (mem_ball.1 hy').le hy)
      have h2 := Tendsto.pos_mul_atTop hFp
        (((hF i).continuousOn.continuousAt hc).norm.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_inv_nhdsGT_zero.comp h1)
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hqρ i))] with y hy hy'
      simp only [Function.comp_apply, norm_mul, norm_inv, hσ, one_mul, (hGball i y hy' hy).2,
        div_eq_mul_inv]
    · have hx' : (x : ℂ) ∈ closedQuadrant \ ⋃ i, ball (p i) r := by
        refine ⟨⟨by simpa using hx, by simp⟩, fun h => ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact absurd (hρq i (ball_subset_closedBall (hsub i hi))).2 (by simp)
      rw [hGE hx']
      exact hre x hx
    · have hy' : (y : ℂ) * I ∈ closedQuadrant \ ⋃ i, ball (p i) r := by
        refine ⟨⟨by simp, by simpa using hy⟩, fun h => ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact absurd (hρq i (ball_subset_closedBall (hsub i hi))).1 (by simp)
      rw [hGE hy']
      exact him y hy
    · refine hlim.congr' ?_
      filter_upwards [mem_inf_of_left ((isCompact_iUnion fun i =>
        isCompact_closedBall (p i) r).compl_mem_cocompact),
        mem_inf_of_right (mem_principal_self closedQuadrant)] with z hz hzq
      rw [hGE ⟨hzq, fun h => hz (iUnion_mono (fun i => ball_subset_closedBall) h)⟩]
  -- the bound outside
  obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ closedQuadrant \ ⋃ i, ball (p i) r, ‖E z‖ ≤ B ∧ ‖(E z)⁻¹‖ ≤ B := by
    obtain ⟨T, hT, hTK⟩ := mem_cocompact.1 ((eventually_inf_principal.1 hKinf) :
      ∀ᶠ z in cocompact ℂ, z ∈ closedQuadrant → ‖E z‖ ≤ K ∧ ‖(E z)⁻¹‖ ≤ K)
    have hD : IsCompact ((closedQuadrant \ ⋃ i, ball (p i) r) ∩ T) :=
      hT.inter_left (isClosed_closedQuadrant.sdiff (isOpen_iUnion fun i => isOpen_ball))
    obtain ⟨B₁, hB₁⟩ := hD.exists_bound_of_continuousOn (hEc.mono inter_subset_left)
    obtain ⟨B₂, hB₂⟩ := hD.exists_bound_of_continuousOn
      ((hEc.inv₀ hE0).mono inter_subset_left)
    refine ⟨max K (max B₁ B₂), fun z hz => ?_⟩
    by_cases hzT : z ∈ T
    · exact ⟨(hB₁ z ⟨hz, hzT⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hB₂ z ⟨hz, hzT⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · exact ⟨(hTK hzT hz.1).1.trans (le_max_left _ _), (hTK hzT hz.1).2.trans (le_max_left _ _)⟩
  refine ⟨q, G, fun i => ⟨hqr i, hq0 i⟩, hGE, hGball, fun i z hz hne => ?_, hfree, ?_, ?_⟩
  · exact lt_of_lt_of_le (lt_add_of_le_of_pos (le_max_left R 0) one_pos) (hbig i z hz hne)
  · -- large values
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop
      (max B (2 * C₁ / ε₂)))] with w hw
    have hw0 : 0 < ‖w‖ := lt_of_le_of_lt (le_trans (by positivity) (le_max_right _ _)) hw
    have hwF : C₁ / ‖w‖ ≤ ε₂ / 2 := by
      have := ((le_max_right B _).trans_lt hw).le
      rw [div_le_iff₀ hε₂] at this
      rw [div_le_iff₀ hw0]
      linarith
    have hdiff : ∀ i, DiffContOnCl ℂ (fun y => Z i y - (σ / w) * F i y) (ball (p i) r) :=
      fun i => ((hZ i).sub ((hF i).const_smul (σ / w))).mono (hsub i)
    choose y hyr hy0 hyd hyu using fun i => hz i _ (hdiff i) fun z hzr => by
      have h1 := hsphere i z hzr
      have h2 : ‖σ / w * F i z‖ ≤ C₁ / ‖w‖ := by
        rw [norm_mul, norm_div, hσ, div_mul_eq_mul_div, one_mul]
        gcongr
        exact (hCF i z (mem_closedBall.2 ((mem_sphere.1 hzr).le.trans hrρ.le))).1.trans
          (le_max_left _ _)
      calc ‖Z i z - σ / w * F i z - g i z‖ = ‖(Z i z - g i z) - σ / w * F i z‖ := by ring_nf
        _ ≤ ‖Z i z - g i z‖ + ‖σ / w * F i z‖ := norm_sub_le _ _
        _ ≤ ε' i := by linarith [hle i]
    have hsubset : {z ∈ quadrant \ ↑S | σ * G z = w} ⊆ range y := by
      rintro z ⟨⟨hzq, hzS⟩, hzw⟩
      by_cases h : ∃ i, z ∈ ball (p i) r
      · obtain ⟨i, hi⟩ := h
        have hne : z ≠ q i := fun e => hzS (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        obtain ⟨hZ0, hGz⟩ := hGball i z (hsub i hi) hne
        refine ⟨i, (hyu i z (mem_closedBall.2 (mem_ball.1 hi).le) ?_).symm⟩
        rw [hGz] at hzw
        rw [← hzw]
        have hF' := hF0 i z (mem_closedBall.2 (mem_ball.1 (hsub i hi)).le)
        field_simp
        ring
      · push Not at h
        have hzo : z ∈ closedQuadrant \ ⋃ i, ball (p i) r := ⟨⟨hzq.1.le, hzq.2.le⟩, fun h' =>
          (mem_iUnion.1 h').elim h⟩
        have : ‖w‖ ≤ B := by rw [← hzw, hGE hzo, norm_mul, hσ, one_mul]; exact (hB z hzo).1
        linarith [(le_max_left B (2 * C₁ / ε₂)).trans_lt hw]
    refine ⟨(finite_range y).subset hsubset, (ncard_le_ncard hsubset (finite_range y)).trans ?_⟩
    rw [← image_univ]
    exact (ncard_image_le finite_univ).trans (by simp)
  · -- small values
    have hδ : 0 < min R₁ (max B 1)⁻¹ := lt_min hR₁ (inv_pos.2 (lt_max_of_lt_right one_pos))
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with w hw
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨⟨hzq, hzS⟩, hzw⟩
    have hwn : ‖G z‖ < min R₁ (max B 1)⁻¹ := by
      have h := mem_ball_zero_iff.1 hw
      rwa [← hzw, norm_mul, hσ, one_mul] at h
    by_cases h : ∃ i, z ∈ ball (p i) r
    · obtain ⟨i, hi⟩ := h
      exact absurd (hwn.trans_le (min_le_left _ _)) (not_lt.2 (hbig i z hi fun e =>
        hzS (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    · push Not at h
      have hzo : z ∈ closedQuadrant \ ⋃ i, ball (p i) r := ⟨⟨hzq.1.le, hzq.2.le⟩, fun h' =>
        (mem_iUnion.1 h').elim h⟩
      rw [hGE hzo] at hwn
      have h1 := (hB z hzo).2.trans (le_max_left B 1)
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.2 (hE0 z hzo)) (lt_max_of_lt_right one_pos)] at h1
      linarith [hwn.trans_le (min_le_right _ _)]

end FloerAnalysis.Link

end
