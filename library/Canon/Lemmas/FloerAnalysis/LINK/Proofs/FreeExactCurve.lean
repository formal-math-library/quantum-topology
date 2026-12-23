/-
A disc near pairs has the function of the shape.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeExactQuotient
import Canon.Lemmas.FloerAnalysis.LINK.FreeGluedFunction
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeCurveFunctions

/-!
# Discs near pairs have the function of the shape

Let a disc of a model of a small free pair, read on the quadrant, be near pairs at the crossings
of a disc of the diagram, never through the centre and seldom through points near the centres of
the two circles.  For small parameters its inner value off the crossings, continued by the
product over the sum, is then the quotient of the shape with poles near the crossings, and it
starts at the point at which it ends.

## Main results

* `FloerAnalysis.Link.FreeSetup.exists_quotient_of_near_pairs`: the function.
-/

open Set Filter Metric Topology Complex Bornology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}

open Classical in
/-- **The function of a disc near pairs.** -/
theorem FreeSetup.exists_quotient_of_near_pairs (S : FreeSetup P A J j₀)
    {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {c : ℕ} {p : Fin c → ℂ}
    (hp : Function.Injective p) (hq : ∀ i, p i ∈ quadrant) {g : Fin c → ℂ → ℂ}
    (hg : ∀ i, AnalyticAt ℂ (g i) (p i)) (hg0 : ∀ i, g i (p i) = 0)
    (hg1 : ∀ i, deriv (g i) (p i) ≠ 0) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ U ∈ 𝓝 p, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ρ ∧ ∃ ε > 0,
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (η : ℝ) (h : IsFreeScale τ (t ^ 40)) (χ : P.D.Surface → ℝ) (β : ℝ → ℝ)
        (A' : AnalyticData (freePairData S.target S.disjoint h).addPair)
        (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
          (SymmetricProductSpace P.D.Surface (P.D.d + 1))),
        IsFreeNeckModel S τ η O O' t h χ β A' J' →
        ∀ (x y : P.D.Generator) (a' a : Bool)
          (φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
            (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
            (freeGenerators S.target S.disjoint h (x, a')).1
            (freeGenerators S.target S.disjoint h (y, a)).1),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
          (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
          (freeGenerators S.target S.disjoint h (x, a')).1
          (freeGenerators S.target S.disjoint h (y, a)).1 φ,
        ∀ nA nB : ℕ, nA + nB ≤ c →
        (∀ᶠ w in 𝓝 (-I / (τ : ℂ)), {z ∈ closedQuadrant | freePoint S.coord (t ^ 40) w ∈
            points (diskExtension u (quadrantDisc z))}.Finite ∧
          {z ∈ closedQuadrant | freePoint S.coord (t ^ 40) w ∈
            points (diskExtension u (quadrantDisc z))}.ncard ≤ nA) →
        (∀ᶠ w in 𝓝 ((τ : ℂ) * I), {z ∈ closedQuadrant | freePoint S.coord (t ^ 40) w ∈
            points (diskExtension u (quadrantDisc z))}.Finite ∧
          {z ∈ closedQuadrant | freePoint S.coord (t ^ 40) w ∈
            points (diskExtension u (quadrantDisc z))}.ncard ≤ nB) →
        (∀ z ∈ closedQuadrant, S.coord.point 0 ∉ points (diskExtension u (quadrantDisc z))) →
        IsNearPairs S O t (fun z => diskExtension u (quadrantDisc z)) p g ρ r ε →
        a' = a ∧ ∃ (q : Fin c → ℂ) (X : Fin (2 * c) → ℝ) (C : ℝ), q ∈ U ∧
          (∀ i, dist (q i) (p i) < r) ∧
          (∀ z ∈ closedQuadrant,
            freePoly (innerWeight a τ) X z = 0 ↔ z ∈ Finset.univ.image q) ∧
          (∀ z ∈ closedQuadrant \ ⋃ i, ball (p i) r,
            freePoly (innerWeight a τ) X z ≠ 0 ∧
            scaledInnerValue S.coord t (diskExtension u (quadrantDisc z)) =
              innerQuotient a τ X z) ∧
          (2 * t ≤ C⁻¹ ∧ t * C ≤ 1 ∧ C * t ^ 40 < t ^ 20) ∧
          ∀ i, ∀ z ∈ ball (p i) ρ,
            (C⁻¹ * t ^ 40 ≤ ‖(discValues S.coord 1 (diskExtension u (quadrantDisc z))).prod‖ ∧
              ‖(discValues S.coord 1 (diskExtension u (quadrantDisc z))).prod‖ ≤ C * t ^ 40) ∧
            (freePoly (innerWeight a τ) X z = 0 →
              pairSum β (discValues S.coord 1 (diskExtension u (quadrantDisc z))) = 0) ∧
            (discValues S.coord 1 (diskExtension u (quadrantDisc z))).prod *
                freePoly (innerWeight a τ) X z =
              (t ^ 40 : ℝ) * innerSign a *
                pairSum β (discValues S.coord 1 (diskExtension u (quadrantDisc z))) *
                freePoly (innerWeight a τ) X (-z) := by
  filter_upwards [eventually_all.2 fun a : Bool => exists_eq_innerQuotient hp hq a,
    self_mem_nhdsWithin] with τ hexA (hτ : 0 < τ)
  intro U hU
  have hex : ∀ᶠ q in 𝓝 p, q ∈ U ∧ _ := Eventually.and hU (eventually_all.2 hexA)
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
  filter_upwards [exists_glued_free_function hp hq hg hg0 hg1, exists_bound_product hp hq hg hg0 hg1,
    hball, hsep, self_mem_nhdsWithin] with ρ hglue hbound hρq hρs (hρ : 0 < ρ)
  set K : ℝ := 2 + 2 / |τ| + 2 * |τ| with hK
  obtain ⟨C₀, hC₀⟩ := hbound K
  set C := max C₀ 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  set R : ℝ := τ⁻¹ + τ + 1 with hR
  have hτne : τ ≠ 0 := hτ.ne'
  have hgl := eventually_all.2 fun a : Bool =>
    (hglue (if a then -τ else τ) (by cases a <;> simp [hτne])).choose_spec R
  obtain ⟨d, hd, hdT⟩ := Metric.eventually_nhds_iff.1 hex
  filter_upwards [hC₀, hgl, Ioo_mem_nhdsGT (lt_min hρ hd)] with r hCr hgA ⟨hr, hrρd⟩
  obtain ⟨hrρ, hrd⟩ := lt_min_iff.1 hrρd
  refine ⟨hrρ, ?_⟩
  obtain ⟨ε₀, hε₀, hCε⟩ := hCr
  choose εA hεA hgA using hgA
  refine ⟨min ε₀ (min (εA true) (εA false)), lt_min hε₀ (lt_min (hεA true) (hεA false)), ?_⟩
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * t ≤ C⁻¹ ∧ t * C ≤ 1 ∧ C * t ^ 20 < 1 := by
    have h1 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul C)).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun t : ℝ => C * t ^ 20) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul (continuous_id.pow 20)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    filter_upwards [h1.eventually_le_const (inv_pos.2 (lt_max_of_lt_right one_pos)),
      h2.eventually_le_const one_pos, h3.eventually_lt_const one_pos] with t a b c
    exact ⟨a, b, c⟩
  filter_upwards [hsmall] with t ⟨htC1, htC2, htC3⟩
  intro η h χ β A' J' hM x y a' a φ u hu nA nB hn hA hB hcentre hnear
  set V : ℂ → SymmetricProductSpace P.D.Surface (P.D.d + 1) :=
    fun z => diskExtension u (quadrantDisc z) with hV
  set Ω : Set ℂ := closedQuadrant \ ⋃ i, ball (p i) r with hΩ
  set E : ℂ → ℂ := fun z => scaledInnerValue S.coord t (V z) with hE
  set F : ℂ → ℂ := fun z => (discValues S.coord 1 (V z)).prod / (t ^ 40 : ℝ) with hF
  set Z : ℂ → ℂ := fun z => pairSum β (discValues S.coord 1 (V z)) with hZ
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have hl : (0 : ℝ) < t ^ 40 := pow_pos ht _
  have hl0 : ((t ^ 40 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hρr : ∀ i, ball (p i) r ⊆ ball (p i) ρ := fun i => ball_subset_ball hrρ.le
  have hρc : ∀ i, closedBall (p i) ρ ⊆ closedQuadrant := fun i z hz =>
    ⟨(hρq i hz).1.le, (hρq i hz).2.le⟩
  have hVc : ContinuousOn V closedQuadrant := continuousOn_diskExtension_quadrantDisc u
  obtain ⟨hVlow, hVup, hV0⟩ := diskExtension_quadrantDisc_mem hu.2.1
  have hzero : ∀ (s : Multiset P.D.Surface) (b : P.D.Surface), b ∈ (S.coord.coord 0).source →
      S.coord.coord 0 b = 0 → b ∈ s → S.coord.point 0 ∈ s := fun s b hb h0 hbs => by
    rwa [show S.coord.point 0 = b by
      rw [← (S.coord.coord 0).left_inv (S.coord.point_mem 0), S.coord.coord_point, ← h0,
        (S.coord.coord 0).left_inv hb]]
  -- the inner value
  have hinner : ∀ z ∈ Ω, ∃ b ∈ points (V z), b ∈ (S.coord.coord 0).source ∧
      E z = S.coord.coord 0 b / (t ^ 40 : ℝ) := fun z hz => by
    obtain ⟨b, hb, hb7, -, hiv, -⟩ := exists_inner_point S.target ht ht1
      (hnear.countP_inner z hz) (hnear.norm_inner_le z hz)
    exact ⟨b, hb, hb7.1, hiv⟩
  have hE0 : ∀ z ∈ Ω, E z ≠ 0 := fun z hz h0 => by
    obtain ⟨b, hb, hbs, hEb⟩ := hinner z hz
    rw [hEb, div_eq_zero_iff] at h0
    exact hcentre z hz.1 (hzero _ b hbs (h0.resolve_right hl0) hb)
  have hEc : ContinuousOn E Ω := fun z hz =>
    (continuousAt_scaledInnerValue S.target ht ht1 (hnear.countP_inner z hz)
      (hnear.norm_inner_le z hz)).comp_continuousWithinAt ((hVc z hz.1).mono sdiff_subset)
  have hEd : DifferentiableOn ℂ E (quadrant \ ⋃ i, closedBall (p i) r) := by
    have hsub : quadrant \ ⋃ i, closedBall (p i) r ⊆ Ω := fun z hz =>
      ⟨⟨hz.1.1.le, hz.1.2.le⟩,
        fun hm => hz.2 (iUnion_mono (fun i => ball_subset_closedBall) hm)⟩
    exact hM.differentiableOn_quadrant_value hu
      (isOpen_quadrant.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall))
      sdiff_subset (fun z hz => hnear.countP_inner z (hsub hz))
      (fun z hz => hnear.norm_inner_le z (hsub hz))
  have haxis : ∀ z ∈ closedQuadrant, z.re = 0 ∨ z.im = 0 → z ∈ Ω := fun z hz hax => by
    refine ⟨hz, fun hm => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    have := hρq i (ball_subset_closedBall (hρr i hi))
    rcases hax with h' | h'
    · exact this.1.ne' h'
    · exact this.2.ne' h'
  set σ := innerSign a with hσ
  set τ' : ℝ := if a then -τ else τ with hτ'
  have hσn : ‖σ‖ = 1 := by cases a <;> simp [hσ, innerSign]
  have hre : ∀ w : ℝ, 0 ≤ w → 2 * (σ * E w).im + τ' * (normSq (σ * E w) - 1) = 0 := fun w hw => by
    have hwq : (w : ℂ) ∈ closedQuadrant := ⟨by simpa using hw, by simp⟩
    have hwΩ := haxis _ hwq (Or.inr (by simp))
    have hs := (scaledInnerValue_mem_spheres (h := h) ht ht1 (hnear.countP_inner _ hwΩ)
      (hnear.norm_inner_le _ hwΩ)).1 (hVlow _ hwq (by simp))
    have := (mem_sphere_lower_iff hτne).1 hs
    cases a <;> simp [hσ, hτ', innerSign, hE, hV] <;> linarith
  have him : ∀ w : ℝ, 0 ≤ w →
      normSq (σ * E (w * I)) - 2 * τ' * (σ * E (w * I)).im = 1 := fun w hw => by
    have hwq : (w : ℂ) * I ∈ closedQuadrant := ⟨by simp, by simpa using hw⟩
    have hwΩ := haxis _ hwq (Or.inl (by simp))
    have hs := (scaledInnerValue_mem_spheres (h := h) ht ht1 (hnear.countP_inner _ hwΩ)
      (hnear.norm_inner_le _ hwΩ)).2 (hVup _ hwq (by simp))
    have := (mem_sphere_upper_iff τ).1 hs
    cases a <;> simp [hσ, hτ', innerSign, hE, hV] <;> linarith
  -- the end
  have hgen : ∀ (x₀ : P.D.Generator) (b : Bool),
      (points (freeGenerators S.target S.disjoint h (x₀, b) :
        SymmetricProductSpace P.D.Surface (P.D.d + 1))).countP
          (· ∈ coordDisc S.coord (t ^ 6)) = 1 ∧
      ∀ e ∈ points (freeGenerators S.target S.disjoint h (x₀, b) :
        SymmetricProductSpace P.D.Surface (P.D.d + 1)),
        e ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 e‖ ≤ t ^ 26 := fun x₀ b => by
    set e : ℂ := if b then -1 else 1 with he
    have he1 : ‖e‖ = 1 := by rw [he]; split_ifs <;> simp
    have htar : ((t ^ 40 : ℝ) : ℂ) * e ∈ (S.coord.coord 0).target :=
      (h.sphere_mem_target S.target).1 _ ((mem_both_iff h.ne_zero).2 (by
        rw [he]; cases b <;> simp)).1
    have hn : ‖S.coord.coord 0 (freePoint S.coord (t ^ 40) e)‖ = t ^ 40 := by
      rw [freePoint, (S.coord.coord 0).right_inv htar, norm_mul, he1, mul_one, norm_real,
        Real.norm_of_nonneg hl.le]
    have hout : ∀ q ∈ points (x₀ : SymmetricProductSpace P.D.Surface P.D.d),
        q ∉ (S.coord.coord 0).source := fun q hq hs => by
      obtain ⟨f, hf, hfx⟩ := x₀.2.1
      rw [← hfx] at hq
      obtain ⟨i, rfl⟩ := mem_points_mk.1 hq
      exact notMem_of_mem_source S.disjoint hs (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hf i⟩)))
    have hin : freePoint S.coord (t ^ 40) e ∈ coordDisc S.coord (t ^ 6) :=
      ⟨(S.coord.coord 0).map_target htar, mem_ball_zero_iff.2
        (hn.trans_lt (pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)))⟩
    rw [coe_freeGenerators, points_appendPoint, ← he, Multiset.countP_cons_of_pos _ hin,
      Multiset.countP_eq_zero.2 fun q hq hd => hout q hq hd.1]
    refine ⟨rfl, fun q hq hd => ?_⟩
    rcases Multiset.mem_cons.1 hq with rfl | hq
    · exact hn.trans_le (pow_le_pow_of_le_one ht.le ht1.le (by norm_num))
    · exact absurd hd.1 (hout q hq)
  have hEgen : ∀ b : Bool, (if b then (-1 : ℂ) else 1) = innerSign b := fun b => rfl
  have hlim : Tendsto (fun z => σ * E z) (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 1) := by
    have hEy := ((continuousAt_scaledInnerValue S.target ht ht1 (hgen y a).1
      (hgen y a).2).tendsto.comp (tendsto_diskExtension_quadrantDisc hu.2.1)).const_mul σ
    rw [scaledInnerValue_freeGenerators (S := S) (h := h) y a
      (pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)), hEgen] at hEy
    have h1 : σ * innerSign a = 1 := by cases a <;> simp [hσ, innerSign]
    rw [h1] at hEy
    exact hEy
  -- the balls
  have h2 : ∀ i, ∀ z ∈ closedBall (p i) ρ,
      (points (V z)).countP (· ∈ coordDisc S.coord 1) = 2 := hnear.countP_pair
  have hann : ∀ i z, r ≤ dist z (p i) → dist z (p i) ≤ ρ →
      z ∈ Ω ∧ ‖Z z - g i z‖ ≤ min ε₀ (min (εA true) (εA false)) ∧ F z = E z * Z z := by
    intro i z h1 hz
    have hzΩ : z ∈ Ω := ⟨hρc i (mem_closedBall.2 hz), fun hm => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      rcases eq_or_ne i j with rfl | hij
      · exact (mem_ball.1 hj).not_ge h1
      · linarith [hρs i j hij, dist_triangle_left (p i) (p j) z, mem_ball.1 (hρr j hj)]⟩
    obtain ⟨e, he, he1, he6, -, hZe, hFe⟩ := hM.pair_values (hnear.countP_inner z hzΩ)
      (hnear.norm_inner_le z hzΩ) (h2 i z (mem_closedBall.2 hz))
    exact ⟨hzΩ, by
      simp only [hZ, hZe]
      exact hnear.near i z h1 hz e he he1 he6, by
      simp only [hF, hZ, hE, hZe]
      exact hFe⟩
  have hFc : ∀ i, ContinuousOn F (closedBall (p i) ρ) := fun i z hz =>
    ((continuousAt_discValues_comp (g := Multiset.prod) (G := fun q => q.1 * q.2)
      (fun a b => by simp) (h2 i z hz) (hnear.notMem_circle i z hz)
      fun a _ b _ => (continuous_fst.mul continuous_snd).continuousAt).comp_continuousWithinAt
        ((hVc z (hρc i hz)).mono (hρc i))).div_const _
  have hFd : ∀ i, DifferentiableOn ℂ F (ball (p i) ρ) := fun i =>
    (hM.differentiableOn_quadrant_prod hu isOpen_ball
      (ball_subset_closedBall.trans (hρq i))
      (fun z hz => h2 i z (ball_subset_closedBall hz))
      (fun z hz => hnear.notMem_circle i z (ball_subset_closedBall hz))).div_const _
  have hFdc : ∀ i, DiffContOnCl ℂ F (ball (p i) ρ) := fun i =>
    ⟨hFd i, by rw [closure_ball (p i) hρ.ne']; exact hFc i⟩
  have hF0 : ∀ i, ∀ z ∈ closedBall (p i) ρ, F z ≠ 0 := fun i z hz h0 => by
    rw [hF, div_eq_zero_iff] at h0
    obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 (h0.resolve_right hl0))
    obtain ⟨hbp, hbd⟩ := Multiset.mem_filter.1 hb
    exact hcentre z (hρc i hz) (hzero _ b hbd.1 hb0 hbp)
  have hKax : ∀ z ∈ closedQuadrant, z.re = 0 ∨ z.im = 0 → ‖E z‖ ≤ K ∧ ‖(E z)⁻¹‖ ≤ K := by
    intro z hz hax
    have hzΩ := haxis z hz hax
    have hs := scaledInnerValue_mem_spheres (h := h) ht ht1 (hnear.countP_inner _ hzΩ)
      (hnear.norm_inner_le _ hzΩ)
    rcases hax with hr0 | hi0
    · exact norm_edge_le hτne (Or.inr ((mem_sphere_upper_iff τ).1 (hs.2 (hVup z hz hr0))))
    · exact norm_edge_le hτne (Or.inl ((mem_sphere_lower_iff hτne).1 (hs.1 (hVlow z hz hi0))))
  have hKinf : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 closedQuadrant, ‖E z‖ ≤ K ∧ ‖(E z)⁻¹‖ ≤ K := by
    have hl' := hlim.norm
    rw [norm_one] at hl'
    simp only [norm_mul, hσn, one_mul] at hl'
    have hK2 : 2 ≤ K := by
      have : 0 ≤ 2 / |τ| + 2 * |τ| := by positivity
      rw [hK]; linarith
    filter_upwards [hl'.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
      hl'.eventually_lt_const one_lt_two] with z h1 h2
    refine ⟨h2.le.trans hK2, le_trans ?_ hK2⟩
    rw [norm_inv, inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hCb : ∀ i, ∀ z ∈ closedBall (p i) ρ,
      C⁻¹ * t ^ 40 ≤ ‖(discValues S.coord 1 (V z)).prod‖ ∧
        ‖(discValues S.coord 1 (V z)).prod‖ ≤ C * t ^ 40 := by
    intro i z hz
    obtain ⟨hle, hinv⟩ := hCε E (fun _ => F) (fun _ => Z) hEc hEd hE0 hKax hKinf hFdc hF0
      (fun i z h1 h2 => ⟨((hann i z h1 h2).2.1).trans (min_le_left _ _), (hann i z h1 h2).2.2⟩)
      i z hz
    have hpos : 0 < ‖F z‖ := norm_pos_iff.2 (hF0 i z hz)
    have hle' := hle.trans (le_max_left C₀ 1)
    have hinv' : ‖F z‖⁻¹ ≤ C := norm_inv (F z) ▸ hinv.trans (le_max_left C₀ 1)
    have hnF : ‖F z‖ = ‖(discValues S.coord 1 (V z)).prod‖ / t ^ 40 := by
      rw [hF, norm_div, norm_real, Real.norm_of_nonneg hl.le]
    rw [hnF] at hle' hpos hinv'
    refine ⟨?_, (div_le_iff₀ hl).1 hle'⟩
    have := inv_le_of_inv_le₀ hpos hinv'
    rwa [le_div_iff₀ hl] at this
  have hZd : ∀ i, DiffContOnCl ℂ Z (ball (p i) ρ) := fun i => by
    refine ⟨hM.differentiableOn_quadrant_pairSum hu isOpen_ball
      (ball_subset_closedBall.trans (hρq i))
      (fun z hz => h2 i z (ball_subset_closedBall hz))
      (fun z hz => hnear.notMem_circle i z (ball_subset_closedBall hz))
      (fun z hz => hnear.others_mem i z (ball_subset_closedBall hz)) htC1 htC2
      (fun z hz => (hCb i z (ball_subset_closedBall hz)).1)
      (fun z hz => (hCb i z (ball_subset_closedBall hz)).2), ?_⟩
    rw [closure_ball (p i) hρ.ne']
    intro z hz
    have hβc : ∀ q : ℂ × ℂ, ContinuousAt (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) q := fun q => by
      have : (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) =
          fun q => (β ‖q.2‖ : ℂ) * q.1 + (β ‖q.1‖ : ℂ) * q.2 := funext fun q => pairSum_pair β _ _
      rw [this]
      have hb := hM.contDiff_beta.continuous
      fun_prop
    exact (continuousAt_discValues_comp (g := pairSum β) (G := fun q => pairSum β {q.1, q.2})
      (fun a b => rfl) (h2 i z hz) (hnear.notMem_circle i z hz)
      fun a _ b _ => hβc (a, b)).comp_continuousWithinAt ((hVc z (hρc i hz)).mono (hρc i))
  -- the glued function
  obtain ⟨-, q, G, hqp, hGE, hGball, hbig, hfree, hI, h0⟩ :=
    hgA a σ E (fun _ => F) (fun _ => Z) (fun _ => Z) hσn hEc hEd hE0 hre him hlim hFdc hF0 hZd
      fun i z h1 h2 => ⟨(hann i z h1 h2).2.1.trans ((min_le_right _ _).trans
        (by cases a <;> simp)), (hann i z h1 h2).2.2, rfl⟩
  have hqd : dist q p < d :=
    (dist_pi_lt_iff hd).2 fun i => (hqp i).1.trans hrd
  obtain ⟨hqU, hqA⟩ := hdT hqd
  -- the preimages near the two centres
  have hsub : ∀ k₀ : ℂ, ‖k₀‖ < R → ∀ᶠ w in 𝓝 k₀,
      {z ∈ quadrant \ ↑(Finset.univ.image q) | G z = w} ⊆
        {z ∈ closedQuadrant | freePoint S.coord (t ^ 40) w ∈ points (V z)} := by
    intro k₀ hk
    filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds hk)]
      with w (hw : ‖w‖ < R)
    rintro z ⟨⟨hzq, hzi⟩, rfl⟩
    have hzc : z ∈ closedQuadrant := ⟨hzq.1.le, hzq.2.le⟩
    have hzΩ : z ∈ Ω := ⟨hzc, fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      refine (hbig i z hi fun hz => hzi ?_).not_ge hw.le
      simp [hz]⟩
    obtain ⟨b, hb, hbs, hEb⟩ := hinner z hzΩ
    refine ⟨hzc, ?_⟩
    rwa [hGE hzΩ, hEb, freePoint, mul_div_cancel₀ _ hl0, (S.coord.coord 0).left_inv hbs]
  have hAk : ‖-I / (τ : ℂ)‖ < R := by
    rw [norm_div, norm_neg, norm_I, norm_real, Real.norm_of_nonneg hτ.le, one_div]
    linarith
  have hBk : ‖(τ : ℂ) * I‖ < R := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hτ.le]
    linarith [inv_pos.2 hτ]
  have hA' := ((hsub _ hAk).and hA).mono fun w hw =>
    And.intro (hw.2.1.subset hw.1) ((ncard_le_ncard hw.1 hw.2.1).trans hw.2.2)
  have hB' := ((hsub _ hBk).and hB).mono fun w hw =>
    And.intro (hw.2.1.subset hw.1) ((ncard_le_ncard hw.1 hw.2.1).trans hw.2.2)
  obtain ⟨hG0, X, hX, hGX⟩ := hqA a G nA nB hfree hn hI h0 hA' hB'
  refine ⟨?_, q, X, C, hqU, fun i => (hqp i).1, hX, fun z hz => ?_, ⟨htC1, htC2, ?_⟩,
    fun i z hz => ⟨hCb i z (ball_subset_closedBall hz), ?_⟩⟩
  · have h00 : (0 : ℂ) ∈ Ω := haxis 0 ⟨le_rfl, le_rfl⟩ (Or.inl rfl)
    rw [hGE h00, hE, hV] at hG0
    simp only [hV0] at hG0
    rw [scaledInnerValue_freeGenerators (S := S) (h := h) x a'
      (pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num))] at hG0
    revert hG0
    cases a' <;> cases a <;> norm_num [innerSign]
  · have hzq : z ∉ Finset.univ.image q := fun hm => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
      exact hz.2 (mem_iUnion.2 ⟨i, (hqp i).1⟩)
    exact ⟨fun h0 => hzq ((hX z hz.1).1 h0),
      (hGE hz).symm.trans (hGX ⟨hz.1, fun hm => hzq (Finset.mem_coe.1 hm)⟩)⟩
  · calc C * t ^ 40 = C * t ^ 20 * t ^ 20 := by ring
      _ < 1 * t ^ 20 := mul_lt_mul_of_pos_right htC3 (pow_pos ht _)
      _ = t ^ 20 := one_mul _
  · have hzc : z ∈ closedQuadrant := hρc i (ball_subset_closedBall hz)
    have hmem : z ∈ Finset.univ.image q ↔ z = q i := by
      refine ⟨fun hm => ?_, fun h => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hm
      by_contra hne
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      linarith [hρs i j hij, dist_triangle_left (p i) (p j) (q j), mem_ball.1 hz,
        mem_ball.1 (hρr j (mem_ball.2 (hqp j).1))]
    rcases eq_or_ne z (q i) with rfl | hne
    · have hP := (hX _ hzc).2 (hmem.2 rfl)
      have hZ0 : pairSum β (discValues S.coord 1 (V (q i))) = 0 := (hqp i).2
      exact ⟨fun _ => hZ0, by rw [hP, hZ0]; ring⟩
    · have hP : freePoly (innerWeight a τ) X z ≠ 0 := fun h0 => hne (hmem.1 ((hX z hzc).1 h0))
      obtain ⟨hZne, hGz⟩ := hGball i z hz hne
      rw [hGX ⟨hzc, fun hm => hne (hmem.1 (Finset.mem_coe.1 hm))⟩, innerQuotient_eq,
        freeQuotient, mul_div_assoc', div_eq_div_iff hP hZne, hF, hZ] at hGz
      refine ⟨fun h0 => absurd h0 hP, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hl0] at hGz
      rw [← hGz]
      ring

end FloerAnalysis.Link

end
