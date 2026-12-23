/-
Bicollars of piecewise regular spheres in space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.Inversion
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Bicollars of piecewise regular spheres in space

A compact sphere in space is covered by finitely many closed pieces, each with a smooth function,
so that near each of its points the functions of the pieces there are nonnegative on it and one of
them vanishes, and one vector raises all of them.  Then straight segments along a smooth field of
such vectors form a bicollar; any number of pieces may meet at a point.

* `KneserMilnor.exists_bicollar_of_rising`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff NNReal

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type*} [Finite κ] {g : κ → E3 → ℝ} {K : κ → Set E3} {C : Set E3}

/-- Near each point of the sphere short segments along a rising field do not meet. -/
private theorem exists_nhds_injOn_segments (hg : ∀ k, ContDiff ℝ 1 (g k)) {X : E3 → E3}
    (hX : ContDiff ℝ 1 X) {x : E3}
    (hX0 : ∀ k, x ∈ K k → 0 < fderiv ℝ (g k) x (X x))
    (hzero : ∀ᶠ y in 𝓝[C] x, (∀ k, x ∈ K k → 0 ≤ g k y) ∧ ∃ k, x ∈ K k ∧ g k y = 0) :
    ∃ U ∈ 𝓝 ((x, (0 : ℝ))), InjOn (fun p : E3 × ℝ => p.1 + p.2 • X p.1) (U ∩ C ×ˢ univ) := by
  classical
  -- all functions at the point rise along vectors near the field
  have hpair : ∀ᶠ p : E3 × E3 in 𝓝 (x, X x), ∀ k, x ∈ K k → 0 < fderiv ℝ (g k) p.1 p.2 := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : x ∈ K k
    · have hc : Continuous fun p : E3 × E3 => fderiv ℝ (g k) p.1 p.2 :=
        (((hg k).continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
      exact ((hc.tendsto _).eventually_const_lt (hX0 k hk)).mono fun p hp _ => hp
    · exact Eventually.of_forall fun p h => absurd h hk
  rw [nhds_prod_eq] at hpair
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hpair
  obtain ⟨L, V, hV, hLip⟩ := hX.contDiffAt.exists_lipschitzOnWith (x := x)
  obtain ⟨η, hη, hηQ⟩ := Metric.eventually_nhds_iff.1 hQ
  rw [eventually_nhdsWithin_iff] at hzero
  obtain ⟨r, hr, hrx⟩ := Metric.eventually_nhds_iff.1
    (hP.and (hzero.and ((hX.continuous.tendsto x).eventually (ball_mem_nhds (X x) (half_pos hη)))
      |>.and (eventually_of_mem hV fun y hy => hy)))
  set M := ‖X x‖ + η
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) hη.le
  -- a time so short that neither the Lipschitz constant nor the length of the field matter
  obtain ⟨ε, hε, hεL, hεM⟩ : ∃ ε > (0 : ℝ), ε * L ≤ 1 / 2 ∧ ε * L * (2 * M) < η / 2 := by
    refine ⟨min (1 / (2 * ((L : ℝ) + 1))) (η / 4 / ((L + 1) * (2 * M + 1))),
      lt_min (by positivity) (by positivity), ?_, ?_⟩
    · calc _ ≤ 1 / (2 * ((L : ℝ) + 1)) * L := by gcongr; exact min_le_left _ _
        _ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    · calc _ ≤ η / 4 / ((L + 1) * (2 * M + 1)) * L * (2 * M) := by
            gcongr; exact min_le_right _ _
        _ ≤ η / 4 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg L.coe_nonneg hM, L.coe_nonneg]
        _ < η / 2 := by linarith
  refine ⟨ball x r ×ˢ ball 0 ε, prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds 0 hε), ?_⟩
  rintro ⟨a, s⟩ ⟨⟨ha, hs⟩, haC, -⟩ ⟨b, t⟩ ⟨⟨hb, ht⟩, hbC, -⟩ (hab : a + s • X a = b + t • X b)
  obtain ⟨hPa, ⟨hza, hXa⟩, haV⟩ := hrx ha
  obtain ⟨hPb, ⟨hzb, hXb⟩, hbV⟩ := hrx hb
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs ht
  have hdiff : b - a = (s - t) • X a + t • (X a - X b) := by
    linear_combination (norm := module) -hab
  have hLab : ‖X a - X b‖ ≤ L * ‖b - a‖ := by
    rw [norm_sub_rev b a]; exact hLip.norm_sub_le haV hbV
  have hsmall : ‖t • (X a - X b)‖ ≤ ε * L * ‖b - a‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul ht.le hLab (norm_nonneg _) hε.le
  have hXaM : ‖X a‖ ≤ M := by
    have h1 := norm_sub_norm_le (X a) (X x)
    rw [dist_eq_norm] at hXa
    linarith
  -- two different points of the sphere on such segments would order all functions strictly
  have hst : s = t := by
    by_contra hne
    set w := (s - t)⁻¹ • (b - a)
    have hσ : (s - t) • w = b - a := smul_inv_smul₀ (sub_ne_zero.2 hne) _
    have hlen : ‖b - a‖ ≤ |s - t| * (2 * M) := by
      have := norm_add_le ((s - t) • X a) (t • (X a - X b))
      rw [← hdiff, norm_smul, Real.norm_eq_abs] at this
      have := mul_le_mul_of_nonneg_left hXaM (abs_nonneg (s - t))
      nlinarith [norm_nonneg (b - a), mul_le_mul_of_nonneg_right hεL (norm_nonneg (b - a))]
    have hwX : dist w (X x) < η := by
      have hw : ‖w - X a‖ ≤ ε * L * (2 * M) := by
        have h1 : w - X a = (s - t)⁻¹ • t • (X a - X b) := by
          simp only [w, hdiff, smul_add, inv_smul_smul₀ (sub_ne_zero.2 hne), add_sub_cancel_left]
        rw [h1, norm_smul, norm_inv, Real.norm_eq_abs,
          inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))]
        calc _ ≤ ε * L * ‖b - a‖ := hsmall
          _ ≤ ε * L * (|s - t| * (2 * M)) := by gcongr
          _ = |s - t| * (ε * L * (2 * M)) := by ring
      calc dist w (X x) ≤ dist w (X a) + dist (X a) (X x) := dist_triangle _ _ _
        _ < η := by rw [dist_eq_norm w]; linarith
    -- along the segment from `a` to `b` the derivative along `w` is positive
    have hmono : ∀ k, x ∈ K k →
        StrictMonoOn (fun τ : ℝ => g k (a + τ • (b - a))) (Icc 0 1) ∧ 0 < s - t ∨
        StrictAntiOn (fun τ : ℝ => g k (a + τ • (b - a))) (Icc 0 1) ∧ s - t < 0 := by
      intro k hk
      have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => g k (a + τ • (b - a)))
          (fderiv ℝ (g k) (a + τ • (b - a)) (b - a)) τ := fun τ => by
        have h1 : HasDerivAt (fun τ : ℝ => a + τ • (b - a)) (b - a) τ := by
          simpa using ((hasDerivAt_id τ).smul_const (b - a)).const_add a
        exact (((hg k).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ h1
      have hc : ContinuousOn (fun τ : ℝ => g k (a + τ • (b - a))) (Icc 0 1) :=
        ((hg k).continuous.comp (by fun_prop)).continuousOn
      have hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ (g k) (a + τ • (b - a)) w := fun τ hτ => by
        have hmem : a + τ • (b - a) ∈ ball x r := (convex_ball x r).segment_subset ha hb
          (by rw [segment_eq_image']; exact ⟨τ, hτ, rfl⟩)
        exact hPQ (hrx hmem).1 (hηQ hwX) k hk
      have hval : ∀ τ : ℝ, fderiv ℝ (g k) (a + τ • (b - a)) (b - a) =
          (s - t) * fderiv ℝ (g k) (a + τ • (b - a)) w := fun τ =>
        (congrArg _ hσ.symm).trans (by rw [map_smul, smul_eq_mul])
      rcases (sub_ne_zero.2 hne).lt_or_gt with h | h
      · refine .inr ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _) hc fun τ hτ => ?_, h⟩
        rw [interior_Icc] at hτ
        rw [(hd τ).deriv, hval]
        exact mul_neg_of_neg_of_pos h (hpos τ (Ioo_subset_Icc_self hτ))
      · refine .inl ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun τ hτ => ?_, h⟩
        rw [interior_Icc] at hτ
        rw [(hd τ).deriv, hval]
        exact mul_pos h (hpos τ (Ioo_subset_Icc_self hτ))
    have h01 : (0 : ℝ) ∈ Icc 0 1 ∧ (1 : ℝ) ∈ Icc 0 1 := by constructor <;> simp
    rcases (sub_ne_zero.2 hne).lt_or_gt with h | h
    · obtain ⟨k, hk, hk0⟩ := (hza haC).2
      rcases hmono k hk with ⟨-, h'⟩ | ⟨hm, -⟩
      · exact lt_asymm h h'
      · have := hm h01.1 h01.2 zero_lt_one
        simp only [zero_smul, add_zero, one_smul, add_sub_cancel, hk0] at this
        exact this.not_ge ((hzb hbC).1 k hk)
    · obtain ⟨k, hk, hk0⟩ := (hzb hbC).2
      rcases hmono k hk with ⟨hm, -⟩ | ⟨-, h'⟩
      · have := hm h01.1 h01.2 zero_lt_one
        simp only [zero_smul, add_zero, one_smul, add_sub_cancel, hk0] at this
        exact this.not_ge ((hza haC).1 k hk)
      · exact lt_asymm h h'
  subst hst
  have h0 : ‖b - a‖ ≤ ε * L * ‖b - a‖ := by
    rw [sub_self, zero_smul, zero_add] at hdiff
    rwa [← hdiff] at hsmall
  have : ‖b - a‖ = 0 := by
    nlinarith [norm_nonneg (b - a), mul_le_mul_of_nonneg_right hεL (norm_nonneg (b - a))]
  rw [Prod.mk.injEq]
  exact ⟨(sub_eq_zero.1 (norm_eq_zero.1 this)).symm, rfl⟩

/-- A compact sphere in space which near each point is the common nonnegative zero of functions
raised together by one vector has a bicollar. -/
theorem exists_bicollar_of_rising (φ : sphere (0 : E3) 1 ≃ₜ C) (hK : ∀ k, IsClosed (K k))
    (hg : ∀ k, ContDiff ℝ 1 (g k))
    (hdir : ∀ x ∈ C, ∃ v, ∀ k, x ∈ K k → 0 < fderiv ℝ (g k) x v)
    (hzero : ∀ x ∈ C, ∀ᶠ y in 𝓝[C] x,
      (∀ k, x ∈ K k → 0 ≤ g k y) ∧ ∃ k, x ∈ K k ∧ g k y = 0) :
    ∃ c : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → E3, IsOpenEmbedding c ∧
      ∀ u, c (u, ⟨0, by simp⟩) = φ u := by
  classical
  have : CompactSpace C := φ.compactSpace
  have hC : IsCompact C := isCompact_iff_compactSpace.2 inferInstance
  -- a smooth field along which every function rises
  let T : E3 → Set E3 := fun y => {v | y ∈ C → ∀ k, y ∈ K k → 0 < fderiv ℝ (g k) y v}
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    (I := 𝓡 3) (M := E3) (t := T)
    (fun y u hu v hv p q hp hq hpq hy k hk => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases hp.eq_or_lt with rfl | hp
      · rw [zero_add] at hpq; simp [hpq, hv hy k hk]
      · exact add_pos_of_pos_of_nonneg (mul_pos hp (hu hy k hk))
          (mul_nonneg hq (hv hy k hk).le))
    fun x => by
      by_cases hx : x ∈ C
      · obtain ⟨v, hv⟩ := hdir x hx
        refine ⟨v, (eventually_all.2 fun k => ?_).mono fun y hy _ => hy⟩
        by_cases hk : x ∈ K k
        · have hc : Continuous fun y => fderiv ℝ (g k) y v :=
            ((hg k).continuous_fderiv one_ne_zero).clm_apply continuous_const
          exact ((hc.tendsto x).eventually_const_lt (hv k hk)).mono fun y hy _ => hy
        · filter_upwards [(hK k).isOpen_compl.mem_nhds hk] with y hy h using absurd h hy
      · refine ⟨0, ?_⟩
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy h using absurd h hy
  have hXd : ContDiff ℝ 1 X :=
    (contMDiff_iff_contDiff.1 X.contMDiff).of_le (by exact_mod_cast le_top)
  set Ψ : E3 × ℝ → E3 := fun p => p.1 + p.2 • X p.1
  have hΨ : Continuous Ψ :=
    continuous_fst.add (continuous_snd.smul (hXd.continuous.comp continuous_fst))
  -- injective for a short time
  obtain ⟨U, hU, hUi⟩ := Set.InjOn.exists_mem_nhdsSet (f := fun p : C × ℝ => Ψ (p.1, p.2))
    (s := univ ×ˢ {(0 : ℝ)})
    (fun p hp q hq h => by
      simp only [Ψ, mem_prod, mem_singleton_iff] at hp hq h
      rw [hp.2, hq.2, zero_smul, zero_smul, add_zero, add_zero] at h
      exact Prod.ext (Subtype.ext h) (hp.2.trans hq.2.symm))
    (isCompact_univ.prod isCompact_singleton)
    (fun p _ => (hΨ.comp (f := fun p : C × ℝ => ((p.1 : E3), p.2)) (by fun_prop)).continuousAt)
    fun p hp => by
      obtain ⟨⟨x, hx⟩, s⟩ := p
      obtain rfl : s = 0 := by simpa using hp
      obtain ⟨V, hV, hVi⟩ := exists_nhds_injOn_segments hg hXd (fun k hk => hX x hx k hk)
        (hzero x hx)
      refine ⟨(fun p : C × ℝ => ((p.1 : E3), p.2)) ⁻¹' V,
        ((by fun_prop : Continuous fun p : C × ℝ => ((p.1 : E3), p.2)).tendsto
          ((⟨x, hx⟩, 0) : C × ℝ)) hV, fun p hp q hq h => ?_⟩
      have := hVi ⟨hp, p.1.2, mem_univ _⟩ ⟨hq, q.1.2, mem_univ _⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (s := univ (α := C))
    isCompact_univ (t := {(0 : ℝ)}) isCompact_singleton isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  -- the collar in coordinates of the ambient space
  let F : E3 → E3 := fun u => if h : u ∈ sphere (0 : E3) 1 then φ ⟨u, h⟩ else 0
  have hF : ContinuousOn F (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp φ.continuous).congr fun u => by simp [F]
  have hFC : ∀ {u : E3}, u ∈ sphere (0 : E3) 1 → F u ∈ C := fun {u} hu => by
    simp only [F, dif_pos hu]; exact (φ ⟨u, hu⟩).2
  have hεI : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 → ε * t ∈ ball (0 : ℝ) ε := fun {t} ht => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (abs_lt.2 ht)
  refine ⟨_, Canon.DiscInBall.isOpenEmbedding_of_sphere
    (Ψ := fun p : E3 × ℝ => Ψ (F p.1, ε * p.2))
    (hΨ.comp_continuousOn ((hF.comp continuousOn_fst fun p hp => hp.1).prodMk (by fun_prop)))
    ?_, fun u => by simp [Ψ, F]⟩
  rintro ⟨a, s⟩ ⟨ha, hs⟩ ⟨b, t⟩ ⟨hb, ht⟩ h
  have := hUi (interior_subset (huv (show ((⟨F a, hFC ha⟩ : C), ε * s) ∈ u ×ˢ v from
      ⟨hu (mem_univ _), hεv (hεI hs)⟩)))
    (interior_subset (huv (show ((⟨F b, hFC hb⟩ : C), ε * t) ∈ u ×ˢ v from
      ⟨hu (mem_univ _), hεv (hεI ht)⟩))) h
  obtain ⟨h1, h2⟩ := Prod.mk.inj this
  have h3 : φ ⟨a, ha⟩ = φ ⟨b, hb⟩ := Subtype.ext (by
    have h4 : F a = F b := congrArg Subtype.val h1
    rwa [show F a = φ ⟨a, ha⟩ from dif_pos ha, show F b = φ ⟨b, hb⟩ from dif_pos hb] at h4)
  exact Prod.ext (congrArg Subtype.val (φ.injective h3)) (mul_left_cancel₀ hε.ne' h2)

end KneserMilnor
