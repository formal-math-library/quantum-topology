/-
Pushing curves that start at a point of the frontier of a convex set.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Other.Proofs.Lemmas.Analysis.ConvexEntry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Isotopy extension at a frontier point of a convex set

Curves in a closed convex set `R` that start at a point `y` of the frontier are moved to curves
that start there in other directions, provided that the frontier is near `y` the zero set of a
function `g`, smooth within `R`, which increases or decreases along the curves.  The displacement
is a function of the value of `g`, so it vanishes on the frontier; nothing is assumed outside `R`.

## Main results

* `IsotopyExtension.apply_ne_zero_of_mem_inwardDirections`: a function that vanishes on the
  frontier and has a nonzero derivative has a nonzero derivative in inward directions.
* `IsotopyExtension.exists_inverseOn_id_add`: small smooth families of perturbations of the
  identity of `R` that fix the frontier are diffeomorphisms of `R`.
* `IsotopyExtension.exists_push`: the motion that carries the starts of the curves along.
-/

open Set Filter Function Metric
open scoped Topology ContDiff NNReal

noncomputable section

namespace IsotopyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {y : E}

/-- A function that vanishes on the frontier of a convex set near one of its points, with a
derivative there that is not zero, has a nonzero derivative along every inward direction. -/
theorem apply_ne_zero_of_mem_inwardDirections (hR : Convex ℝ R) (hRc : IsClosed R) {v e : E}
    (hy : y ∈ R) (hyi : y ∉ interior R) {g : E → ℝ} {L : E →L[ℝ] ℝ}
    (hg : HasFDerivWithinAt g L R y) (hg0 : ∀ᶠ x in 𝓝[frontier R] y, g x = 0) (he : L e ≠ 0)
    (hv : v ∈ Canon.inwardDirections R y) : L v ≠ 0 := by
  intro hv0
  set e' : E := L e • e with he'
  have he'0 : 0 < L e' := by
    rw [he', map_smul, smul_eq_mul]
    exact mul_self_pos.2 he
  obtain ⟨ε, hε, hεp, hεm⟩ : ∃ ε > (0 : ℝ), v + ε • e' ∈ Canon.inwardDirections R y ∧
      v - ε • e' ∈ Canon.inwardDirections R y := by
    have hc : ∀ s : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), v + (s * ε) • e' ∈ Canon.inwardDirections R y :=
      fun s => nhdsWithin_le_nhds
        ((by fun_prop : Continuous fun ε : ℝ => v + (s * ε) • e').continuousAt.preimage_mem_nhds
          (Canon.isOpen_inwardDirections.mem_nhds (by simpa using hv)))
    obtain ⟨ε, ⟨hp, hm⟩, hε⟩ := (((hc 1).and (hc (-1))).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, by simpa using hp, by simpa [sub_eq_add_neg] using hm⟩
  set a : ℝ := ε * L e'
  set w : E := -(v - ε • e')
  set B : ℝ := ‖v + ε • e'‖ + ‖w‖ + 1
  have hB : 0 < B := by positivity
  have ha : 0 < a := mul_pos hε he'0
  obtain ⟨τ₁, hτ₁, h1⟩ := hεp
  obtain ⟨τ₂, hτ₂, h2⟩ := hεm
  have hy0 : g y = 0 := hg0.self_of_nhdsWithin ⟨subset_closure hy, hyi⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_nhdsWithin_iff.1
    (hg.isLittleO.def (show 0 < a / (2 * B) by positivity))
  obtain ⟨δ', hδ', hzero⟩ := Metric.mem_nhdsWithin_iff.1 hg0
  obtain ⟨t, ht, htτ₁, htτ₂, htδ⟩ :
      ∃ t : ℝ, 0 < t ∧ t ≤ τ₁ ∧ t ≤ τ₂ ∧ t * B < min δ δ' := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ τ₁ ∧ t ≤ τ₂ ∧ t * B < min δ δ' :=
      nhdsWithin_le_nhds ((eventually_le_nhds hτ₁).and ((eventually_le_nhds hτ₂).and
        ((by fun_prop : Continuous fun t : ℝ => t * B).continuousAt.eventually
          (gt_mem_nhds (by simpa using lt_min hδ hδ')))))
    obtain ⟨t, h, h0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨t, h0, h⟩
  have hout : y + t • w ∉ interior R := fun h => hyi <| by
    have := hR.interior h (Canon.mem_interior_of_le hR hy h2 ht htτ₂)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert this using 1
    simp only [w]
    module
  obtain ⟨b, hb, hbf⟩ :=
    exists_mem_segment_frontier (Canon.mem_interior_of_le hR hy h1 ht htτ₁) hout
  rw [segment_eq_image] at hb
  obtain ⟨l, hl, rfl⟩ := hb
  set b : E := (1 - l) • (y + t • (v + ε • e')) + l • (y + t • w) with hbdef
  have hby : b - y = t • ((1 - l) • (v + ε • e') + l • w) := by
    rw [hbdef]
    module
  have hLb : L (b - y) = t * a := by
    rw [hby]
    simp only [w, map_smul, map_add, map_neg, map_sub, hv0, smul_eq_mul, a]
    ring
  have hnb : ‖b - y‖ ≤ t * B := by
    rw [hby, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) ht.le
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl.1,
      abs_of_nonneg (sub_nonneg.2 hl.2)]
    have := mul_le_mul_of_nonneg_right hl.2 (norm_nonneg w)
    have := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hl.1) (norm_nonneg (v + ε • e'))
    simp only [B]
    linarith
  have hbR : b ∈ R := hRc.frontier_subset hbf
  have hd : dist b y < min δ δ' := by
    rw [dist_eq_norm]
    exact hnb.trans_lt htδ
  have h := hclose ⟨mem_ball.2 (hd.trans_le (min_le_left _ _)), hbR⟩
  have hb0 : g b = 0 := hzero ⟨mem_ball.2 (hd.trans_le (min_le_right _ _)), hbf⟩
  simp only [mem_ofPred_eq, hb0, hy0, hLb, sub_zero, zero_sub, Real.norm_eq_abs,
    abs_neg, abs_of_pos (mul_pos ht ha)] at h
  have h' : t * a ≤ t * a / 2 :=
    calc t * a ≤ a / (2 * B) * (t * B) := h.trans (mul_le_mul_of_nonneg_left hnb (by positivity))
      _ = t * a / 2 := by field_simp
  linarith [mul_pos ht ha]

variable [FiniteDimensional ℝ E]

/-- A smooth family of perturbations of the identity of a closed convex set that fix the frontier
and have derivative along the set of norm at most a half is a smooth family of diffeomorphisms of
the set. -/
theorem exists_inverseOn_id_add (hR : Convex ℝ R) (hRc : IsClosed R) (hRi : (interior R).Nonempty)
    {u : ℝ × E → E} (hu : ContDiffOn ℝ ∞ u (univ ×ˢ R))
    (hfr : ∀ s, ∀ x ∈ frontier R, u (s, x) = 0)
    (hsmall : ∀ s, ∀ x ∈ R,
      ‖(fderivWithin ℝ u (univ ×ˢ R) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖₊ ≤ 1 / 2) :
    ∃ K : ℝ × E → E, ContDiffOn ℝ ∞ K (univ ×ˢ R) ∧ ∀ s, ∀ x ∈ R,
      x + u (s, x) ∈ R ∧ K (s, x) ∈ R ∧ K (s, x + u (s, x)) = x ∧
        K (s, x) + u (s, K (s, x)) = x := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set S : Set (ℝ × E) := univ ×ˢ R
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_convex hR hRi)
  have hslice : ∀ s, ∀ x ∈ R, HasFDerivWithinAt (fun x => u (s, x))
      ((fderivWithin ℝ u S (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) R x := fun s x hx =>
    ((hu.differentiableOn (by simp)) (s, x) ⟨mem_univ _, hx⟩).hasFDerivWithinAt.comp x
      (hasFDerivAt_prodMk_right s x).hasFDerivWithinAt fun x hx => ⟨mem_univ _, hx⟩
  -- the family is extended to all of space by zero
  set v : ℝ → E → E := fun s => R.indicator fun x => u (s, x) with hv
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hlip : ∀ s, LipschitzWith (1 / 2 : ℝ≥0) (v s) := fun s => by
    have hon : LipschitzOnWith (1 / 2 : ℝ≥0) (fun x => u (s, x)) R :=
      hR.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (hslice s) fun x hx => hsmall s x hx
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have key : ∀ x ∈ R, ∀ x' ∉ R, dist (v s x) (v s x') ≤ (1 / 2 : ℝ≥0) * dist x x' := by
      intro x hx x' hx'
      rw [hv]
      simp only [indicator_of_mem hx, indicator_of_notMem hx']
      by_cases hxi : x ∈ interior R
      · obtain ⟨b, hb, hbf⟩ :=
          exists_mem_segment_frontier hxi fun h => hx' (interior_subset h)
        have h := hon.dist_le_mul x hx b (hRc.frontier_subset hbf)
        rw [hfr s b hbf] at h
        refine h.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
        have := segment_subset_closedBall_left x x' hb
        rwa [mem_closedBall, dist_comm] at this
      · rw [hfr s x ⟨subset_closure hx, hxi⟩, dist_self]
        positivity
    by_cases hx : x ∈ R <;> by_cases hx' : x' ∈ R
    · simpa [hv, hx, hx'] using hon.dist_le_mul x hx x' hx'
    · exact key x hx x' hx'
    · rw [dist_comm (v s x), dist_comm x]
      exact key x' hx' x hx
    · simp [hv, hx, hx']
  have hvfr : ∀ s, ∀ x ∈ frontier R, v s x = 0 := fun s x hx => by
    simp [hv, hRc.frontier_subset hx, hfr s x hx]
  have happ : ∀ s, ApproximatesLinearOn (fun x => x + v s x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (1 / 2) :=
    fun s x _ x' _ => by
    have h1 := (hlip s).dist_le_mul x x'
    have h : x + v s x - (x' + v s x') - (x - x') = v s x - v s x' := by abel
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq, h]
    simpa [dist_eq_norm] using h1
  have hcinv : Subsingleton E ∨
      (1 / 2 : ℝ≥0) < ‖(((ContinuousLinearEquiv.refl ℝ E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    by_cases hE : Subsingleton E
    · exact Or.inl hE
    · right
      have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
      simpa using hhalf
  set e : ℝ → E ≃ₜ E := fun s => (happ s).toHomeomorph _ hcinv
  have he : ∀ s x, e s x = x + v s x := fun _ _ => rfl
  have hmaps := fun s => mapsTo_id_add_of_lipschitzWith hRc hhalf (hlip s) (hvfr s)
  set K : ℝ × E → E := fun p => (e p.1).symm p.2
  have hKR : ∀ s, ∀ x ∈ R, K (s, x) ∈ R := fun s x hx => by
    by_contra hK
    have := (hmaps s).2 hK
    simp only [← he] at this
    exact this (by simpa [K] using hx)
  have hKl : ∀ s, ∀ x ∈ R, K (s, x + u (s, x)) = x := fun s x hx => by
    have : x + u (s, x) = e s x := by simp [he, hv, hx]
    simp [K, this]
  have hKr : ∀ s, ∀ x ∈ R, K (s, x) + u (s, K (s, x)) = x := fun s x hx => by
    have h := (e s).apply_symm_apply x
    rw [he, show v s ((e s).symm x) = u (s, (e s).symm x) from indicator_of_mem (hKR s x hx) _] at h
    exact h
  have hmem : ∀ s, ∀ x ∈ R, x + u (s, x) ∈ R := fun s x hx => by
    simpa [hv, hx] using (hmaps s).1 hx
  refine ⟨K, ?_, fun s x hx => ⟨hmem s x hx, hKR s x hx, hKl s x hx, hKr s x hx⟩⟩
  -- continuity
  have hcont : ContinuousOn K S := fun p hp => by
    have hu' : ContinuousWithinAt (fun q : ℝ × E => q.2 - (u (q.1, K p) - u (p.1, K p))) S p :=
      continuousWithinAt_snd.sub (((hu.continuousOn (p.1, K p) ⟨mem_univ _, hKR p.1 p.2 hp.2⟩).comp
        (f := fun q : ℝ × E => (q.1, K p))
        (continuousWithinAt_fst.prodMk continuousWithinAt_const)
        fun q _ => ⟨mem_univ _, hKR p.1 p.2 hp.2⟩).sub continuousWithinAt_const)
    have hest : ∀ q ∈ S, dist (K q) (K p) ≤
        2 * dist (q.2 - (u (q.1, K p) - u (p.1, K p))) p.2 := fun q hq => by
      have h1 := (hlip q.1).dist_le_mul (K q) (K p)
      simp only [hv, indicator_of_mem (hKR q.1 q.2 hq.2), indicator_of_mem (hKR p.1 p.2 hp.2)] at h1
      have e2 : K q - K p =
          (q.2 - (u (q.1, K p) - u (p.1, K p)) - p.2) - (u (q.1, K q) - u (q.1, K p)) :=
        calc K q - K p = ((K q + u (q.1, K q)) - (u (q.1, K p) - u (p.1, K p)) -
              (K p + u (p.1, K p))) - (u (q.1, K q) - u (q.1, K p)) := by abel
          _ = _ := by rw [show K q + u (q.1, K q) = q.2 from hKr q.1 q.2 hq.2,
              show K p + u (p.1, K p) = p.2 from hKr p.1 p.2 hp.2]
      rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
      push_cast at h1
      have := norm_sub_le (q.2 - (u (q.1, K p) - u (p.1, K p)) - p.2)
        (u (q.1, K q) - u (q.1, K p))
      rw [← e2] at this
      linarith
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have h0 := tendsto_iff_dist_tendsto_zero.1 hu'
    simp only [sub_self, sub_zero] at h0
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (eventually_mem_nhdsWithin.mono hest) (by simpa using h0.const_mul 2)
  -- the derivative and smoothness
  set F : ℝ × E → ℝ × E := fun p => (p.1, p.2 + u p)
  set K' : ℝ × E → ℝ × E := fun p => (p.1, K p)
  have hFs : ContDiffOn ℝ ∞ F S := contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add hu)
  have hF' : ∀ p ∈ S, ∃ A : (ℝ × E) ≃L[ℝ] ℝ × E,
      HasFDerivWithinAt F (A : ℝ × E →L[ℝ] ℝ × E) S p := fun p hp => by
    set D := fderivWithin ℝ u S p
    set A₀ : ℝ × E →L[ℝ] ℝ × E :=
      (ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E + D)
    have hinj : Injective A₀ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, x⟩ h
      simp only [A₀, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        add_apply, ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h
      obtain ⟨rfl, hx⟩ := h
      have h1 := (D.comp (ContinuousLinearMap.inr ℝ ℝ E)).le_of_opNorm_le
        (show ‖D.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤ 1 / 2 from by
          exact_mod_cast hsmall p.1 p.2 hp.2) x
      have h2 : D (0, x) = -x := eq_neg_of_add_eq_zero_right hx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h2, norm_neg] at h1
      exact Prod.mk_eq_zero.2 ⟨rfl, norm_eq_zero.1 (by linarith [norm_nonneg x])⟩
    refine ⟨(LinearEquiv.ofInjectiveEndo A₀.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
    refine HasFDerivWithinAt.congr_fderiv (f' := A₀) ?_ (ContinuousLinearMap.ext fun x => rfl)
    exact hasFDerivWithinAt_fst.prodMk
      (hasFDerivWithinAt_snd.add ((hu.differentiableOn (by simp)) p hp).hasFDerivWithinAt)
  have hK'S : MapsTo K' S S := fun p hp => ⟨mem_univ _, hKR p.1 p.2 hp.2⟩
  have hK'c : ContinuousOn K' S := continuous_fst.continuousOn.prodMk hcont
  have hd : ∀ p ∈ S, HasFDerivWithinAt K' (fderivWithin ℝ F S (K' p)).inverse S p := fun p hp => by
    obtain ⟨A, hA⟩ := hF' (K' p) (hK'S hp)
    rw [hA.fderivWithin (hSu _ (hK'S hp)), ContinuousLinearMap.inverse_equiv]
    exact hA.of_local_left_inverse ((hK'c p hp).tendsto_nhdsWithin hK'S) hp
      (eventually_mem_nhdsWithin.mono fun q hq => Prod.ext rfl (hKr q.1 q.2 hq.2))
  have hn : ∀ n : ℕ, ContDiffOn ℝ n K' S := fun n => by
    induction n with
    | zero => exact contDiffOn_zero.2 hK'c
    | succ n ih =>
      push_cast
      refine (contDiffOn_succ_iff_fderivWithin hSu).2
        ⟨fun p hp => (hd p hp).differentiableWithinAt,
          fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
      refine ContDiffOn.congr (fun p hp => ?_) fun p hp => (hd p hp).fderivWithin (hSu p hp)
      obtain ⟨A, hA⟩ := hF' (K' p) (hK'S hp)
      have hF1 : ContDiffWithinAt ℝ n (fun q => fderivWithin ℝ F S (K' q)) S p :=
        ((hFs.fderivWithin hSu (m := n) (by exact_mod_cast le_top)) (K' p) (hK'S hp)).comp p
          (ih p hp) hK'S
      refine ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) p ?_ hF1
      rw [hA.fderivWithin (hSu _ (hK'S hp))]
      exact contDiffAt_map_inverse A
  exact contDiffOn_infty.2 fun n => contDiff_snd.comp_contDiffOn (hn n)

/-- **The push at a frontier point.**  Curves in a closed convex set that start at one frontier
point, along which a function vanishing on the frontier is strictly monotone at the start, are
carried, near the start and parameter by parameter, to the nearby curves of their family by
diffeomorphisms of the set that fix the frontier and move only points near the start. -/
theorem exists_push (hR : Convex ℝ R) (hRc : IsClosed R) (hRi : (interior R).Nonempty)
    (hy : y ∈ R) (hyi : y ∉ interior R) {W : Set E} (hW : IsOpen W) (hyW : y ∈ W) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g (R ∩ W)) (hg0 : ∀ x ∈ frontier R ∩ W, g x = 0) {c : ℝ × ℝ → E}
    {η : ℝ} (hη : 0 < η) (hc : ContDiffOn ℝ ∞ c (univ ×ˢ Icc 0 η)) (hc0 : ∀ s, c (s, 0) = y)
    (hcR : ∀ s, ∀ t ∈ Icc 0 η, c (s, t) ∈ R ∩ W) (s₀ : ℝ)
    (hd : derivWithin (fun t => g (c (s₀, t))) (Icc 0 η) 0 ≠ 0) :
    ∃ r > 0, closedBall y r ⊆ W ∧ ∃ δ > 0, ∃ ε > 0, ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ →
      (∀ v, |τ v - s₀| < δ) → ∃ F G : ℝ × E → E,
        ContDiffOn ℝ ∞ F (univ ×ˢ R) ∧ ContDiffOn ℝ ∞ G (univ ×ˢ R) ∧
        (∀ v, ∀ x ∈ R, F (v, x) ∈ R ∧ G (v, x) ∈ R ∧ G (v, F (v, x)) = x ∧
          F (v, G (v, x)) = x) ∧
        (∀ v, ∀ x ∈ R, x ∈ frontier R ∨ x ∉ closedBall y r ∨ τ v = s₀ →
          F (v, x) = x ∧ G (v, x) = x) ∧
        ∀ v, ∀ t ∈ Icc 0 ε, F (v, c (s₀, t)) = c (τ v, t) := by
  classical
  have hy0 : g y = 0 := hg0 y ⟨⟨subset_closure hy, hyi⟩, hyW⟩
  have h0η : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  -- Seeley's theorem is stated in one universe: pass to coordinates
  let ι : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  obtain ⟨C', hC', hC'c⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := ℝ) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ hη
    (ι.contDiff.comp_contDiffOn hc)
  rw [univ_prod_univ, contDiffOn_univ] at hC'
  set C : ℝ × ℝ → E := ι.symm ∘ C' with hCdef
  have hC : ContDiff ℝ ∞ C := ι.symm.contDiff.comp hC'
  have hCc : ∀ s ∈ (univ : Set ℝ), ∀ t ∈ Icc 0 η, C (s, t) = c (s, t) := fun s hs t ht => by
    simp [hCdef, hC'c s hs t ht]
  have hgc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g (c (s₀, p.2))) (univ ×ˢ Icc 0 η) :=
    hg.comp (hc.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨mem_univ _, hp.2⟩) fun p hp => hcR s₀ _ hp.2
  obtain ⟨Z, hZ, hZc⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := ℝ) (convex_univ) (by rw [interior_univ]; exact univ_nonempty) isClosed_univ hη hgc
  rw [univ_prod_univ, contDiffOn_univ] at hZ
  set z : ℝ → ℝ := fun t => Z (0, t)
  have hz : ContDiff ℝ ∞ z := hZ.comp (contDiff_const.prodMk contDiff_id)
  have hzc : ∀ t ∈ Icc 0 η, z t = g (c (s₀, t)) := fun t ht => hZc 0 (mem_univ _) t ht
  have hzd : deriv z 0 ≠ 0 := by
    rwa [← ((hz.differentiable (by simp)) 0).derivWithin (uniqueDiffOn_Icc hη 0 h0η),
      derivWithin_congr hzc (hzc 0 h0η)]
  obtain ⟨ε₀, hε₀, V, hV, ρ, hρ, hρz⟩ := exists_local_inverse_of_deriv_ne_zero hz hzd
  have hz0 : z 0 = 0 := by rw [hzc 0 h0η, hc0, hy0]
  obtain ⟨h0V, hρ0⟩ := hρz 0 (by simpa using hε₀)
  rw [hz0] at h0V hρ0
  -- the displacement near the start
  set d : ℝ × ℝ → E := fun p => C (p.1, ρ p.2) - C (s₀, ρ p.2) with hddef
  have hds : ContDiffOn ℝ ∞ d (univ ×ˢ V) := by
    have hρ' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ρ p.2) (univ ×ˢ V) :=
      hρ.comp contDiff_snd.contDiffOn fun p hp => hp.2
    exact (hC.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hρ')).sub
      (hC.comp_contDiffOn (contDiffOn_const.prodMk hρ'))
  have hd0 : ∀ s, d (s, 0) = 0 := fun s => by
    simp [hddef, hρ0, hCc _ (mem_univ _) 0 h0η, hc0]
  obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hyW))
      (show g ⁻¹' V ∈ 𝓝[R] y from
        ((hg y ⟨hy, hyW⟩).continuousWithinAt.mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hyW))))
          |>.preimage_mem_nhdsWithin (hV.mem_nhds (by rwa [hy0]))))
  obtain ⟨r₃, hr₃, hr₃W⟩ := Metric.isOpen_iff.1 hW y hyW
  set r : ℝ := min r₂ r₃ / 2
  have hr : 0 < r := half_pos (lt_min hr₂ hr₃)
  have hrlt : r < min r₂ r₃ := half_lt_self (lt_min hr₂ hr₃)
  refine ⟨r, hr, (closedBall_subset_ball (hrlt.trans_le (min_le_right _ _))).trans hr₃W, ?_⟩
  let φ : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set u : ℝ × E → E := fun p => if p.2 ∈ ball y r₂ then φ p.2 • d (p.1, g p.2) else 0 with hudef
  have hu0 : ∀ p : ℝ × E, p.2 ∉ closedBall y r → u p = 0 := fun p hp => by
    simp only [hudef]
    split_ifs
    · rw [φ.zero_of_le_dist (not_le.1 hp).le, zero_smul]
    · rfl
  set S : Set (ℝ × E) := univ ×ˢ R
  have hus : ContDiffOn ℝ ∞ u S := by
    intro p hp
    by_cases hpb : p.2 ∈ ball y r₂
    · have ho : IsOpen {q : ℝ × E | q.2 ∈ ball y r₂} := isOpen_ball.preimage continuous_snd
      refine (contDiffWithinAt_inter (ho.mem_nhds hpb)).1 ?_
      refine ContDiffWithinAt.congr ?_ (fun q hq => if_pos hq.2) (if_pos hpb)
      have hb : MapsTo (fun q : ℝ × E => q.2) (S ∩ {q | q.2 ∈ ball y r₂}) (R ∩ W) := fun q hq =>
        ⟨hq.1.2, (hball ⟨hq.2, hq.1.2⟩).1⟩
      exact ((φ.contDiff.comp contDiff_snd).contDiffOn.smul (hds.comp
        (contDiff_fst.contDiffOn.prodMk (hg.comp contDiff_snd.contDiffOn hb))
        fun q hq => ⟨mem_univ _, (hball ⟨hq.2, hq.1.2⟩).2⟩)) p ⟨hp, hpb⟩
    · have hp' : p.2 ∉ closedBall y r :=
        fun h => hpb (closedBall_subset_ball (hrlt.trans_le (min_le_left _ _)) h)
      have hev : u =ᶠ[𝓝 p] fun _ => 0 :=
        eventually_of_mem ((isClosed_closedBall.isOpen_compl.preimage continuous_snd).mem_nhds hp')
          fun q hq => hu0 q hq
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hufr : ∀ s, ∀ x ∈ frontier R, u (s, x) = 0 := fun s x hx => by
    simp only [hudef]
    split_ifs with h
    · rw [hg0 x ⟨hx, (hball ⟨h, hRc.frontier_subset hx⟩).1⟩, hd0, smul_zero]
    · rfl
  have hus0 : ∀ x, u (s₀, x) = 0 := fun x => by simp [hudef, hddef]
  -- smallness at the times near `s₀`
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_convex hR hRi)
  set D : ℝ × E → E →L[ℝ] E := fun p =>
    (fderivWithin ℝ u S p).comp (ContinuousLinearMap.inr ℝ ℝ E) with hDdef
  have hDc : ContinuousOn D S :=
    (hus.continuousOn_fderivWithin hSu (by simp)).clm_comp continuousOn_const
  have hDslice : ∀ s, ∀ x ∈ R, HasFDerivWithinAt (fun x => u (s, x)) (D (s, x)) R x := fun s x hx =>
    ((hus.differentiableOn (by simp)) (s, x) ⟨mem_univ _, hx⟩).hasFDerivWithinAt.comp x
      (hasFDerivAt_prodMk_right s x).hasFDerivWithinAt fun x hx => ⟨mem_univ _, hx⟩
  have hD0 : ∀ x ∈ R, D (s₀, x) = 0 := fun x hx => by
    refine (uniqueDiffOn_convex hR hRi x hx).eq (hDslice s₀ x hx) ?_
    simp only [hus0]
    exact hasFDerivWithinAt_const _ _ _
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ closedBall y r ∩ R, ‖D (s, x)‖₊ ≤ 1 / 2 := by
    have hKc : IsCompact (closedBall y r ∩ R) := (isCompact_closedBall y r).inter_right hRc
    have h1 : ∀ x ∈ closedBall y r ∩ R,
        {q : ℝ × E | q.2 ∈ R → ‖D q‖₊ < 1 / 2} ∈ 𝓝 (s₀, x) := fun x hx => by
      have h := (hDc (s₀, x) ⟨mem_univ _, hx.2⟩).nnnorm.eventually
        (gt_mem_nhds (show ‖D (s₀, x)‖₊ < 1 / 2 by simp [hD0 x hx.2]))
      rw [eventually_nhdsWithin_iff] at h
      exact h.mono fun q hq hqR => hq ⟨mem_univ _, hqR⟩
    obtain ⟨A, B, hA, -, hsA, hKB, hAB⟩ := generalized_tube_lemma (s := {s₀}) isCompact_singleton
      hKc isOpen_interior (n := interior {q : ℝ × E | q.2 ∈ R → ‖D q‖₊ < 1 / 2}) (by
        rintro ⟨s, x⟩ ⟨rfl, hx⟩
        exact mem_interior_iff_mem_nhds.2 (h1 x hx))
    filter_upwards [hA.mem_nhds (hsA rfl)] with s hs x hx
    have := interior_subset (s := {q : ℝ × E | q.2 ∈ R → ‖D q‖₊ < 1 / 2})
      (hAB (show (s, x) ∈ A ×ˢ B from ⟨hs, hKB hx⟩))
    exact (this hx.2).le
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ε₁, hε₁, hsmallt⟩ : ∃ ε₁ > 0, ∀ t ∈ Icc (0 : ℝ) ε₁,
      t ≤ η ∧ |t| < ε₀ ∧ c (s₀, t) ∈ closedBall y (r / 2) := by
    have hcc : ContinuousWithinAt (fun t => c (s₀, t)) (Icc 0 η) 0 :=
      (hc.continuousOn (s₀, 0) ⟨mem_univ _, h0η⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id) fun t ht => ⟨mem_univ _, ht⟩
    have h := hcc.preimage_mem_nhdsWithin
      (show closedBall y (r / 2) ∈ 𝓝 (c (s₀, 0)) by
        rw [hc0]; exact closedBall_mem_nhds y (half_pos hr))
    rw [nhdsWithin_Icc_eq_nhdsGE hη] at h
    have habs : ∀ᶠ t in 𝓝[≥] (0 : ℝ), |t| < ε₀ :=
      nhdsWithin_le_nhds (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hε₀)))
    obtain ⟨ε₁, hε₁, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (inter_mem h (inter_mem (Icc_mem_nhdsGE hη) habs))
    exact ⟨ε₁, hε₁, fun t ht => ⟨(hsub ht).2.1.2, (hsub ht).2.2, (hsub ht).1⟩⟩
  refine ⟨δ, hδ, ε₁, hε₁, fun τ hτ hτδ => ?_⟩
  set u' : ℝ × E → E := fun p => u (τ p.1, p.2)
  have hu's : ContDiffOn ℝ ∞ u' S :=
    hus.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => hp
  have hsmall : ∀ v, ∀ x ∈ R,
      ‖(fderivWithin ℝ u' S (v, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖₊ ≤ 1 / 2 :=
    fun v x hx => by
    have hu'd := ((hu's.differentiableOn (by simp)) (v, x) ⟨mem_univ _, hx⟩).hasFDerivWithinAt.comp
      x
      (hasFDerivAt_prodMk_right v x).hasFDerivWithinAt
      (show MapsTo (Prod.mk v) R S from fun x hx => ⟨mem_univ _, hx⟩)
    have hRu := uniqueDiffOn_convex hR hRi x hx
    rw [hRu.eq hu'd (hDslice (τ v) x hx)]
    by_cases hxb : x ∈ closedBall y r
    · exact hδs (by simpa [Real.dist_eq] using hτδ v) x ⟨hxb, hx⟩
    · have hz : D (τ v, x) = 0 := by
        refine hRu.eq (hDslice (τ v) x hx) ?_
        refine (hasFDerivWithinAt_const (0 : E) x R).congr_of_eventuallyEq ?_ (hu0 _ hxb)
        exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds
          (isClosed_closedBall.isOpen_compl.mem_nhds hxb)) fun q hq => hu0 _ hq
      simp [hz]
  obtain ⟨K, hK, hKp⟩ := exists_inverseOn_id_add hR hRc hRi hu's (fun v => hufr (τ v)) hsmall
  refine ⟨fun p => p.2 + u' p, K, contDiff_snd.contDiffOn.add hu's, hK, fun v x hx => hKp v x hx,
    fun v x hx h => ?_, fun v t ht => ?_⟩
  · have h0 : u' (v, x) = 0 := by
      rcases h with h | h | h
      · exact hufr _ x h
      · exact hu0 _ h
      · simp [u', h, hus0]
    refine ⟨by simp [h0], ?_⟩
    have := (hKp v x hx).2.2.1
    rwa [h0, add_zero] at this
  · obtain ⟨htη, htε, htb⟩ := hsmallt t ht
    have htI : t ∈ Icc 0 η := ⟨ht.1, htη⟩
    obtain ⟨-, hρt⟩ := hρz t (by simpa using htε)
    rw [hzc t htI] at hρt
    have hb : c (s₀, t) ∈ ball y r₂ :=
      closedBall_subset_ball (by linarith [hrlt.trans_le (min_le_left r₂ r₃)]) htb
    simp only [u', hudef, if_pos hb]
    rw [φ.one_of_mem_closedBall htb, one_smul]
    simp only [hddef, hρt]
    rw [hCc _ (mem_univ _) t htI, hCc _ (mem_univ _) t htI]
    abel

end IsotopyExtension
