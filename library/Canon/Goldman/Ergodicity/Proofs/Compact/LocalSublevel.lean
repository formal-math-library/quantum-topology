/-
Sublevels near a critical point whose Hessian is negative on a plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Strict sublevels near a critical point of index at least two

Near a critical point of a twice continuously differentiable function on a product `U × P` at
which the second derivative is negative on `P`, `1 < dim P`, the function is concave along small
balls of `P` and less than its critical value on their spheres, so a small product neighbourhood
meets the strict sublevel of that value in a connected set.  At a point where the derivative does
not vanish the implicit function theorem gives such neighbourhoods as well.

## Main results

* `Goldman.CompactErgodicity.exists_nhds_isConnected_lt`: the neighbourhoods on a product.
* `Goldman.CompactErgodicity.exists_nhds_isConnected_lt_of_regular_or_neg`: at a point with
  non-zero derivative or with second derivative negative on a plane.
* `Goldman.CompactErgodicity.exists_nhds_isConnected_lt_comp`: transport by a parametrisation.
-/

open Set Filter Metric
open scoped Topology

namespace Goldman.CompactErgodicity

variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Outside a convex subset of a closed ball every point is joined to the sphere by a segment in
the ball that misses the subset. -/
theorem exists_segment_sphere [Nontrivial P] {K : Set P} {r : ℝ} (hr : 0 < r) (hK : Convex ℝ K)
    (hKr : K ⊆ closedBall 0 r) {v : P} (hv : v ∈ closedBall 0 r) (hvK : v ∉ K) :
    ∃ w ∈ sphere (0 : P) r, segment ℝ v w ⊆ closedBall 0 r \ K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · obtain ⟨w, hw⟩ := NormedSpace.sphere_nonempty (x := (0 : P)).2 hr.le
    exact ⟨w, hw, by
      rw [sdiff_empty]
      exact (convex_closedBall 0 r).segment_subset hv (sphere_subset_closedBall hw)⟩
  have hd : v - k ≠ 0 := sub_ne_zero.2 fun h => hvK (h ▸ hk)
  have hcont : Continuous fun t : ℝ => ‖v + t • (v - k)‖ := by fun_prop
  set T := (r + ‖v‖) / ‖v - k‖
  have hT : 0 ≤ T := by positivity
  obtain ⟨t, ht, htr⟩ : r ∈ (fun t : ℝ => ‖v + t • (v - k)‖) '' Icc 0 T := by
    refine intermediate_value_Icc hT hcont.continuousOn ⟨by simpa using hv, ?_⟩
    have h1 : ‖T • (v - k)‖ = r + ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hT, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hd)]
    have h2 : ‖T • (v - k)‖ ≤ ‖v + T • (v - k)‖ + ‖v‖ := by
      simpa using norm_sub_le (v + T • (v - k)) v
    linarith
  refine ⟨v + t • (v - k), mem_sphere_zero_iff_norm.2 htr, fun z hz => ⟨?_, fun hzK => hvK ?_⟩⟩
  · exact (convex_closedBall 0 r).segment_subset hv
      (mem_closedBall_zero_iff.2 htr.le) hz
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hbt : 0 ≤ b * t := mul_nonneg hb ht.1
  have h1 : (0 : ℝ) < 1 + b * t := by linarith
  have := hK hk hzK (div_nonneg hbt h1.le) (div_nonneg zero_le_one h1.le)
    (by rw [← add_div, add_comm, div_self h1.ne'])
  convert this using 1
  obtain rfl : a = 1 - b := by linarith
  simp only [smul_add, smul_sub, smul_smul]
  match_scalars <;> field_simp <;> ring

variable [FiniteDimensional ℝ P]

/-- Near a point where the second derivative is negative on `P` it is so, with the first two
derivatives existing. -/
theorem exists_ball_hessian_neg {h : U × P → ℝ} (hh : ContDiffAt ℝ 2 h 0)
    (hneg : ∀ q : P, q ≠ 0 → fderiv ℝ (fderiv ℝ h) 0 (0, q) (0, q) < 0) :
    ∃ ρ > 0, ∀ z ∈ ball (0 : U × P) ρ, HasFDerivAt h (fderiv ℝ h z) z ∧
      HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) z) z ∧
      ∀ q : P, q ≠ 0 → fderiv ℝ (fderiv ℝ h) z (0, q) (0, q) < 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) 0 := hh.fderiv_right (m := 1) le_rfl
  have hc : ContinuousAt (fderiv ℝ (fderiv ℝ h)) 0 :=
    (h1.fderiv_right (m := 0) le_rfl).continuousAt
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have hP : ∀ᶠ z in 𝓝 (0 : U × P), ∀ q ∈ sphere (0 : P) 1,
      fderiv ℝ (fderiv ℝ h) z (0, q) (0, q) < 0 := by
    refine (isCompact_sphere (0 : P) 1).eventually_forall_of_forall_eventually fun q hq => ?_
    have hc1 : ContinuousAt (fun p : (U × P) × P => fderiv ℝ (fderiv ℝ h) p.1) (0, q) :=
      ContinuousAt.comp (x := ((0 : U × P), q)) hc continuousAt_fst
    exact ((hc1.clm_apply (continuousAt_const.prodMk continuousAt_snd)).clm_apply
      (continuousAt_const.prodMk continuousAt_snd)).eventually_lt continuousAt_const
        (hneg q (by rintro rfl; simp at hq))
  have hev : ∀ᶠ z in 𝓝 (0 : U × P), HasFDerivAt h (fderiv ℝ h z) z ∧
      HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) z) z ∧
      ∀ q ∈ sphere (0 : P) 1, fderiv ℝ (fderiv ℝ h) z (0, q) (0, q) < 0 := by
    filter_upwards [hh.eventually (by simp), h1.eventually (by simp), hP] with z z1 z2 z3
    exact ⟨(z1.differentiableAt (by simp)).hasFDerivAt,
      (z2.differentiableAt (by simp)).hasFDerivAt, z3⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ρ, hρ, fun z hz => ⟨(hρ' z hz).1, (hρ' z hz).2.1, fun q hq => ?_⟩⟩
  have hn : (0 : ℝ) < ‖q‖ := norm_pos_iff.2 hq
  have h := (hρ' z hz).2.2 (‖q‖⁻¹ • q)
    (mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']))
  rw [show ((0 : U), ‖q‖⁻¹ • q) = ‖q‖⁻¹ • ((0 : U), q) by simp] at h
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  by_contra hcon
  exact absurd h (not_lt.2 (mul_nonneg (inv_nonneg.2 hn.le)
    (mul_nonneg (inv_nonneg.2 hn.le) (not_lt.1 hcon))))

/-- **Sublevels near a critical point of index at least two.** -/
theorem exists_nhds_isConnected_lt {h : U × P → ℝ} (hP : 1 < Module.rank ℝ P)
    (hh : ContDiffAt ℝ 2 h 0) (hcrit : fderiv ℝ h 0 = 0)
    (hneg : ∀ q : P, q ≠ 0 → fderiv ℝ (fderiv ℝ h) 0 (0, q) (0, q) < 0)
    {O : Set (U × P)} (hO : O ∈ 𝓝 0) :
    ∃ W ∈ 𝓝 (0 : U × P), W ⊆ O ∧ IsConnected (W ∩ {z | h z < h 0}) := by
  have : Nontrivial P := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hP)
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  obtain ⟨ρ₀, hρ₀, hD₀⟩ := exists_ball_hessian_neg hh hneg
  obtain ⟨ρ₁, hρ₁, hO'⟩ := Metric.mem_nhds_iff.1 hO
  set ρ := min ρ₀ ρ₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hD := fun z (hz : z ∈ ball (0 : U × P) ρ) =>
    hD₀ z (ball_subset_ball (min_le_left _ _) hz)
  set r := ρ / 2 with hr'
  have hr : 0 < r := by positivity
  have hsub : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ((u, v) : U × P) ∈ ball (0 : U × P) ρ := by
    intro u v hu hv
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (by linarith) (by linarith)
  have hline : ∀ (z : U × P) (q : P) (t : ℝ), z + t • ((0 : U), q) ∈ ball (0 : U × P) ρ →
      HasDerivAt (fun s : ℝ => h (z + s • ((0 : U), q)))
        (fderiv ℝ h (z + t • ((0 : U), q)) (0, q)) t ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ h (z + s • ((0 : U), q)) (0, q))
        (fderiv ℝ (fderiv ℝ h) (z + t • ((0 : U), q)) (0, q) (0, q)) t := by
    intro z q t ht
    have hl : HasDerivAt (fun s : ℝ => z + s • ((0 : U), q)) ((0 : U), q) t := by
      simpa using ((hasDerivAt_id t).smul_const ((0 : U), q)).const_add z
    refine ⟨(hD _ ht).1.comp_hasDerivAt (f := fun s : ℝ => z + s • ((0 : U), q)) t hl, ?_⟩
    have h2 := (hD _ ht).2.1.comp_hasDerivAt (f := fun s : ℝ => z + s • ((0 : U), q)) t hl
    exact (h2.clm_apply (hasDerivAt_const t ((0 : U), q))).congr_deriv (by simp)
  -- concavity along `P`
  have hconc : ∀ u, ‖u‖ ≤ r → ConcaveOn ℝ (closedBall (0 : P) r) fun v => h (u, v) := by
    intro u hu
    refine ⟨convex_closedBall 0 r, fun a ha b hb α β hα hβ hαβ => ?_⟩
    rcases eq_or_ne a b with rfl | hab
    · simp [← add_smul, hαβ, ← add_mul]
    set g : ℝ → ℝ := fun s => h ((u, a) + s • ((0 : U), b - a))
    have hball : ∀ s ∈ Icc (0 : ℝ) 1, (u, a) + s • ((0 : U), b - a) ∈ ball (0 : U × P) ρ := by
      intro s hs
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      refine hsub _ _ hu (mem_closedBall_zero_iff.1 ?_)
      exact (convex_closedBall 0 r).add_smul_sub_mem ha hb hs
    have hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g := by
      refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
        (fun s hs => (hline _ _ s (hball s hs)).1.continuousAt.continuousWithinAt)
        (fun s hs => (hline _ _ s (hball s (interior_subset hs))).1.hasDerivWithinAt)
        (fun s hs => (hline _ _ s (hball s (interior_subset hs))).2.hasDerivWithinAt) fun s hs => ?_
      exact ((hD _ (hball s (interior_subset hs))).2.2 _ (sub_ne_zero.2 hab.symm)).le
    have := hg.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hα hβ hαβ
    simp only [g, smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_sub_cancel] at this ⊢
    convert this using 3
    obtain rfl : α = 1 - β := by linarith
    match_scalars <;> ring
  -- below the critical value along `P`
  have hdown : ∀ v : P, v ≠ 0 → ‖v‖ ≤ r → h (0, v) < h 0 := by
    intro v hv hvr
    have hball : ∀ s ∈ Icc (0 : ℝ) 1, (0 : U × P) + s • ((0 : U), v) ∈ ball (0 : U × P) ρ := by
      intro s hs
      rw [zero_add, Prod.smul_mk, smul_zero]
      refine hsub _ _ (by simpa using hr.le) ?_
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans hvr
    have hg' : StrictAntiOn (fun s : ℝ => fderiv ℝ h (0 + s • ((0 : U), v)) (0, v)) (Icc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 1)
        (fun s hs => (hline _ _ s (hball s hs)).2.continuousAt.continuousWithinAt) fun s hs => by
        rw [(hline _ _ s (hball s (interior_subset hs))).2.deriv]
        exact (hD _ (hball s (interior_subset hs))).2.2 v hv
    have hg : StrictAntiOn (fun s : ℝ => h (0 + s • ((0 : U), v))) (Icc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 1)
        (fun s hs => (hline _ _ s (hball s hs)).1.continuousAt.continuousWithinAt) fun s hs => by
        rw [(hline _ _ s (hball s (interior_subset hs))).1.deriv]
        rw [interior_Icc] at hs
        have := hg' (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hs.1
        simpa [hcrit] using this
    simpa using hg (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  -- a neighbourhood of `0` in `U` over which the sphere is below the critical value
  have hU : ∀ᶠ u in 𝓝 (0 : U), ∀ w ∈ sphere (0 : P) r, h (u, w) < h 0 := by
    refine (isCompact_sphere (0 : P) r).eventually_forall_of_forall_eventually fun w hw => ?_
    have hw' : ‖w‖ = r := mem_sphere_zero_iff_norm.1 hw
    exact (hD _ (hsub 0 w (by simpa using hr.le) hw'.le)).1.continuousAt.eventually_lt
      continuousAt_const (hdown w (by rintro rfl; simp at hw'; linarith) hw'.le)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hU
  set B := ball (0 : U) (min δ r)
  have hBr : ∀ u ∈ B, ‖u‖ ≤ r := fun u hu =>
    (mem_ball_zero_iff.1 hu).le.trans (min_le_right _ _)
  refine ⟨B ×ˢ closedBall (0 : P) r, prod_mem_nhds (ball_mem_nhds _ (lt_min hδ hr))
    (closedBall_mem_nhds _ hr), fun z hz => hO' (ball_subset_ball (min_le_right _ _)
      (hsub _ _ (hBr _ hz.1) (mem_closedBall_zero_iff.1 hz.2))), ?_⟩
  have hT : B ×ˢ sphere (0 : P) r ⊆ B ×ˢ closedBall (0 : P) r ∩ {z | h z < h 0} := fun z hz =>
    ⟨⟨hz.1, sphere_subset_closedBall hz.2⟩,
      hδ' z.1 (ball_subset_ball (min_le_left _ _) hz.1) z.2 hz.2⟩
  obtain ⟨w₀, hw₀⟩ := NormedSpace.sphere_nonempty (x := (0 : P)).2 hr.le
  refine ⟨⟨((0 : U), w₀), hT ⟨mem_ball_self (lt_min hδ hr), hw₀⟩⟩,
    isPreconnected_of_forall ((0 : U), w₀) fun z hz => ?_⟩
  obtain ⟨⟨hzu, hzv⟩, hzc⟩ := hz
  set K := {v ∈ closedBall (0 : P) r | h 0 ≤ h (z.1, v)}
  obtain ⟨w, hw, hseg⟩ := exists_segment_sphere hr ((hconc z.1 (hBr _ hzu)).convex_ge _)
    (sep_subset _ _) hzv fun hK => not_lt.2 hK.2 hzc
  refine ⟨{z.1} ×ˢ segment ℝ z.2 w ∪ B ×ˢ sphere (0 : P) r, union_subset ?_ hT,
    Or.inr ⟨mem_ball_self (lt_min hδ hr), hw₀⟩, Or.inl ⟨rfl, left_mem_segment ℝ z.2 w⟩, ?_⟩
  · rintro ⟨u, v⟩ ⟨rfl : u = z.1, hv⟩
    exact ⟨⟨hzu, (hseg hv).1⟩, lt_of_not_ge fun hge => (hseg hv).2 ⟨(hseg hv).1, hge⟩⟩
  · exact IsPreconnected.union (z.1, w) ⟨rfl, right_mem_segment ℝ z.2 w⟩ ⟨hzu, hw⟩
      (isPreconnected_singleton.prod (convex_segment z.2 w).isPreconnected)
      ((convex_ball 0 _).isPreconnected.prod (isPreconnected_sphere hP 0 r))

omit [FiniteDimensional ℝ P] in
/-- At a point of non-zero derivative small neighbourhoods meet the strict sublevel in connected
sets. -/
theorem exists_nhds_isConnected_lt_of_fderiv_ne_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : V → ℝ} {a : V} (hk : ContDiffAt ℝ 2 k a)
    (hd : fderiv ℝ k a ≠ 0) {O : Set V} (hO : O ∈ 𝓝 a) :
    ∃ W ∈ 𝓝 a, W ⊆ O ∧ IsConnected (W ∩ {z | k z < k a}) := by
  have hf : HasStrictFDerivAt k (fderiv ℝ k a) a := hk.hasStrictFDerivAt (by norm_num)
  have hr : (fderiv ℝ k a).range = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
    exact fun h => hd (ContinuousLinearMap.coe_injective h)
  set φ := hf.implicitToOpenPartialHomeomorph k (fderiv ℝ k a) hr
  have ha : a ∈ φ.source := hf.mem_implicitToOpenPartialHomeomorph_source hr
  have hφa : φ a = (k a, 0) := hf.implicitToOpenPartialHomeomorph_self hr
  have hfst : ∀ z, (φ z).1 = k z := hf.implicitToOpenPartialHomeomorph_fst hr
  have himg : φ '' (φ.source ∩ interior O) ∈ 𝓝 (φ a) :=
    (φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior)
      inter_subset_left).mem_nhds ⟨a, ⟨ha, mem_interior_iff_mem_nhds.2 hO⟩, rfl⟩
  obtain ⟨r, hr₀, hball⟩ := Metric.mem_nhds_iff.1 himg
  set S := ball (φ a) r
  have hS : S ⊆ φ.target := hball.trans (image_subset_iff.2 fun z hz => φ.map_source hz.1)
  have hback : φ.symm '' S ⊆ interior O := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hball hy
    rw [φ.left_inv hz.1]
    exact hz.2
  refine ⟨φ.symm '' S, ?_, hback.trans interior_subset, ?_⟩
  · exact (φ.symm.isOpen_image_of_subset_source isOpen_ball hS).mem_nhds
      ⟨φ a, mem_ball_self hr₀, φ.left_inv ha⟩
  have htr : φ.symm '' S ∩ {z | k z < k a} = φ.symm '' (S ∩ {y | y.1 < k a}) := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      rw [mem_ofPred_eq, ← hfst, φ.right_inv (hS hy)] at hz
      exact hz
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rw [mem_ofPred_eq, ← hfst, φ.right_inv (hS hy)]
      exact hy'
  rw [htr]
  refine ⟨Nonempty.image _ ⟨(k a - r / 2, 0), ?_, ?_⟩, IsPreconnected.image ?_ _
    (φ.continuousOn_symm.mono (inter_subset_left.trans hS))⟩
  · rw [mem_ball, hφa, Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
      abs_of_pos (half_pos hr₀)]
    exact max_lt (half_lt_self hr₀) hr₀
  · show k a - r / 2 < k a
    linarith
  · exact ((convex_ball _ r).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ _).isLinear (k a))).isPreconnected

omit [FiniteDimensional ℝ P] in
/-- **Sublevels near a regular point or one of index at least two**: small neighbourhoods meet
the strict sublevel of the value at the point in connected sets. -/
theorem exists_nhds_isConnected_lt_of_regular_or_neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : V → ℝ} {a : V} (hk : ContDiffAt ℝ 2 k a)
    (hneg : fderiv ℝ k a = 0 → ∃ Q : Submodule ℝ V, 1 < Module.finrank ℝ Q ∧
      ∀ q ∈ Q, q ≠ 0 → fderiv ℝ (fderiv ℝ k) a q q < 0)
    {O : Set V} (hO : O ∈ 𝓝 a) :
    ∃ W ∈ 𝓝 a, W ⊆ O ∧ IsConnected (W ∩ {z | k z < k a}) := by
  by_cases hd : fderiv ℝ k a = 0
  swap
  · exact exists_nhds_isConnected_lt_of_fderiv_ne_zero hk hd hO
  obtain ⟨Q, hQ, hQneg⟩ := hneg hd
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl Q
  let e : (R × Q) ≃L[ℝ] V := (Submodule.prodEquivOfIsCompl R Q hR.symm).toContinuousLinearEquiv
  set h := fun z => k (a + e z)
  have hA : ∀ z, HasFDerivAt (fun z => a + e z) (e : R × Q →L[ℝ] V) z := fun z =>
    (e : R × Q →L[ℝ] V).hasFDerivAt.const_add a
  have hev : ∀ᶠ z in 𝓝 (0 : R × Q), DifferentiableAt ℝ k (a + e z) := by
    have hc : Tendsto (fun z => a + e z) (𝓝 0) (𝓝 a) :=
      (continuous_const.add e.continuous).tendsto' 0 a (by simp)
    exact hc.eventually ((hk.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have hfd : fderiv ℝ h =ᶠ[𝓝 0] fun z => fderiv ℝ k (a + e z) ∘L (e : R × Q →L[ℝ] V) :=
    hev.mono fun z hz => (hz.hasFDerivAt.comp z (hA z)).fderiv
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ k) (a + e 0) := by
    simpa using hk.fderiv_right (m := 1) le_rfl
  have hsnd : ∀ q : Q, fderiv ℝ (fderiv ℝ h) 0 (0, q) (0, q) =
      fderiv ℝ (fderiv ℝ k) a q q := fun q => by
    have hd2 : HasFDerivAt (fun z => fderiv ℝ k (a + e z) ∘L (e : R × Q →L[ℝ] V)) _ 0 :=
      ((h1.differentiableAt (by simp)).hasFDerivAt.comp (0 : R × Q) (hA 0)).clm_comp
        (hasFDerivAt_const (e : R × Q →L[ℝ] V) 0)
    rw [hfd.fderiv_eq, hd2.fderiv]
    simp [e]
  obtain ⟨W, hW, hWO, hWc⟩ := exists_nhds_isConnected_lt (h := h)
    (Module.lt_rank_of_lt_finrank (by exact_mod_cast hQ))
    ((show ContDiffAt ℝ 2 k (a + e 0) by simpa using hk).comp (0 : R × Q)
      (contDiffAt_const.add e.contDiff.contDiffAt))
    (by rw [hfd.eq_of_nhds]; simp [hd])
    (fun q hq => by rw [hsnd]; exact hQneg q q.2 fun h' => hq (Subtype.ext h'))
    ((continuous_const.add e.continuous).continuousAt.preimage_mem_nhds
      (show O ∈ 𝓝 (a + e 0) by simpa using hO))
  let ψ : (R × Q) ≃ₜ V := e.toHomeomorph.trans (Homeomorph.addLeft a)
  refine ⟨ψ '' W, ?_, image_subset_iff.2 hWO, ?_⟩
  · have := ψ.isOpenMap.image_mem_nhds hW
    simpa [ψ] using this
  · have hh0 : h 0 = k a := by simp [h]
    rw [← image_inter_preimage,
      show (ψ ⁻¹' {z | k z < k a}) = {z | h z < h 0} by rw [hh0]; rfl]
    exact hWc.image _ ψ.continuous.continuousOn

omit [FiniteDimensional ℝ P] in
/-- Connected traces of a strict sublevel pass to the values of a parametrisation that is open at
the point. -/
theorem exists_nhds_isConnected_lt_comp {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    {h : X → ℝ} {ψ : V → X} {a : V} {N : Set V} (hN : N ∈ 𝓝 a) (hψ : ContinuousOn ψ N)
    (hopen : ∀ W ∈ 𝓝 a, ψ '' W ∈ 𝓝 (ψ a)) {k : V → ℝ} (hk : ∀ v ∈ N, k v = h (ψ v))
    (hloc : ∀ O ∈ 𝓝 a, ∃ W ∈ 𝓝 a, W ⊆ O ∧ IsConnected (W ∩ {z | k z < k a}))
    {O : Set X} (hO : O ∈ 𝓝 (ψ a)) :
    ∃ W ∈ 𝓝 (ψ a), W ⊆ O ∧ IsConnected (W ∩ {z | h z < h (ψ a)}) := by
  obtain ⟨W, hW, hWO, hWc⟩ := hloc (N ∩ ψ ⁻¹' O)
    (inter_mem hN ((hψ.continuousAt hN).preimage_mem_nhds hO))
  refine ⟨ψ '' W, hopen W hW, image_subset_iff.2 fun v hv => (hWO hv).2, ?_⟩
  have htr : ψ '' W ∩ {z | h z < h (ψ a)} = ψ '' (W ∩ {v | k v < k a}) := by
    ext z
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      refine ⟨v, ⟨hv, ?_⟩, rfl⟩
      rw [mem_ofPred_eq, hk v (hWO hv).1, hk a (mem_of_mem_nhds hN)]
      exact hz
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
      rw [mem_ofPred_eq, hk v (hWO hv).1, hk a (mem_of_mem_nhds hN)] at hv'
      exact ⟨⟨v, hv, rfl⟩, hv'⟩
  rw [htr]
  exact hWc.image _ (hψ.mono fun v hv => (hWO hv.1).1)

end Goldman.CompactErgodicity
