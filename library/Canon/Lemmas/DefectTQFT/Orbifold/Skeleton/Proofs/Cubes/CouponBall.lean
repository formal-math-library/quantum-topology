/-
Balls in which coupons with straight legs are standard.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameTubes
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexChart
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.PlaqueTube
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.StandardSlab
import Canon.Lemmas.RibbonGraph.SmoothLegs

/-!
# Balls in which coupons are standard

A coupon whose legs continue its plaque smoothly is the standard coupon in suitable coordinates of a
ball.

## Main definitions

* `DefectTQFT.IsCouponBall D O c x K τ`: in the coordinates `K` the coupon `c` is the standard one.

## Main results

* `DefectTQFT.exists_isCouponBall`: coupons with straight legs are standard in a ball.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter SkeinStructure.GraphBasis
open RibbonDiagramB (leg square)
open TangleB (revParam revParam_revParam revParam_contDiff)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B) (c : Fin D.graph.coupons)
  (x : ∀ top, Fin (D.graph.legs c top).length → ℝ)

/-- **In the coordinates `K` the coupon `c` is the standard coupon** with legs over the places `x`,
continued straight on beyond the faces of the cube, and all of space goes into `O`.  The leg `i` of
the side `top` is at the distance `u` from the coupon, in the parameter of the standard leg, where
the ribbon is at the distance `τ top i u` from its end, in its own parameter. -/
structure IsCouponBall (O : Set (ℝ × ℝ × ℝ)) (K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (τ : ∀ top, Fin (D.graph.legs c top).length → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ K
  injective : Function.Injective K
  det3_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ K p (1, 0, 0)) (fderiv ℝ K p (0, 1, 0)) (fderiv ℝ K p (0, 0, 1))
  mem (p : ℝ × ℝ × ℝ) : K p ∈ O
  plaque_eq (q : ℝ × ℝ) (hq : q ∈ unitSquare) : K (square q) = D.plaque c q
  time_contDiff (top : Bool) (i : Fin (D.graph.legs c top).length) : ContDiff ℝ ∞ (τ top i)
  time_pos (top : Bool) (i : Fin (D.graph.legs c top).length) (u : ℝ) : 0 < deriv (τ top i) u
  time_zero (top : Bool) (i : Fin (D.graph.legs c top).length) : τ top i 0 = 0
  time_lt (top : Bool) (i : Fin (D.graph.legs c top).length) (u : ℝ) : τ top i u < 1 / 2
  leg_eq (top : Bool) (i : Fin (D.graph.legs c top).length) (u : ℝ) (hu : 0 ≤ u) :
    K (leg top (x top i) (revParam (!top) u)) = D.strand ((D.graph.legs c top).get i).1
      (revParam ((D.graph.legs c top).get i).2 (τ top i u))
  framing_eq (top : Bool) (i : Fin (D.graph.legs c top).length) (u : ℝ) (hu : 0 ≤ u) :
    ∃ μ > (0 : ℝ), fderiv ℝ K (leg top (x top i) (revParam (!top) u)) (1, 0, 0) =
      μ • D.framing ((D.graph.legs c top).get i).1
        (revParam ((D.graph.legs c top).get i).2 (τ top i u))
  /-- Nothing else of the ribbons is in the ball. -/
  strand_mem (r : Fin D.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : D.strand r s ∈ range K) : ∃ top i, ((D.graph.legs c top).get i).1 = r ∧
      ∃ u, 0 ≤ u ∧ s = revParam ((D.graph.legs c top).get i).2 (τ top i u)
  /-- No other coupon meets the ball. -/
  plaque_notMem (c' : Fin D.graph.coupons) (hc : c' ≠ c) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    D.plaque c' q ∉ range K

variable {D c x}

/-- The height of a standard leg at the distance `u` from the coupon. -/
theorem leg_height (top : Bool) (y u : ℝ) : (leg top y (revParam (!top) u)).2.2 =
    1 / 3 + level top / 3 + outward top * u / 3 := by
  cases top <;> simp only [RibbonDiagramB.leg, revParam, level, outward, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, if_false, if_true] <;> ring

/-- **Coupons with straight legs are standard in a ball.** -/
theorem exists_isCouponBall (h : D.HasSmoothLegs c x) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (hcO : ∀ q ∈ unitSquare, D.plaque c q ∈ O) :
    ∃ K τ, IsCouponBall D c x O K τ := by
  classical
  obtain ⟨hx, hxm, κ, hκ, hκP, hleg⟩ := h
  choose m hm ε hε hleg using hleg
  have hPc := D.plaque_contDiff c
  -- the derivatives on the plaque
  have hdκ : ∀ q ∈ unitSquare, fderiv ℝ κ q = fderiv ℝ (D.plaque c) q := fun q hq => by
    have hu : UniqueDiffWithinAt ℝ unitSquare q :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
    exact hu.eq (hκ.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt
      (((hPc.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt).congr hκP (hκP hq))
  -- the ends of the legs
  let ι := Σ top, Fin (D.graph.legs c top).length
  let b (i : ι) : ℝ × ℝ := (x i.1 i.2, level i.1)
  have hbm : ∀ i : ι, b i ∈ unitSquare := fun i =>
    ⟨Ioo_subset_Icc_self (hxm i.1 i.2),
      show level i.1 ∈ Icc (0 : ℝ) 1 by cases i.1 <;> simp [level]⟩
  have hb : Function.Injective b := by
    rintro ⟨top, i⟩ ⟨top', i'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    obtain rfl : top = top' := by cases top <;> cases top' <;> simp_all [level]
    exact congrArg (Sigma.mk top) ((hx top).injective h1)
  let rib (i : ι) : Fin D.graph.ribbons × Bool := (D.graph.legs c i.1).get i.2
  let ν (i : ι) (q : ℝ × ℝ) : ℝ × ℝ × ℝ := D.framing (rib i).1
    (revParam (rib i).2 (outward i.1 * (q.2 - level i.1) / m i.1 i.2))
  have hν : ∀ i, ContDiff ℝ ∞ (ν i) := fun i => (D.framing_contDiff _).comp
    ((revParam_contDiff _).comp
      ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).div_const _))
  have hend : ∀ i, D.strand (rib i).1 (level (rib i).2) = D.plaque c (b i) := fun i => by
    have h := hleg i.1 i.2 0 ⟨le_rfl, (hε _ _).le⟩
    rw [mul_zero, mul_zero, add_zero, hκP (hbm i)] at h
    rw [← h]
    congr 1
    cases h' : (rib i).2 <;> simp only [rib] at h' <;> simp [revParam, level]
  have hpos : ∀ i, 0 < det3 (fderiv ℝ κ (b i) (1, 0)) (fderiv ℝ κ (b i) (0, 1)) (ν i (b i)) := by
    intro i
    obtain ⟨xs, -, hxs, hF⟩ := D.legs_attached c i.1
    rw [List.forall₂_iff_get] at hF
    have hi := hF.2 i.2 i.2.2 (hF.1 ▸ i.2.2)
    have hmem : (xs.get ⟨i.2, hF.1 ▸ i.2.2⟩, level i.1) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), (hbm i).2⟩
    have e := (D.plaque_injective c c _ _ hmem (hbm i) (hi.1.symm.trans (hend i))).2
    have h := hi.2.2
    rw [e] at h
    rw [hdκ _ (hbm i)]
    convert h using 2
    show D.framing _ (revParam _ (_ * ((b i).2 - _) / _)) = _
    rw [show (b i).2 - level i.1 = 0 from sub_self _, mul_zero, zero_div]
    congr 1
    cases h' : (rib i).2 <;> simp only [rib] at h' <;> simp [revParam, level]
  obtain ⟨Φ, hΦ, hΦsq, hΦdet, hΦν⟩ := exists_plaqueTube_of_normals hκ
    (fun q hq => by rw [hdκ q hq]; exact D.plaque_immersion c q hq) hb hν hpos
  have hsmall : ∀ {P : ι → ℝ → Prop}, (∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), P i t) → ∃ t > 0, ∀ i, P i t :=
    fun h => let ⟨t, h, ht⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists; ⟨t, ht, h⟩
  have hlt : ∀ a d : ℝ, 0 < d → ∀ᶠ t in 𝓝[>] (0 : ℝ), a * t < d := fun a d hd =>
    (((continuous_const_mul a).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hd
  obtain ⟨ρ, hρ, hΦρ⟩ : ∃ ρ > 0, ∀ i, ∀ q ∈ Metric.ball (b i) ρ,
      fderiv ℝ Φ (square q) (1, 0, 0) = ν i q := hsmall fun i => by
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hΦν i)
    filter_upwards [hlt 1 ρ hρ] with t ht q hq
    exact h q (Metric.ball_subset_ball (by linarith) hq)
  -- the coordinates are an embedding near the plaque
  set core : Set (ℝ × ℝ × ℝ) := square '' unitSquare
  have hcorec : IsCompact core := (isCompact_Icc.prod isCompact_Icc).image
    (by unfold RibbonDiagramB.square; fun_prop)
  obtain ⟨r₀, hr₀, hr₀inj, hr₀m⟩ := exists_tubeRadius hΦ hcorec
    (by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
      rw [hΦsq, hΦsq, hκP hq, hκP hq'] at h
      rw [(D.plaque_injective c c q q' hq hq' h).2])
    (by rintro _ ⟨q, hq, rfl⟩; exact hΦdet q hq) hO
    (by rintro _ ⟨q, hq, rfl⟩; rw [hΦsq, hκP hq]; exact hcO q hq)
  obtain ⟨η, hη, hηm⟩ : ∃ η > 0, ∀ i : ι, η ≤ ε i.1 i.2 ∧ m i.1 i.2 * η < 3 * r₀ ∧ η < 1 / 2 :=
    hsmall fun i => by
      filter_upwards [hlt 1 _ (hε i.1 i.2), hlt (m i.1 i.2) (3 * r₀) (by positivity),
        hlt 1 (1 / 2) (by norm_num)] with t h1 h2 h3
      exact ⟨by linarith, h2, by linarith⟩
  -- the rest of the diagram
  let J (r : Fin D.graph.ribbons) : Set ℝ := {s | ∃ i : ι, (rib i).1 = r ∧ revParam (rib i).2 s < η}
  have hJ : ∀ r, IsOpen (J r) := fun r => by
    have : J r = ⋃ i ∈ {i : ι | (rib i).1 = r}, revParam (rib i).2 ⁻¹' Iio η := by
      ext s
      simp only [J, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Iio, exists_prop]
    rw [this]
    exact isOpen_biUnion fun i _ => isOpen_Iio.preimage (revParam_contDiff _).continuous
  set rest : Set (ℝ × ℝ × ℝ) := (⋃ c' ∈ {c' | c' ≠ c}, D.plaque c' '' unitSquare) ∪
    ⋃ r, D.strand r '' (Icc 0 1 \ J r)
  have hrest : IsClosed rest := (IsCompact.union ((Set.toFinite _).isCompact_biUnion fun c' _ =>
      (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c').continuous)
    (isCompact_iUnion fun r =>
      (isCompact_Icc.diff (hJ r)).image (D.strand_contDiff r).continuous)).isClosed
  have hPrest : ∀ q ∈ unitSquare, D.plaque c q ∉ rest := by
    rintro q hq (h | h)
    · obtain ⟨c', hne, q', hq', e⟩ := mem_iUnion₂.1 h
      exact hne (D.plaque_injective c' c q' q hq' hq e).1
    · obtain ⟨r, s, ⟨hs, hsJ⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨e', top, hl, hs', -⟩ := D.strand_plaque r c s q hs hq e
      obtain ⟨i, hi⟩ := List.get_of_mem hl
      refine hsJ ⟨⟨top, i⟩, by simp only [rib, hi], ?_⟩
      simp only [rib, hi, hs']
      cases e' <;> simpa [revParam, level]
  obtain ⟨r₂, hr₂, hr₂m⟩ := hcorec.exists_thickening_subset_open
    (hrest.isOpen_compl.preimage hΦ.continuous) (by
      rintro _ ⟨q, hq, rfl⟩
      rw [mem_preimage, hΦsq, hκP hq]
      exact hPrest q hq)
  obtain ⟨r, hr, hrm⟩ : ∃ r > 0, (r < r₀ ∧ r < r₂ ∧ 3 * r < ρ) ∧
      ∀ i : ι, 3 * r < m i.1 i.2 * η := by
    obtain ⟨r, ⟨h, h'⟩, hr⟩ := (((hlt 1 r₀ hr₀).and ((hlt 1 r₂ hr₂).and (hlt 3 ρ hρ))).and
      (eventually_all.2 fun i : ι => hlt 3 (m i.1 i.2 * η) (mul_pos (hm _ _) hη))
        |>.and self_mem_nhdsWithin).exists
    exact ⟨r, hr, ⟨by linarith [h.1], by linarith [h.2.1], h.2.2⟩, h'⟩
  obtain ⟨F, S, hF, hFinj, hFdet, hFm, hFsq, hFS, hS, hFleg⟩ := exists_standardSlab hr
  have hFr₀ : ∀ p, F p ∈ Metric.thickening r₀ core := fun p =>
    Metric.thickening_mono hrm.1.1.le core (hFm p)
  have hFr₂ : ∀ p, Φ (F p) ∉ rest := fun p =>
    hr₂m (Metric.thickening_mono hrm.1.2.1.le core (hFm p))
  have hSmono := strictMono_of_deriv_pos hS.deriv_pos
  -- the times
  let base (top : Bool) : ℝ := 1 / 3 + level top / 3
  have hbase : ∀ top, base top ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun top => by
    cases top <;> simp only [base, level, Bool.false_eq_true, if_false, if_true] <;> norm_num
  have hSbase : ∀ top, S (base top) = base top := fun top => hS.eq_self _ (hbase top)
  let τ (top : Bool) (i : Fin (D.graph.legs c top).length) (u : ℝ) : ℝ :=
    outward top * 3 * (S (base top + outward top * u / 3) - base top) / m top i
  have hsq1 : ∀ top, outward top * outward top = 1 := fun top => by cases top <;> norm_num [outward]
  have hτd : ∀ top i u, HasDerivAt (τ top i)
      (deriv S (base top + outward top * u / 3) / m top i) u := fun top i u => by
    have h := ((((hS.contDiff.differentiable (by simp) _).hasDerivAt.comp u
      ((((hasDerivAt_id u).const_mul (outward top)).div_const 3).const_add (base top))).sub_const
        (base top)).const_mul (outward top * 3)).div_const (m top i)
    refine h.congr_deriv ?_
    rw [show outward top * 3 *
        (deriv S (base top + outward top * id u / 3) * (outward top * 1 / 3)) =
      outward top * outward top * deriv S (base top + outward top * u / 3) by simp only [id]; ring,
      hsq1, one_mul]
  have hτr : ∀ top i u, m top i * τ top i u < 3 * r := fun top i u => by
    have h1 := hS.mem (base top + outward top * u / 3)
    rw [mul_div_cancel₀ _ (hm _ _).ne']
    cases top <;>
      simp only [outward, base, level, Bool.false_eq_true, if_false, if_true] at h1 ⊢ <;>
      linarith [h1.1, h1.2]
  have hτlt : ∀ top i u, τ top i u < η := fun top i u =>
    lt_of_mul_lt_mul_left ((hτr top i u).trans (hrm.2 ⟨top, i⟩)) (hm _ _).le
  have hτ0 : ∀ top i u, 0 ≤ u → 0 ≤ τ top i u := fun top i u hu => by
    refine div_nonneg ?_ (hm _ _).le
    have h2 := hSbase top
    cases top
    · have := hSmono.monotone (show base false + outward false * u / 3 ≤ base false by
        simp only [outward, Bool.false_eq_true, if_false]; linarith)
      simp only [outward, Bool.false_eq_true, if_false] at this ⊢
      linarith
    · have := hSmono.monotone (show base true ≤ base true + outward true * u / 3 by
        simp only [outward, if_true]; linarith)
      simp only [outward, if_true] at this ⊢
      linarith
  have hτm : ∀ top i u, outward top * (m top i * τ top i u) =
      3 * (S (base top + outward top * u / 3) - base top) := fun top i u => by
    simp only [τ]
    rw [mul_div_cancel₀ _ (hm top i).ne', ← mul_assoc, ← mul_assoc, hsq1, one_mul]
  have hside : ∀ (top : Bool) u, 0 ≤ u →
      if top then 0 ≤ revParam (!top) u else revParam (!top) u ≤ 1 :=
    fun top u hu => by cases top <;> simpa [revParam]
  have hpt : ∀ top i u, 0 ≤ u → F (leg top (x top i) (revParam (!top) u)) =
      square (x top i, level top + outward top * (m top i * τ top i u)) := fun top i u hu => by
    rw [(hFleg top _ (hxm top i) _ (hside top u hu)).1, leg_height, hτm]
    simp only [RibbonDiagramB.square, Prod.mk.injEq, true_and]
    simp only [base]
    ring
  refine ⟨Φ ∘ F, τ, hΦ.comp hF, fun p p' h => hFinj (hr₀inj (hFr₀ p) (hFr₀ p') h), fun p => ?_,
    fun p => (hr₀m _ (hFr₀ p)).1, fun q hq => ?_, fun top i => ?_, fun top i u => ?_,
    fun top i => ?_, fun top i u => (hτlt top i u).trans (hηm ⟨top, i⟩).2.2, fun top i u hu => ?_,
    fun top i u hu => ?_, fun r' s hs => ?_, fun c' hc q hq => ?_⟩
  · rw [fderiv_comp p (hΦ.differentiable (by simp) _) (hF.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [det3_map]
    exact mul_pos (hr₀m _ (hFr₀ p)).2 (hFdet p)
  · rw [Function.comp_apply, hFsq q hq, hΦsq, hκP hq]
  · exact (contDiff_const.mul ((hS.contDiff.comp (contDiff_const.add ((contDiff_const.mul
      contDiff_id).div_const _))).sub contDiff_const)).div_const _
  · rw [(hτd top i u).deriv]
    exact div_pos (hS.deriv_pos _) (hm _ _)
  · simp only [τ, mul_zero, zero_div, add_zero, hSbase, sub_self]
  · rw [Function.comp_apply, hpt top i u hu, hΦsq]
    exact (hleg top i _ ⟨hτ0 top i u hu, (hτlt top i u).le.trans (hηm ⟨top, i⟩).1⟩).symm
  · obtain ⟨μ, hμ, h⟩ := (hFleg top _ (hxm top i) _ (hside top u hu)).2
    refine ⟨μ, hμ, ?_⟩
    set q : ℝ × ℝ := (x top i, level top + outward top * (m top i * τ top i u)) with hq
    have hqb : q ∈ Metric.ball (b ⟨top, i⟩) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      show max 0 |level top + outward top * (m top i * τ top i u) - level top| < ρ
      rw [add_sub_cancel_left, abs_mul, show |outward top| = 1 by cases top <;> norm_num [outward],
        one_mul, abs_of_nonneg (mul_nonneg (hm _ _).le (hτ0 top i u hu))]
      exact max_lt hρ ((hτr top i u).trans hrm.1.2.2)
    rw [fderiv_comp _ (hΦ.differentiable (by simp) _) (hF.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, h, hpt top i u hu, ← hq,
      show ((μ, 0, 0) : ℝ × ℝ × ℝ) = μ • (1, 0, 0) by simp, map_smul, hΦρ ⟨top, i⟩ q hqb]
    show μ • D.framing _ (revParam _ (outward top * (q.2 - level top) / m top i)) = _
    rw [hq, add_sub_cancel_left, ← mul_assoc, hsq1, one_mul, mul_div_cancel_left₀ _ (hm _ _).ne']
  · rintro ⟨p, hp⟩
    obtain ⟨⟨top, i⟩, rfl, hi⟩ : s ∈ J r' := by
      by_contra hJs
      exact hFr₂ p (Or.inr (mem_iUnion.2 ⟨r', s, ⟨hs, hJs⟩, hp.symm⟩))
    set t := revParam (rib ⟨top, i⟩).2 s with ht
    have ht0 : 0 ≤ t := ((revParam_mem_Icc_iff (e := (rib ⟨top, i⟩).2)).2 hs).1
    have hst : revParam (rib ⟨top, i⟩).2 t = s := revParam_revParam _ _
    have hl := hleg top i t ⟨ht0, hi.le.trans (hηm ⟨top, i⟩).1⟩
    set q : ℝ × ℝ := (x top i, level top + outward top * (m top i * t)) with hq
    have hqr : square q ∈ Metric.thickening r₀ core := by
      refine Metric.mem_thickening_iff.2 ⟨_, ⟨b ⟨top, i⟩, hbm _, rfl⟩, ?_⟩
      have h1 : m top i * t < 3 * r₀ :=
        (mul_lt_mul_of_pos_left hi (hm _ _)).trans (hηm ⟨top, i⟩).2.1
      have h2 : 0 ≤ m top i * t := mul_nonneg (hm _ _).le ht0
      simp only [RibbonDiagramB.square, Prod.dist_eq, Real.dist_eq, hq, b, sub_self, abs_zero]
      refine max_lt hr₀ (max_lt hr₀ ?_)
      cases top <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;> rw [abs_lt] <;>
        constructor <;> linarith
    have hFp : F p = square q := hr₀inj (hFr₀ p) hqr
      ((hp.trans (congrArg _ hst.symm)).trans (hl.trans (hΦsq q).symm))
    have hSp : S p.2.2 - base top = outward top * (m top i * t) / 3 := by
      rw [← hFS, hFp]
      simp only [RibbonDiagramB.square, hq, base]
      ring
    refine ⟨top, i, rfl, outward top * 3 * (p.2.2 - base top), ?_, ?_⟩
    · have h2 : 0 ≤ m top i * t := mul_nonneg (hm _ _).le ht0
      have h3 := hSbase top
      cases top <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hSp ⊢
      · linarith [hSmono.le_iff_le.1 (show S p.2.2 ≤ S (base false) by linarith)]
      · linarith [hSmono.le_iff_le.1 (show S (base true) ≤ S p.2.2 by linarith)]
    · rw [← hst]
      congr 1
      simp only [τ]
      rw [show base top + outward top * (outward top * 3 * (p.2.2 - base top)) / 3 =
        base top + outward top * outward top * (p.2.2 - base top) by ring, hsq1, one_mul,
        add_sub_cancel, hSp, show outward top * 3 * (outward top * (m top i * t) / 3) =
        outward top * outward top * (m top i * t) by ring, hsq1, one_mul,
        mul_div_cancel_left₀ _ (hm _ _).ne']
  · rintro ⟨p, hp⟩
    exact hFr₂ p (Or.inl (mem_iUnion₂.2 ⟨c', hc, q, hq, hp.symm⟩))

end DefectTQFT

end
