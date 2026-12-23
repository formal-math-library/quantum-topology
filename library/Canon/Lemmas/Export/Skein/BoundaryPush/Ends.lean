/-
The directions of arcs at marked points, after a push upwards in a chart.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Family
import Canon.Skein.SimpleMulticurveClass

/-!
# The ends of pushed arcs

At a marked point a push upwards in a chart moves the vector `u` along which an arc leaves the
point to `u + κ ‖u‖ e₀`, for a small `κ ≥ 0` which depends on the marked point only.  So arcs that
leave a marked point along different rays still do after the push, and where `κ > 0` they leave
the boundary transversely.

## Main results

* `Export.BoundaryPush.IsProfile.exists_outward_push`
* `Export.BoundaryPush.not_sameRay_lift`, `Export.BoundaryPush.lift_apply_zero_pos`
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.BoundaryPush

open Skein.HomotopicMulticurves

/-- The vector `u` moved upwards by `κ` times its length. -/
def lift (κ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := u + (κ * ‖u‖) • up

theorem lift_zero_left (u : EuclideanSpace ℝ (Fin 2)) : lift 0 u = u := by simp [lift]

theorem lift_apply_zero (κ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : lift κ u 0 = u 0 + κ * ‖u‖ := by
  simp [lift]

/-- Where the move is positive, vectors that do not point below the horizontal point above it. -/
theorem lift_apply_zero_pos {κ : ℝ} (hκ : 0 < κ) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (h0 : 0 ≤ u 0) : 0 < lift κ u 0 := by
  rw [lift_apply_zero]
  exact add_pos_of_nonneg_of_pos h0 (mul_pos hκ (norm_pos_iff.2 hu))

theorem norm_sub_le_norm_lift_sub {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 2)
    (u v : EuclideanSpace ℝ (Fin 2)) : ‖u - v‖ ≤ 2 * ‖lift κ u - lift κ v‖ := by
  have h2 : lift κ u - lift κ v = (u - v) + (κ * (‖u‖ - ‖v‖)) • up := by
    simp only [lift]
    module
  have h3 : ‖(κ * (‖u‖ - ‖v‖)) • up‖ ≤ 1 / 2 * ‖u - v‖ := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg h0]
    exact mul_le_mul h1 (abs_norm_sub_norm_le u v) (abs_nonneg _) (by norm_num)
  have h4 := norm_sub_le_norm_add (u - v) ((κ * (‖u‖ - ‖v‖)) • up)
  rw [h2]
  linarith

/-- Different rays stay different. -/
theorem not_sameRay_lift {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 2) {u v : EuclideanSpace ℝ (Fin 2)}
    (h : ¬SameRay ℝ u v) : ¬SameRay ℝ (lift κ u) (lift κ v) := by
  have hne : ∀ w, w ≠ 0 → lift κ w ≠ 0 := fun w hw h2 => by
    have h3 := norm_sub_le_norm_lift_sub h0 h1 w 0
    have h4 : lift κ 0 = 0 := by simp [lift]
    rw [h2, h4, sub_zero, sub_zero, norm_zero, mul_zero, norm_le_zero_iff] at h3
    exact hw h3
  have hu : u ≠ 0 := fun e => h (e ▸ SameRay.zero_left v)
  have hv : v ≠ 0 := fun e => h (e ▸ SameRay.zero_right u)
  intro h2
  obtain ⟨r, hr, e⟩ := (exists_pos_right_iff_sameRay (hne u hu) (hne v hv)).2 h2
  have h3 : lift κ (r • v) = r • lift κ v := by
    simp only [lift, norm_smul, Real.norm_of_nonneg hr.le]
    module
  have h4 := norm_sub_le_norm_lift_sub h0 h1 u (r • v)
  rw [h3, e, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h4
  exact h (h4 ▸ SameRay.sameRay_pos_smul_left v hr)

/-- The norm of a curve through the origin has a one-sided derivative there. -/
theorem hasDerivWithinAt_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    {v : V} {D : Set ℝ} {t ε : ℝ} (hf : HasDerivWithinAt f v D t) (h0 : f t = 0)
    (hε : ∀ r ∈ D, |r - t| = ε * (r - t)) :
    HasDerivWithinAt (fun r => ‖f r‖) (ε * ‖v‖) D t := by
  rw [hasDerivWithinAt_iff_isLittleO] at hf ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hf
  refine Asymptotics.IsBigO.of_bound 1 (eventually_mem_nhdsWithin.mono fun r hr => ?_)
  have h1 : ‖f r‖ - ‖f t‖ - (r - t) • (ε * ‖v‖) = ‖f r‖ - ‖(r - t) • v‖ := by
    rw [h0, norm_zero, sub_zero, norm_smul, Real.norm_eq_abs, hε r hr, smul_eq_mul]
    ring
  rw [h1, one_mul, h0, sub_zero, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The velocity of a curve is its velocity in the preferred chart. -/
theorem mfderivWithin_apply_one {g : ℝ → S} {D : Set ℝ} {t : ℝ}
    (hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) g D t) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g D t (1 : ℝ) =
      derivWithin (fun r => extChartAt (𝓡∂ 2) (g t) (g r)) D t := by
  refine (DFunLike.congr_fun hg.mfderivWithin (1 : ℝ)).trans ?_
  have hD : (extChartAt 𝓘(ℝ) t).symm ⁻¹' D ∩ range 𝓘(ℝ) = D := by
    rw [modelWithCornersSelf_coe, range_id, inter_univ]
    rfl
  rw [hD]
  rfl

variable {M : Set S}

open Classical in
/-- The side on which an arc lies of its end of parameter `t`. -/
def endSign (t : ℝ) : ℝ := if t = 1 then -1 else 1

theorem endSign_mul_self (t : ℝ) : endSign t * endSign t = 1 := by
  unfold endSign
  split_ifs <;> norm_num

theorem abs_sub_eq_endSign {t r : ℝ} (ht : t = 0 ∨ t = 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    |r - t| = endSign t * (r - t) := by
  rcases ht with rfl | rfl
  · rw [endSign, if_neg zero_ne_one, one_mul, sub_zero, abs_of_nonneg hr.1]
  · rw [endSign, if_pos rfl, abs_of_nonpos (by linarith [hr.2]), neg_one_mul]

/-- The derivative at an end of a curve of the plane moved upwards by a multiple of the distance
to the end. -/
theorem eq_lift_of_hasDerivWithinAt {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u v : EuclideanSpace ℝ (Fin 2)} {t s κ : ℝ} (ht : t = 0 ∨ t = 1)
    (hf : HasDerivWithinAt f (endSign t • u) (Icc 0 1) t)
    (hg : HasDerivWithinAt g (endSign t • v) (Icc 0 1) t)
    (h : g =ᶠ[𝓝[Icc 0 1] t] fun r => f r + (s * (κ * ‖f r - f t‖)) • up) : v = lift (s * κ) u := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have h3 := hasDerivWithinAt_norm (hf.sub_const (f t)) (sub_self _)
    fun r hr => abs_sub_eq_endSign ht hr
  have h5 := (hf.add (((h3.const_mul κ).const_mul s).smul_const up)).congr_of_eventuallyEq h
    (h.self_of_nhdsWithin htI)
  have h6 := (uniqueDiffOn_Icc zero_lt_one t htI).eq_deriv _ hg h5
  have h7 : ‖endSign t • u‖ = ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← sq_eq_sq₀ (by positivity) (norm_nonneg _), mul_pow, sq_abs,
      sq, endSign_mul_self, one_mul]
  have h8 := congrArg (endSign t • ·) h6
  simp only [smul_smul, endSign_mul_self, one_smul, h7, smul_add] at h8
  rw [h8, lift]
  congr 2
  linear_combination (s * κ * ‖u‖) * endSign_mul_self t

section Arcs

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] [IsManifold (𝓡∂ 2) ∞ S]
  {c c' : MarkedCurve (𝓡∂ 2) S M} {t : ℝ}

/-- A curve leaves each of its points in some direction. -/
theorem outward_ne_zero (ht : t ∈ MarkedCurve.domain c.loop) : c.outward t ≠ 0 := by
  have h : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ) ≠ 0 :=
    fun h => c.2.2.2.2.1 t ht (ContinuousLinearMap.ext_ring h)
  by_cases h1 : t = 1
  · exact (if_pos h1).trans_ne (neg_ne_zero.2 h)
  · exact (if_neg h1).trans_ne h

/-- The vector along which an arc leaves one of its ends is its derivative in the preferred
chart, up to the sign. -/
theorem hasDerivWithinAt_outward (hc : c.loop = false) (ht : t = 0 ∨ t = 1) :
    HasDerivWithinAt (fun r => extChartAt (𝓡∂ 2) (c.toFun t) (c.toFun r))
      (endSign t • (c.outward t : EuclideanSpace ℝ (Fin 2))) (Icc 0 1) t := by
  have hdom : MarkedCurve.domain c.loop = Icc 0 1 := by rw [hc]; rfl
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ c.toFun (MarkedCurve.domain c.loop) := c.2.2.2.1
  rw [hdom] at hs
  have h1 : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) c.toFun (Icc 0 1) t :=
    (hs t htI).mdifferentiableWithinAt (by simp)
  have h2 : DifferentiableWithinAt ℝ (fun r => extChartAt (𝓡∂ 2) (c.toFun t) (c.toFun r))
      (Icc 0 1) t :=
    (((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt
      (by simp)).comp_mdifferentiableWithinAt t h1).differentiableWithinAt
  have h3 : endSign t • (c.outward t : EuclideanSpace ℝ (Fin 2)) =
      derivWithin (fun r => extChartAt (𝓡∂ 2) (c.toFun t) (c.toFun r)) (Icc 0 1) t := by
    rw [← mfderivWithin_apply_one h1, endSign]
    by_cases h : t = 1
    · rw [if_pos h, show c.outward t = -mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun
        (MarkedCurve.domain c.loop) t (1 : ℝ) from if_pos h, hdom]
      exact (neg_one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).trans (neg_neg _)
    · rw [if_neg h, show c.outward t = mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun
        (MarkedCurve.domain c.loop) t (1 : ℝ) from if_neg h, hdom]
      exact one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))
  rw [h3]
  exact h2.hasDerivWithinAt

/-- An arc does not leave a boundary point downwards. -/
theorem zero_le_outward_apply_zero (hc : c.loop = false) (ht : t = 0 ∨ t = 1)
    (hb : (𝓡∂ 2).IsBoundaryPoint (c.toFun t)) :
    0 ≤ (c.outward t : EuclideanSpace ℝ (Fin 2)) 0 := by
  set u : EuclideanSpace ℝ (Fin 2) := c.outward t with hu
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have h1 : HasDerivWithinAt (fun r => extChartAt (𝓡∂ 2) (c.toFun t) (c.toFun r) 0)
      (endSign t * u 0) (Icc 0 1) t := by
    have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hasDerivWithinAt_outward hc ht)
    exact h0
  have h2 : extChartAt (𝓡∂ 2) (c.toFun t) (c.toFun t) 0 = 0 := by
    by_contra h
    have h3 : 0 ≤ extChartAt (𝓡∂ 2) (c.toFun t) (c.toFun t) 0 :=
      (chartAt (EuclideanHalfSpace 2) (c.toFun t) (c.toFun t)).2
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((Manifold.isInteriorPoint_iff_pos _ (mem_chart_source _ _)).2 (h3.lt_of_ne' h)) hb
  have h4 := hasDerivWithinAt_norm h1 h2 fun r hr => abs_sub_eq_endSign ht hr
  have h5 : (fun r => ‖extChartAt (𝓡∂ 2) (c.toFun t) (c.toFun r) 0‖) =
      fun r => extChartAt (𝓡∂ 2) (c.toFun t) (c.toFun r) 0 := funext fun r =>
    Real.norm_of_nonneg (chartAt (EuclideanHalfSpace 2) (c.toFun t) (c.toFun r)).2
  rw [h5] at h4
  have h6 := (uniqueDiffOn_Icc zero_lt_one t htI).eq_deriv _ h1 h4
  have h7 : u 0 = ‖endSign t * u 0‖ := by
    have h8 := congrArg (endSign t * ·) h6
    simp only [← mul_assoc, endSign_mul_self, one_mul] at h8
    exact h8
  rw [h7]
  exact norm_nonneg _

variable {b : S} {K : Set (EuclideanSpace ℝ (Fin 2))} {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
  {s : ℝ}

/-- At the marked point at which the push is conical it lifts the vectors along which the arcs
leave. -/
theorem IsProfile.outward_push_of_eq (h : IsProfile M b K χ) (hs : s ∈ Icc (0 : ℝ) 1) {κ : ℝ}
    (hκ : ∀ᶠ y in 𝓝 (extChartAt (𝓡∂ 2) b b), χ y = κ * ‖y - extChartAt (𝓡∂ 2) b b‖)
    (hc : c.loop = false) (hc' : c'.loop = false) (he : ∀ t, c'.toFun t = push b χ s (c.toFun t))
    (ht : t = 0 ∨ t = 1) (hb : c.toFun t = b) :
    (c'.outward t : EuclideanSpace ℝ (Fin 2)) = lift (s * κ) (c.outward t) := by
  have hbM : b ∈ M := by
    rw [← hb]
    rcases ht with rfl | rfl
    exacts [(toFun_mem_of_loop_eq_false c hc).1, (toFun_mem_of_loop_eq_false c hc).2]
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hb' : c'.toFun t = b := by rw [he, hb, h.push_eq_self hbM]
  have h1 := hasDerivWithinAt_outward hc ht
  have h2 := hasDerivWithinAt_outward hc' ht
  rw [hb] at h1
  rw [hb'] at h2
  refine eq_lift_of_hasDerivWithinAt ht h1 h2 ?_
  have hcont : ContinuousWithinAt c.toFun (Icc 0 1) t := by
    have hs' : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ c.toFun (MarkedCurve.domain c.loop) := c.2.2.2.1
    rw [hc] at hs'
    exact hs'.continuousOn t htI
  have hev₁ : ∀ᶠ r in 𝓝[Icc 0 1] t, c.toFun r ∈ (extChartAt (𝓡∂ 2) b).source :=
    hcont.eventually ((isOpen_extChartAt_source b).mem_nhds
      (by rw [hb]; exact mem_extChartAt_source b))
  have h3 : Tendsto (fun r => extChartAt (𝓡∂ 2) b (c.toFun r)) (𝓝[Icc 0 1] t)
      (𝓝 (extChartAt (𝓡∂ 2) b b)) := by
    have := h1.continuousWithinAt
    rwa [ContinuousWithinAt, hb] at this
  filter_upwards [hev₁, h3.eventually hκ] with r hr₁ hr₂
  rw [he, h.extChartAt_push hs hr₁, hr₂, hb]

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The slope of a profile at a marked point is small. -/
theorem IsProfile.slope_le (h : IsProfile M b K χ) {y : EuclideanSpace ℝ (Fin 2)} {κ : ℝ}
    (hκ : ∀ᶠ z in 𝓝 y, χ z = κ * ‖z - y‖) : κ ≤ 1 / 2 := by
  have h1 : Tendsto (fun r : ℝ => y + r • up) (𝓝[>] 0) (𝓝 y) := by
    have h2 : Continuous fun r : ℝ => y + r • up := by fun_prop
    have h3 := h2.tendsto (0 : ℝ)
    rw [zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := ((h1.eventually hκ).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have h2 := h.lipschitz (y + r • up) y
  have h3 : ‖y + r • up - y‖ = r := by
    rw [add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg hr0.le]
  rw [hr, hκ.self_of_nhds, sub_self, norm_zero, mul_zero, sub_zero, h3] at h2
  exact le_of_mul_le_mul_right ((le_abs_self _).trans h2) hr0

/-- At a marked point near which the push is the identity nothing changes. -/
theorem outward_eq_of_eventually (hc : c.loop = false) (hc' : c'.loop = false)
    (he : ∀ t, c'.toFun t = push b χ s (c.toFun t)) (ht : t = 0 ∨ t = 1)
    (h0 : ∀ᶠ x in 𝓝 (c.toFun t), push b χ s x = x) : c'.outward t = c.outward t := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hcont : ContinuousWithinAt c.toFun (Icc 0 1) t := by
    have hs' : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ c.toFun (MarkedCurve.domain c.loop) := c.2.2.2.1
    rw [hc] at hs'
    exact hs'.continuousOn t htI
  have hev : c'.toFun =ᶠ[𝓝[Icc 0 1] t] c.toFun :=
    (hcont.eventually h0).mono fun r hr => (he r).trans hr
  have h1 : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c'.toFun (Icc 0 1) t =
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (Icc 0 1) t :=
    hev.mfderivWithin_eq (hev.self_of_nhdsWithin htI)
  rw [MarkedCurve.outward, MarkedCurve.outward, hc, hc', show MarkedCurve.domain false = Icc 0 1
    from rfl, h1]
  rfl

/-- **The vectors along which pushed arcs leave a marked point** are the vectors along which the
arcs leave it, lifted by a small amount which depends on the marked point only. -/
theorem IsProfile.exists_outward_push [T2Space S] (h : IsProfile M b K χ)
    (hs : s ∈ Icc (0 : ℝ) 1) {p : S} (hp : p ∈ M) :
    ∃ κ, 0 ≤ κ ∧ κ ≤ 1 / 2 ∧ ∀ c c' : MarkedCurve (𝓡∂ 2) S M, c.loop = false →
      c'.loop = false → (∀ t, c'.toFun t = push b χ s (c.toFun t)) → ∀ t, t = 0 ∨ t = 1 →
        c.toFun t = p → (c'.outward t : EuclideanSpace ℝ (Fin 2)) = lift κ (c.outward t) := by
  have hid : (∀ᶠ x in 𝓝 p, push b χ s x = x) → ∃ κ, 0 ≤ κ ∧ κ ≤ 1 / 2 ∧
      ∀ c c' : MarkedCurve (𝓡∂ 2) S M, c.loop = false → c'.loop = false →
        (∀ t, c'.toFun t = push b χ s (c.toFun t)) → ∀ t, t = 0 ∨ t = 1 → c.toFun t = p →
          (c'.outward t : EuclideanSpace ℝ (Fin 2)) = lift κ (c.outward t) := fun h0 =>
    ⟨0, le_rfl, by norm_num, fun c c' hc hc' he t ht hcp => by
      rw [lift_zero_left]
      exact outward_eq_of_eventually hc hc' he ht (by rwa [hcp])⟩
  by_cases hb : p ∈ (extChartAt (𝓡∂ 2) b).source
  · have hsymm := (extChartAt (𝓡∂ 2) b).left_inv hb
    obtain ⟨κ, hκ0, hκb, hκ⟩ := h.cone _ ((extChartAt (𝓡∂ 2) b).map_source hb) (by rwa [hsymm])
    rw [hsymm] at hκb
    by_cases h0 : κ = 0
    · refine hid (((continuousAt_extChartAt' hb).eventually hκ).mono fun x hx => ?_)
      exact push_of_eq_zero (by rw [hx, h0, zero_mul])
    · obtain rfl := hκb h0
      have h1 := h.slope_le hκ
      exact ⟨s * κ, mul_nonneg hs.1 hκ0, (mul_le_of_le_one_left hκ0 hs.2).trans h1,
        fun c c' hc hc' he t ht hcp => h.outward_push_of_eq hs hκ hc hc' he ht hcp⟩
  · exact hid (eventually_of_mem (h.isClosed_image.isOpen_compl.mem_nhds (h.notMem_image hb))
      fun x hx => h.push_of_notMem_image hx)

end Arcs

end Export.BoundaryPush
