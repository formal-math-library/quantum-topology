/-
A side flow of a knot exterior completed to a flow which carries the knot.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Blend
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence

/-!
# The completed flow

The flow of the continued field has the zeros of the side flow, a source and a sink on the knot
and no others, the two arcs of the knot are orbits, and the branches of the saddles run to the
source and to the sink: a saddle orbit which leaves the side is trapped in one half of the tube,
and one which does not would join two saddles of one kind.

## Main results

* `Canon.Sutured.nonempty_filledFlow`
-/

noncomputable section

open Set Filter Function Real Bridge
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K}

/-- The tube over a point of the axis is that point of the knot. -/
theorem tubeParam_axisPoint (T : Knot.Tube K) (a : ℝ) :
    tubeParam T (axisPoint a) = K.toCircle 0 (Circle.exp a) := by
  have e : tubeCoords (axisPoint a) = (a, 0) := by
    refine Prod.ext (axisPoint_apply a).1 ?_
    rw [tubeCoords_snd, (axisPoint_apply a).2.1, (axisPoint_apply a).2.2]
    rfl
  rw [Knot.Link.toCircle_exp, tubeParam, e, T.core]

/-- A flow whose field is the model field on the knot moves the knot along itself, from the angle
zero to the angle `π`. -/
theorem flow_axisPoint {Z : M.carrier → E3} {φ : ℝ → M.carrier → M.carrier} (hφ : IsFlowOf φ Z)
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hax : ∀ t, Z (tubeParam T (axisPoint t)) = tubeField T (tubeParam T (axisPoint t)))
    (a t : ℝ) : φ t (tubeParam T (axisPoint (2 * arctan a))) =
      tubeParam T (axisPoint (2 * arctan (a * exp t))) := by
  have hc : IsMIntegralCurve (I := 𝓡 3)
      (fun t : ℝ => tubeParam T (axisPoint (2 * arctan (a * exp t)))) fun y => Z y := by
    intro τ
    set θ := 2 * arctan (a * exp τ) with hθ
    have hd : HasDerivAt (fun t => axisPoint (2 * arctan (a * exp t)))
        (meridianField (axisPoint θ)) τ := by
      have h := ((((hasDerivAt_exp τ).const_mul a).arctan).const_mul 2).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      refine h.congr_deriv ?_
      ext l
      obtain ⟨m0, m1, m2⟩ := meridianField_apply (axisPoint θ)
      obtain ⟨a0, a1, a2⟩ := axisPoint_apply θ
      fin_cases l
      · show _ = meridianField (axisPoint θ) 0
        rw [m0, a0, hθ, sin_two_mul, sin_arctan, cos_arctan]
        have hp : (0 : ℝ) < 1 + (a * exp τ) ^ 2 := by positivity
        simp
        field_simp
        rw [sq_sqrt (by positivity)]
      · show _ = meridianField (axisPoint θ) 1
        rw [m1, a1]
        simp
      · show _ = meridianField (axisPoint θ) 2
        rw [m2, a2]
        simp
    have hsmul : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => axisPoint (2 * arctan (a * exp t))) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (meridianField (axisPoint θ))) := hd.hasFDerivAt.hasMFDerivAt
    refine ((((contMDiff_tubeParam T).mdifferentiableAt (by simp)).hasMFDerivAt).comp τ
      hsmul).congr_mfderiv ?_
    change (differential (𝓡 3) (𝓡 3) (tubeParam T) (axisPoint θ)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (meridianField (axisPoint θ))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (Z (tubeParam T (axisPoint θ)))
    rw [hax, tubeField_apply]
    ext
    simp
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hZ.of_le (by simp)) (hφ.isIntegralCurve _) hc (by simp [hφ.map_zero])) t

variable {r : ℝ} {h s : M.carrier → ℝ}

/-- A side flow on the outside of a tube completes to a flow with one source and one sink which
carries the knot. -/
theorem nonempty_filledFlow [ConnectedSpace M.carrier] (he : IsExteriorSide T r h s)
    (F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s) :
    Nonempty (FilledFlow K F) := by
  classical
  obtain ⟨δ, κ, hδ, hδr, hT, hzero⟩ := exists_blend he F
  set Z := blendField T F.field h δ
  have hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M.carrier)) :=
    he.contMDiff_blendField hδ F.contMDiff_field
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hZ
  have hρ : ∀ t, radialSq (axisPoint t) = 0 := fun t => by simp [radialSq, axisPoint_apply]
  have hval : ∀ t, h (tubeParam T (axisPoint t)) = -r ^ 2 ∧
      s (tubeParam T (axisPoint t)) = -cos t := fun t => by
    have h4 : radialSq (axisPoint t) ≤ (2 * r) ^ 2 := (hρ t).le.trans (sq_nonneg _)
    rw [he.height_tube h4, he.sign_tube h4, hρ, (axisPoint_apply t).1, zero_sub]
    exact ⟨rfl, rfl⟩
  have hside : ∀ x, 0 ≤ h x → Z x = F.field x := fun x hx =>
    (blendField_eq hδ).1 (by linarith)
  have hdeep : ∀ y, radialSq y < r ^ 2 - δ → Z (tubeParam T y) = tubeField T (tubeParam T y) :=
    fun y hy => (blendField_eq hδ).2 (by
      rw [he.height_tube (by nlinarith [he.radius_pos])]
      linarith)
  obtain ⟨hsrc, hsnk⟩ := isLinearZero_of_eq_tubeField (sub_pos.2 hδr) hdeep
  set src := tubeParam T (axisPoint 0) with hsrc_def
  set snk := tubeParam T (axisPoint π) with hsnk_def
  have hsaddle : ∀ {p : M.carrier} {i : ℕ}, 0 < h p → IsLinearZero F.field p i →
      IsLinearZero Z p i := fun hp hlin => hlin.congr <| by
    filter_upwards [(isOpen_lt continuous_const he.contMDiff_height.continuous).mem_nhds hp]
      with x hx using hside x (le_of_lt hx)
  let zeros : ℕ → Finset M.carrier := fun i => match i with
    | 0 => {src} | 1 => Finset.univ.image F.low | 2 => Finset.univ.image F.high | 3 => {snk}
    | _ => ∅
  have hclass : ∀ x, Z x = 0 →
      (0 < h x ∧ (x ∈ range F.low ∨ x ∈ range F.high)) ∨ h x < 0 ∧ (x = src ∨ x = snk) := by
    intro x hx
    rcases le_or_gt 0 (h x) with hh | hh
    · have hm := F.zeros x hh (hside x hh ▸ hx)
      refine Or.inl ⟨?_, hm⟩
      rcases hm with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [(F.low_zero i).1, (F.high_zero j).1]
    · exact Or.inr ⟨hh, hzero x hh hx⟩
  let H : LinearZeroFlow M :=
    { field := Z
      flow := φ
      zeros := zeros
      isFlow := hφ
      contMDiff_field := hZ
      isLinearZero := fun i p hp => by
        match i, hp with
        | 0, hp => rw [Finset.mem_singleton.1 hp]; exact hsrc
        | 1, hp =>
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
          exact hsaddle (F.low_zero j).1 (F.low_zero j).2.1
        | 2, hp =>
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
          exact hsaddle (F.high_zero j).1 (F.high_zero j).2.1
        | 3, hp => rw [Finset.mem_singleton.1 hp]; exact hsnk
        | _ + 4, hp => exact absurd hp (Finset.notMem_empty p)
      exists_mem_zeros := fun x hx => by
        rcases hclass x hx with ⟨-, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩ | ⟨-, rfl | rfl⟩
        exacts [⟨1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
          ⟨2, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩, ⟨0, Finset.mem_singleton_self _⟩,
          ⟨3, Finset.mem_singleton_self _⟩]
      exists_tendsto_atBot := hT.exists_tendsto_atBot hφ
      exists_tendsto_atTop := hT.exists_tendsto_atTop hφ }
  -- an orbit which stays strictly outside the tube
  have hout : ∀ x, (∀ t, 0 < h (φ t x)) → ∀ p q, Tendsto (fun t => φ t x) atBot (𝓝 p) →
      Tendsto (fun t => φ t x) atTop (𝓝 q) → x ∈ unstableIn h F.field p ∩ stableIn h F.field q ∧
        F.height p ≤ F.height q ∧ (F.height p = F.height q → x = q) := by
    intro x hpos p q hp hq
    have hcurve : IsMIntegralCurve (I := 𝓡 3) (fun t => φ t x) fun y => F.field y := fun t => by
      refine (hφ.isIntegralCurve x t).congr_mfderiv ?_
      change (1 : ℝ →L[ℝ] ℝ).smulRight (Z (φ t x)) = (1 : ℝ →L[ℝ] ℝ).smulRight (F.field (φ t x))
      rw [hside _ (hpos t).le]
    have hd : ∀ t, HasDerivAt (fun τ => F.height (φ τ x)) (rateAlong Z F.height (φ t x)) t :=
      hasDerivAt_flow hφ F.contMDiff_height x
    have hmono : Monotone fun t => F.height (φ t x) :=
      monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
        rw [(hd t).deriv]
        exact hT.rate_level _ (hpos t).le
    have hhp := hmono.le_of_tendsto (b := 0)
      ((F.contMDiff_height.continuous.tendsto p).comp hp)
    have hhq := hmono.ge_of_tendsto (b := 0)
      ((F.contMDiff_height.continuous.tendsto q).comp hq)
    refine ⟨⟨⟨fun t => φ t x, hcurve.isMIntegralCurveOn _, fun t _ => hpos t, hφ.map_zero x, hp⟩,
      fun t => φ t x, hcurve.isMIntegralCurveOn _, fun t _ => hpos t, hφ.map_zero x, hq⟩,
      hhp.trans hhq, fun heq => ?_⟩
    have hconst : (fun t => F.height (φ t x)) = fun _ => F.height p := funext fun t =>
      le_antisymm (heq ▸ hmono.ge_of_tendsto ((F.contMDiff_height.continuous.tendsto q).comp hq) t)
        (hmono.le_of_tendsto ((F.contMDiff_height.continuous.tendsto p).comp hp) t)
    have h0 := hd 0
    rw [hconst, hφ.map_zero] at h0
    have h0' := h0.unique (hasDerivAt_const _ _)
    have hx0 : h x > 0 := by simpa [hφ.map_zero] using hpos 0
    have hrest : Z x = 0 := by
      rw [hside x hx0.le]
      by_contra hne
      have := F.increases x hx0.le hne
      rw [rateAlong, hside x hx0.le] at h0'
      exact this.ne' h0'
    have hfix : (fun t => φ t x) = fun _ : ℝ => x :=
      funext (hφ.eq_self_of_field_eq_zero hZ hrest)
    rw [hfix] at hq
    exact tendsto_nhds_unique tendsto_const_nhds hq
  have hbranch : H.HasBranchesToExtrema := by
    refine ⟨fun x q hq hxq hlim => ?_, fun x q hq hxq hlim => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      have hno : ∀ t, h (φ t x) ≤ 0 → s (φ t x) < 0 := fun t ht => lt_of_not_ge fun hs' => by
        obtain ⟨p, hp, -, hp'⟩ := hT.exists_tendsto_forward hφ ht hs'
        exact (F.low_zero i).1.not_ge (tendsto_nhds_unique hp' hlim ▸ hp.1)
      by_cases hin : ∃ t, h (φ t x) ≤ 0
      · obtain ⟨t, ht⟩ := hin
        obtain ⟨p, ⟨hp1, hp2⟩, hp0, hp'⟩ := hT.exists_tendsto_backward hφ ht (hno t ht).le
        rcases hclass p hp0 with ⟨hh, -⟩ | ⟨-, rfl | rfl⟩
        · exact absurd hp1 (not_le.2 hh)
        · exact ⟨src, Finset.mem_singleton_self _, hp'⟩
        · rw [(hval π).2, cos_pi] at hp2
          norm_num at hp2
      · push Not at hin
        obtain ⟨p, hp0, hp'⟩ := hT.exists_tendsto_atBot hφ x
        obtain ⟨⟨hu, hst⟩, hle, heq⟩ := hout x hin p _ hp' hlim
        rcases hclass p hp0 with ⟨-, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ | ⟨hh, -⟩
        · rcases eq_or_ne k i with rfl | hne
          exacts [absurd (heq rfl) hxq,
            absurd hst (disjoint_left.1 (F.no_low_low k i hne) hu)]
        · linarith [(F.high_zero k).2.2, (F.low_zero i).2.2]
        · exact absurd (ge_of_tendsto ((he.contMDiff_height.continuous.tendsto p).comp hp')
            (Eventually.of_forall fun t => (hin t).le)) (not_le.2 hh)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have hno : ∀ t, h (φ t x) ≤ 0 → 0 < s (φ t x) := fun t ht => lt_of_not_ge fun hs' => by
        obtain ⟨p, hp, -, hp'⟩ := hT.exists_tendsto_backward hφ ht hs'
        exact (F.high_zero j).1.not_ge (tendsto_nhds_unique hp' hlim ▸ hp.1)
      by_cases hin : ∃ t, h (φ t x) ≤ 0
      · obtain ⟨t, ht⟩ := hin
        obtain ⟨p, ⟨hp1, hp2⟩, hp0, hp'⟩ := hT.exists_tendsto_forward hφ ht (hno t ht).le
        rcases hclass p hp0 with ⟨hh, -⟩ | ⟨-, rfl | rfl⟩
        · exact absurd hp1 (not_le.2 hh)
        · rw [(hval 0).2, cos_zero] at hp2
          norm_num at hp2
        · exact ⟨snk, Finset.mem_singleton_self _, hp'⟩
      · push Not at hin
        obtain ⟨p, hp0, hp'⟩ := hT.exists_tendsto_atTop hφ x
        obtain ⟨⟨hu, hst⟩, hle, heq⟩ := hout x hin _ p hlim hp'
        rcases hclass p hp0 with ⟨-, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ | ⟨hh, -⟩
        · linarith [(F.low_zero k).2.2, (F.high_zero j).2.2]
        · rcases eq_or_ne j k with rfl | hne
          exacts [absurd (heq rfl) hxq,
            absurd hst (disjoint_left.1 (F.no_high_high j k hne) hu)]
        · exact absurd (ge_of_tendsto ((he.contMDiff_height.continuous.tendsto p).comp hp')
            (Eventually.of_forall fun t => (hin t).le)) (not_le.2 hh)
  let G : HeegaardFlow M :=
    { toLinearZeroFlow := H
      hasBranchesToExtrema := hbranch
      card_zeros_zero := Finset.card_singleton _
      card_zeros_three := Finset.card_singleton _ }
  -- the arcs
  have hpi : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
  have h1 : K.toCircle 0 1 = src := by
    rw [hsrc_def, tubeParam_axisPoint, Circle.exp_zero]
  have h2 : K.toCircle 0 (-1) = snk := by
    rw [hsnk_def, tubeParam_axisPoint, hpi]
  have hax : ∀ t, Z (tubeParam T (axisPoint t)) = tubeField T (tubeParam T (axisPoint t)) :=
    fun t => hdeep _ (by rw [hρ]; linarith)
  have harc : ∀ z : Circle, z ≠ -1 → ∃ a : ℝ, (z ≠ 1 → a ≠ 0) ∧ ∀ t,
      φ t (K.toCircle 0 z) = tubeParam T (axisPoint (2 * arctan (a * exp t))) := by
    intro z hz
    have hlt : Complex.arg z < π := (Complex.arg_le_pi _).lt_of_ne fun e => hz (by
      rw [← Circle.exp_arg z, e, hpi])
    have hat : 2 * arctan (tan (Complex.arg z / 2)) = Complex.arg z := by
      rw [arctan_tan (by linarith [Complex.neg_pi_lt_arg (z : ℂ)]) (by linarith)]
      ring
    refine ⟨tan (Complex.arg z / 2), fun hne ha => hne ?_, fun t => ?_⟩
    · rw [ha, arctan_zero, mul_zero] at hat
      rw [← Circle.exp_arg z, ← hat, Circle.exp_zero]
    · conv_lhs => rw [← Circle.exp_arg z, ← tubeParam_axisPoint T, ← hat]
      exact flow_axisPoint hφ hZ hax _ t
  have hpath : Continuous fun θ : ℝ => tubeParam T (axisPoint θ) :=
    (contMDiff_tubeParam T).continuous.comp (continuous_id.smul continuous_const)
  have hsnkfix : ∀ t, φ t (K.toCircle 0 (-1)) = K.toCircle 0 (-1) := fun t => by
    rw [h2]
    refine hφ.eq_self_of_field_eq_zero hZ ?_ t
    rw [hax, tubeField_apply, show meridianField (axisPoint π) = 0 by
      ext l
      fin_cases l <;> simp [meridianField_apply, axisPoint_apply]]
    exact map_zero _
  have hcarry : G.toLinearZeroFlow.CarriesKnot (K.toCircle 0) :=
    { continuous := (K.contMDiff_toCircle 0).continuous
      injective := K.injective_toCircle 0
      source_mem := h1 ▸ Finset.mem_singleton_self src
      sink_mem := h2 ▸ Finset.mem_singleton_self snk
      flow_mem := fun t z => by
        rcases eq_or_ne z (-1) with rfl | hz
        · exact ⟨-1, (hsnkfix t).symm⟩
        · obtain ⟨a, -, ha⟩ := harc z hz
          exact ⟨_, (tubeParam_axisPoint T _).symm.trans (ha t).symm⟩
      tendsto_atBot := fun z hz => by
        obtain ⟨a, -, ha⟩ := harc z hz
        show Tendsto (fun t => φ t (K.toCircle 0 z)) atBot (𝓝 (K.toCircle 0 1))
        rw [funext ha, h1, hsrc_def, show (0 : ℝ) = 2 * arctan (a * 0) by simp]
        exact (hpath.tendsto _).comp (((continuous_const.mul continuous_arctan).tendsto _).comp
          (tendsto_exp_atBot.const_mul a))
      tendsto_atTop := fun z hz => by
        show Tendsto (fun t => φ t (K.toCircle 0 z)) atTop (𝓝 (K.toCircle 0 (-1)))
        rcases eq_or_ne z (-1) with rfl | hz'
        · rw [funext hsnkfix]
          exact tendsto_const_nhds
        obtain ⟨a, hne, ha⟩ := harc z hz'
        rw [funext ha, h2, hsnk_def]
        rcases (hne hz).lt_or_gt with hneg | hpos
        · have e : tubeParam T (axisPoint π) = tubeParam T (axisPoint (2 * -(π / 2))) := by
            refine (tubeParam_eq_iff T).2 ⟨1, ?_⟩
            ext l
            fin_cases l <;> simp [periodShift_apply, axisPoint_apply]
            ring
          rw [e]
          exact (hpath.tendsto _).comp (((tendsto_nhdsWithin_iff.1 tendsto_arctan_atBot).1.comp
            (tendsto_exp_atTop.const_mul_atTop_of_neg hneg)).const_mul 2)
        · have e : π = 2 * (π / 2) := by ring
          rw [e]
          exact (hpath.tendsto _).comp (((tendsto_nhdsWithin_iff.1 tendsto_arctan_atTop).1.comp
            (tendsto_exp_atTop.const_mul_atTop hpos)).const_mul 2) }
  obtain ⟨mid⟩ := G.nonempty_middleSurface
  exact ⟨⟨G, mid, hcarry, hside, by simp [G, H, zeros], by simp [G, H, zeros],
    fun z => by
      rw [← Circle.exp_arg z, ← tubeParam_axisPoint T, (hval _).1]
      exact neg_neg_of_pos (pow_pos he.radius_pos 2),
    fun x hx hs t ht => (hT.mapsTo_forward hφ ht (x := x) ⟨hx, hs⟩).1,
    fun x hx hs t ht => (hT.mapsTo_backward hφ ht (x := x) ⟨hx, hs⟩).1⟩⟩

end Canon.Sutured

end
