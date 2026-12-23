import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Bordant
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.RegularPoints
import Canon.Lemmas.CobordismProgram.LongManifold.CutFunction

/-!
# Turning a segment of the subspace into the direction of a bordism

Let `z` and `z'` be regular points of the members of a family and let the projection to `Y` be
transverse to the segment between them.  If `z' - z` has positive component along the unit vector
`η`, the part of the family over the segment, carried along `η`, is a bordism between the
invariant members over `z` and `z'`.  Every pair of points can be moved slightly so that a given
member is transverse to the segment between them.

## Main results

* `CobordismProgram.Emptying.IsBordant.segment`: the bordism over a segment.
* `CobordismProgram.Emptying.exists_segment`: transverse segments are dense.
-/

open Set Filter Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace ContDiff

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {Y : Submodule ℝ E} {η : E} {P : Type} [TopologicalSpace P]
  {v : P → Member D}

/-- The smooth step is stationary outside the open unit interval. -/
theorem deriv_smoothTransition_eq_zero {t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases le_or_gt t 0 with h₀ | h₀
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x ↦ ?_)
    rw [Real.smoothTransition.zero_of_nonpos h₀]
    exact Real.smoothTransition.nonneg x
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x ↦ ?_)
    rw [Real.smoothTransition.one_of_one_le (not_lt.1 fun h₁ ↦ h ⟨h₀, h₁⟩)]
    exact Real.smoothTransition.le_one x

/-- Transversality of the map over a segment: the derivative is `w ↦ w - Pw + a ⟪η, w⟫ Δ`, and
either its slope `a` is positive and the tangent space is transverse to `Δ` in `Y`, or it maps onto
`Y`. -/
theorem range_sup_eq_top_of_segment (hηY : η ∈ Y) (hη : ‖η‖ = 1) {Δ : E} (hΔY : Δ ∈ Y)
    {L : E →L[ℝ] E} {a : ℝ} (hL : ∀ w, L w = w - Y.starProjection w + (a * ⟪η, w⟫_ℝ) • Δ)
    {T : Submodule ℝ E}
    (hT : 0 < a ∧ Y ≤ T.map Y.starProjection.toLinearMap ⊔ ℝ ∙ Δ ∨
      a = 0 ∧ Y ≤ T.map Y.starProjection.toLinearMap) :
    L.range ⊔ T = ⊤ := by
  have hηη : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη, one_pow]
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hR : ∀ w, Y.starProjection w = 0 → w ∈ L.range := fun w hw ↦ by
    refine ⟨w, (hL w).trans ?_⟩
    simp [hw, Submodule.inner_right_of_mem_orthogonal hηY
      ((Submodule.starProjection_apply_eq_zero_iff _).1 hw)]
  rcases hT with ⟨ha, hT⟩ | ⟨-, hT⟩
  · have hΔR : Δ ∈ L.range := by
      refine ⟨a⁻¹ • η, (hL _).trans ?_⟩
      rw [map_smul, Submodule.starProjection_eq_self_iff.2 hηY, sub_self, zero_add,
        real_inner_smul_right, hηη, mul_one, mul_inv_cancel₀ ha.ne', one_smul]
    obtain ⟨_, ⟨u, hu, rfl⟩, c, hc, hux⟩ :=
      Submodule.mem_sup.1 (hT (Y.starProjection_apply_mem x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
    change Y.starProjection u + c • Δ = Y.starProjection x at hux
    refine Submodule.mem_sup.2 ⟨x - u, ?_, u, hu, sub_add_cancel x u⟩
    rw [← sub_add_cancel (x - u) (c • Δ)]
    refine L.range.add_mem (hR _ ?_) (L.range.smul_mem c hΔR)
    rw [map_sub, map_sub, map_smul, Submodule.starProjection_eq_self_iff.2 hΔY, ← hux]
    abel
  · obtain ⟨u, hu, hux⟩ := hT (Y.starProjection_apply_mem x)
    exact Submodule.mem_sup.2 ⟨x - u, hR _ (by
      rw [map_sub, show Y.starProjection u = Y.starProjection x from hux, sub_self]),
      u, hu, sub_add_cancel x u⟩

/-- The kernel of the bundle map over a segment: the derivative is `w ↦ w - Pw + a ⟪η, w⟫ Δ`, the
twist takes away `r` times the component of `Δ` orthogonal to `η`, measured along `η`. -/
theorem eq_zero_of_orthogonal_segment (hηY : η ∈ Y) (hη : ‖η‖ = 1) {Δ β w : E}
    (hpos : 0 < ⟪η, Δ⟫_ℝ) (hβ : β = (⟪η, Δ⟫_ℝ)⁻¹ • Δ - η) {a r : ℝ} {T : Submodule ℝ E}
    (hw : w - Y.starProjection w + (a * ⟪η, w⟫_ℝ) • Δ ∈ T)
    (hK : w - (r * ⟪β, w⟫_ℝ) • η ∈ Tᗮ)
    (hT : 0 < a ∧ r = 1 ∧ Y ≤ T.map Y.starProjection.toLinearMap ⊔ ℝ ∙ Δ ∨
      a = 0 ∧ Y ≤ T.map Y.starProjection.toLinearMap) : w = 0 := by
  have hηη : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη, one_pow]
  set c := ⟪η, Δ⟫_ℝ
  set p := Y.starProjection w
  have hwp : ∀ y ∈ Y, ⟪w - p, y⟫_ℝ = 0 := fun y hy ↦
    Submodule.inner_left_of_mem_orthogonal hy (Y.sub_starProjection_mem_orthogonal w)
  have hsq : ⟪w - p, w⟫_ℝ = ‖w - p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right (w - p),
      hwp p (Y.starProjection_apply_mem w), sub_zero]
  have hβw : ⟪Δ, w⟫_ℝ = c * (⟪β, w⟫_ℝ + ⟪η, w⟫_ℝ) := by
    rw [hβ, inner_sub_left, real_inner_smul_left, sub_add_cancel, mul_inv_cancel_left₀ hpos.ne']
  have hΔη : ⟪Δ, η⟫_ℝ = c := real_inner_comm _ _
  have hβη : ⟪β, η⟫_ℝ = 0 := by
    rw [hβ, inner_sub_left, real_inner_smul_left, hΔη, hηη, inv_mul_cancel₀ hpos.ne', sub_self]
  have hsum : ‖w - p‖ ^ 2 + c * (a * ⟪η, w⟫_ℝ ^ 2) = 0 := by
    have hprod := Submodule.inner_right_of_mem_orthogonal hw hK
    rw [inner_add_left, inner_sub_right (w - p), real_inner_smul_right, hwp η hηY, hsq,
      real_inner_smul_left, inner_sub_right Δ, real_inner_smul_right, hΔη, hβw] at hprod
    rcases hT with ⟨-, hr, -⟩ | ⟨ha, -⟩
    · subst hr
      linear_combination hprod
    · subst ha
      linear_combination hprod
  have ha₀ : 0 ≤ a := by rcases hT with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hnn := mul_nonneg hpos.le (mul_nonneg ha₀ (sq_nonneg ⟪η, w⟫_ℝ))
  have hp : w - p = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖w - p‖]))
  have hend : w - (r * ⟪β, w⟫_ℝ) • η ∈ Y :=
    Y.sub_mem (by rw [sub_eq_zero.1 hp]; exact Y.starProjection_apply_mem w) (Y.smul_mem _ hηY)
  set y := w - (r * ⟪β, w⟫_ℝ) • η with hy
  suffices h : y = 0 by
    rw [hy, sub_eq_zero] at h
    have hb : ⟪β, w⟫_ℝ = 0 := by rw [h, real_inner_smul_right, hβη, mul_zero]
    rw [h, hb, mul_zero, zero_smul]
  rcases hT with ⟨ha, hr, hT⟩ | ⟨-, hT⟩
  · have haw : c * (a * ⟪η, w⟫_ℝ ^ 2) = 0 := by nlinarith [sq_nonneg ‖w - p‖]
    have hw₀ : ⟪η, w⟫_ℝ = 0 := pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 ((mul_eq_zero.1 haw).resolve_left hpos.ne')).resolve_left ha.ne')
    have hyΔ : ⟪Δ, y⟫_ℝ = 0 := by
      rw [hy, inner_sub_right, real_inner_smul_right, hΔη, hβw, hw₀, hr]
      ring
    obtain ⟨_, ⟨u, hu, rfl⟩, m, hm, huy⟩ := Submodule.mem_sup.1 (hT hend)
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hm
    change Y.starProjection u + m • Δ = y at huy
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    rw [show ⟪y, y⟫_ℝ = ⟪Y.starProjection u + m • Δ, y⟫_ℝ by rw [huy], inner_add_left,
      real_inner_smul_left, hyΔ, mul_zero, add_zero,
      Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hend]
    exact Submodule.inner_right_of_mem_orthogonal hu hK
  · exact eq_zero_of_le_map hT hend hK

/-- The map sending a point of height `t` along `η` to its component orthogonal to `Y` over the
point `z + θ t • Δ` of `Y`, for the smooth step `θ`. -/
def segmentMap (Y : Submodule ℝ E) (η z Δ e : E) : E :=
  e - Y.starProjection e + z + Real.smoothTransition ⟪η, e⟫_ℝ • Δ

/-- The cut-off of the twist: `1` on the unit interval, `0` below `-1` and above `2`. -/
def segmentCutoff (t : ℝ) : ℝ := max 0 (min 1 (min (t + 1) (2 - t)))

/-- The twist of the bundle map over a segment. -/
def segmentTwist (η Δ e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    segmentCutoff ⟪η, e⟫_ℝ • (innerSL ℝ ((⟪η, Δ⟫_ℝ)⁻¹ • Δ - η)).smulRight η

omit [FiniteDimensional ℝ E] in
/-- The twist moves a vector along `η` only. -/
theorem segmentTwist_apply (η Δ e w : E) : segmentTwist η Δ e w =
    w - (segmentCutoff ⟪η, e⟫_ℝ * ⟪(⟪η, Δ⟫_ℝ)⁻¹ • Δ - η, w⟫_ℝ) • η := by
  simp [segmentTwist, smul_smul, inner_sub_left, real_inner_smul_left]

/-- The cut-off is continuous. -/
theorem continuous_segmentCutoff : Continuous segmentCutoff :=
  continuous_const.max (continuous_const.min
    ((continuous_id.add continuous_const).min (continuous_const.sub continuous_id)))

omit [FiniteDimensional ℝ E] in
/-- The twist depends continuously on the point. -/
theorem continuous_segmentTwist (η Δ : E) : Continuous (segmentTwist η Δ) :=
  continuous_const.sub
    ((continuous_segmentCutoff.comp (innerSL ℝ η).continuous).smul continuous_const)

/-- The derivative of the map over a segment. -/
theorem fderiv_segmentMap_apply (η z Δ e w : E) : fderiv ℝ (segmentMap Y η z Δ) e w =
    w - Y.starProjection w + (deriv Real.smoothTransition ⟪η, e⟫_ℝ * ⟪η, w⟫_ℝ) • Δ := by
  have ht : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ⟪η, e⟫_ℝ) ⟪η, e⟫_ℝ :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h : HasFDerivAt (segmentMap Y η z Δ) (ContinuousLinearMap.id ℝ E - Y.starProjection +
      (deriv Real.smoothTransition ⟪η, e⟫_ℝ • innerSL ℝ η).smulRight Δ) e :=
    (((hasFDerivAt_id e).sub Y.starProjection.hasFDerivAt).add_const z).add
      ((ht.comp_hasFDerivAt e (innerSL ℝ η).hasFDerivAt).smul_const Δ)
  rw [h.fderiv]
  simp

/-- The projection to `Y` of the map over a segment. -/
theorem starProjection_segmentMap {η z Δ : E} (hz : z ∈ Y) (hΔ : Δ ∈ Y) (e : E) :
    Y.starProjection (segmentMap Y η z Δ e) = z + Real.smoothTransition ⟪η, e⟫_ℝ • Δ := by
  simp only [segmentMap, map_add, map_sub, map_smul, Submodule.starProjection_eq_self_iff.2 hz,
    Submodule.starProjection_eq_self_iff.2 hΔ,
    Submodule.starProjection_eq_self_iff.2 (Y.starProjection_apply_mem e), sub_self, zero_add]

/-- The bordism over a segment to which the projection to `Y` is transverse. -/
theorem IsBordant.segment (hv : IsSliced D d Y v) (hηY : η ∈ Y) (hη : ‖η‖ = 1) {z z' : E}
    (hz : z ∈ Y) (hz' : z' ∈ Y) (hpos : 0 < ⟪η, z' - z⟫_ℝ) (hreg : ∀ s, IsRegular Y z (v s))
    (hreg' : ∀ s, IsRegular Y z' (v s))
    (hseg : ∀ s, ∀ e ∈ carrier (v s), Y.starProjection e ∈ _root_.segment ℝ z z' →
      Y ≤ (tangentSpan (carrier (v s)) e).map Y.starProjection.toLinearMap ⊔ ℝ ∙ (z' - z)) :
    IsBordant D d Y η (fun s ↦ flatten Y z (v s)) fun s ↦ flatten Y z' (v s) := by
  set Δ := z' - z with hΔ
  have hΔY : Δ ∈ Y := Y.sub_mem hz' hz
  have hPg : ∀ e, Y.starProjection (segmentMap Y η z Δ e) =
      z + Real.smoothTransition ⟪η, e⟫_ℝ • Δ := starProjection_segmentMap hz hΔY
  have hTseg : ∀ s, ∀ e, segmentMap Y η z Δ e ∈ carrier (v s) →
      Y ≤ (tangentSpan (carrier (v s)) (segmentMap Y η z Δ e)).map Y.starProjection.toLinearMap ⊔
        ℝ ∙ Δ :=
    fun s e he ↦ hseg s _ he <| by
      rw [hPg, segment_eq_image']
      exact ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩
  have hTend : ∀ s, ∀ e, segmentMap Y η z Δ e ∈ carrier (v s) → ⟪η, e⟫_ℝ ∉ Ioo (0 : ℝ) 1 →
      Y ≤ (tangentSpan (carrier (v s)) (segmentMap Y η z Δ e)).map
        Y.starProjection.toLinearMap := by
    intro s e he ht
    rcases le_or_gt ⟪η, e⟫_ℝ 0 with h₀ | h₀
    · refine hreg s _ he ?_
      simp [hPg, Real.smoothTransition.zero_of_nonpos h₀]
    · refine hreg' s _ he ?_
      rw [hPg, Real.smoothTransition.one_of_one_le (not_lt.1 fun h₁ ↦ ht ⟨h₀, h₁⟩), one_smul, hΔ,
        add_sub_cancel]
  have hg : ContDiff ℝ ∞ (segmentMap Y η z Δ) :=
    ((contDiff_id.sub Y.starProjection.contDiff).add contDiff_const).add
      ((Real.smoothTransition.contDiff.comp (innerSL ℝ η).contDiff).smul contDiff_const)
  have hfam : IsFamily D d univ fun s ↦ transfer (segmentMap Y η z Δ ⁻¹' carrier (v s))
      (segmentMap Y η z Δ) (segmentTwist η Δ) fun _ ↦ v s := by
    refine hv.isFamily.transfer_preimage (g := fun q ↦ segmentMap Y η z Δ q.1) (f := fun s ↦ s)
      (K := fun q ↦ segmentTwist η Δ q.1) (IsSmoothAlongFibres.of_contDiff hg) continuous_id ?_
      (fun q hq ↦ ?_) fun q hq w hw hKw ↦ ?_
    · exact ((continuous_segmentTwist η Δ).comp continuous_fst).continuousOn
    · rw [show fibreDeriv (fun q : E × P ↦ segmentMap Y η z Δ q.1) q =
        fderiv ℝ (segmentMap Y η z Δ) q.1 from rfl]
      refine range_sup_eq_top_of_segment hηY hη hΔY (fderiv_segmentMap_apply η z Δ q.1) ?_
      by_cases ht : ⟪η, q.1⟫_ℝ ∈ Ioo (0 : ℝ) 1
      · exact .inl ⟨Real.deriv_smoothTransition_pos ht.1 ht.2, hTseg _ _ hq⟩
      · exact .inr ⟨deriv_smoothTransition_eq_zero ht, hTend _ _ hq ht⟩
    · rw [fibreDeriv, fderiv_segmentMap_apply] at hw
      rw [segmentTwist_apply] at hKw
      refine eq_zero_of_orthogonal_segment hηY hη hpos rfl hw hKw ?_
      by_cases ht : ⟪η, q.1⟫_ℝ ∈ Ioo (0 : ℝ) 1
      · refine .inl ⟨Real.deriv_smoothTransition_pos ht.1 ht.2, ?_, hTseg _ _ hq⟩
        have h : (1 : ℝ) ≤ min (⟪η, q.1⟫_ℝ + 1) (2 - ⟪η, q.1⟫_ℝ) :=
          le_min (by linarith [ht.1]) (by linarith [ht.2])
        simp [segmentCutoff, min_eq_left h]
      · exact .inr ⟨deriv_smoothTransition_eq_zero ht, hTend _ _ hq ht⟩
  have hmem : ∀ s, carrier (transfer (segmentMap Y η z Δ ⁻¹' carrier (v s)) (segmentMap Y η z Δ)
      (segmentTwist η Δ) fun _ ↦ v s) = segmentMap Y η z Δ ⁻¹' carrier (v s) :=
    fun s ↦ carrier_transfer fun _ he ↦ he
  refine ⟨fun s ↦ ⟨isInvariant_flatten z (v s), isInvariant_flatten z' (v s)⟩,
    fun s ↦ transfer (segmentMap Y η z Δ ⁻¹' carrier (v s)) (segmentMap Y η z Δ) (segmentTwist η Δ)
      fun _ ↦ v s, -1, 2,
    hv.of_map hfam continuous_id (g := fun _ e ↦ segmentMap Y η z Δ e)
      (fun s e he ↦ (hmem s).le he)
      (fun _ e ↦ by rw [hPg]; simp only [segmentMap]; abel)
      fun _ R ↦ ⟨‖z‖ + ‖Δ‖, Eventually.of_forall fun _ e _ ↦ ?_⟩,
    fun s y hy e ↦ ?_, fun s e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · rw [hPg]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · have hy₀ : ⟪η, y⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy.2
    have hgy : ∀ x, segmentMap Y η z Δ (x + y) = segmentMap Y η z Δ x := fun x ↦ by
      simp only [segmentMap, map_add, inner_add_right, hy₀, add_zero,
        Submodule.starProjection_eq_self_iff.2 hy.1, add_sub_add_right_eq_sub]
    have hC : ∀ x, x + y ∈ segmentMap Y η z Δ ⁻¹' carrier (v s) ↔
        x ∈ segmentMap Y η z Δ ⁻¹' carrier (v s) := fun x ↦ by
      simp only [mem_preimage, hgy]
    have hKy : segmentTwist η Δ (e + y) = segmentTwist η Δ e := by
      simp only [segmentTwist, inner_add_right, hy₀, add_zero]
    dsimp only
    by_cases he : e ∈ segmentMap Y η z Δ ⁻¹' carrier (v s)
    · rw [transfer_of_mem he, transfer_of_mem ((hC e).2 he), tangentSpan_add hC, hgy, hKy]
    · rw [transfer, transfer, if_neg he, if_neg fun h ↦ he ((hC e).1 h)]
  all_goals
    dsimp only [flatten]
    refine transfer_congr ?_ ?_ ?_ rfl
  · refine eventuallyEq_set.2 ?_
    filter_upwards [(continuous_const.inner continuous_id).continuousAt.eventually
      (eventually_lt_nhds (show ⟪η, e⟫_ℝ < 0 by linarith))] with x (hx : ⟪η, x⟫_ℝ < 0)
    simp [segmentMap, Real.smoothTransition.zero_of_nonpos (le_of_lt hx)]
  · simp [segmentMap, Real.smoothTransition.zero_of_nonpos (show ⟪η, e⟫_ℝ ≤ 0 by linarith)]
  · simp [segmentTwist, segmentCutoff, show min 1 (min (⟪η, e⟫_ℝ + 1) (2 - ⟪η, e⟫_ℝ)) ≤ 0 from
      (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))]
  · refine eventuallyEq_set.2 ?_
    filter_upwards [(continuous_const.inner continuous_id).continuousAt.eventually
      (eventually_gt_nhds (show 1 < ⟪η, e⟫_ℝ by linarith))] with x (hx : 1 < ⟪η, x⟫_ℝ)
    simp [segmentMap, hΔ, Real.smoothTransition.one_of_one_le (le_of_lt hx), add_assoc]
  · simp [segmentMap, hΔ, add_assoc,
      Real.smoothTransition.one_of_one_le (show 1 ≤ ⟪η, e⟫_ℝ by linarith)]
  · simp [segmentTwist, segmentCutoff, show min 1 (min (⟪η, e⟫_ℝ + 1) (2 - ⟪η, e⟫_ℝ)) ≤ 0 from
      (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))]

/-- Two points of `Y` can be moved slightly so that their difference has a component along `η`
and the projection of a given member to `Y` is transverse to the segment between them. -/
theorem exists_segment (hv : IsFamily D d univ v) (s : P) (hηY : η ∈ Y) (hη : ‖η‖ = 1) {z z' : E}
    (hz : z ∈ Y) (hz' : z' ∈ Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₁ ∈ Y, ∃ z₁' ∈ Y, dist z₁ z < ε ∧ dist z₁' z' < ε ∧ ⟪η, z₁' - z₁⟫_ℝ ≠ 0 ∧
      ∀ e ∈ carrier (v s), Y.starProjection e ∈ segment ℝ z₁ z₁' →
        Y ≤ (tangentSpan (carrier (v s)) e).map Y.starProjection.toLinearMap ⊔
          ℝ ∙ (z₁' - z₁) := by
  have hηη : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη, one_pow]
  obtain ⟨t, ht, hne⟩ : ∃ t : ℝ, |t| < ε / 2 ∧ ⟪η, z' - z⟫_ℝ + t ≠ 0 := by
    rcases eq_or_ne ⟪η, z' - z⟫_ℝ 0 with h | h
    · exact ⟨ε / 4, by rw [abs_of_pos (by linarith)]; linarith, by rw [h, zero_add]; positivity⟩
    · exact ⟨0, by simpa using half_pos hε, by simpa using h⟩
  set z'' := z' + t • η
  have hz'' : z'' ∈ Y := Y.add_mem hz' (Y.smul_mem t hηY)
  set Δ := z'' - z
  have hΔη : ⟪η, Δ⟫_ℝ ≠ 0 := by
    rwa [show Δ = (z' - z) + t • η by simp only [Δ, z'']; abel, inner_add_right,
      real_inner_smul_right, hηη, mul_one]
  set W := Y ⊓ (ℝ ∙ Δ)ᗮ
  have hW : ∀ x, W.starProjection x + (ℝ ∙ Δ).starProjection x = Y.starProjection x :=
    starProjection_inf_orthogonal_add (Y.sub_mem hz'' hz)
  have hWΔ : W.starProjection Δ = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 <| Submodule.orthogonal_le inf_le_right
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self Δ))
  obtain ⟨w, hw, hwd, hreg⟩ :=
    exists_isRegular_dist_lt hv s W (W.starProjection_apply_mem z) (half_pos hε)
  rw [dist_eq_norm] at hwd
  set c := w - W.starProjection z
  have hcY : c ∈ Y := Y.sub_mem hw.1 (W.starProjection_apply_mem z).1
  have hsub : z'' + c - (z + c) = Δ := by simp only [Δ]; abel
  refine ⟨z + c, Y.add_mem hz hcY, z'' + c, Y.add_mem hz'' hcY, ?_, ?_, by rwa [hsub],
    fun e he hseg ↦ ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  · rw [dist_eq_norm, show z'' + c - z' = t • η + c by simp only [z'']; abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, hη, mul_one, Real.norm_eq_abs]
    linarith
  rw [hsub]
  rw [segment_eq_image', hsub] at hseg
  obtain ⟨r, -, hr⟩ := hseg
  have hWY : ∀ x, W.starProjection (Y.starProjection x) = W.starProjection x := fun x ↦ by
    rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff, ← neg_sub]
    exact neg_mem (Submodule.orthogonal_le inf_le_left (Y.sub_starProjection_mem_orthogonal x))
  have hew : W.starProjection e = w := by
    rw [← hWY, ← hr, map_add, map_smul, hWΔ, smul_zero, add_zero, map_add, map_sub,
      Submodule.starProjection_eq_self_iff.2 hw,
      Submodule.starProjection_eq_self_iff.2 (W.starProjection_apply_mem z)]
    abel
  intro y hy
  obtain ⟨u, hu, huy⟩ := hreg e he hew (W.starProjection_apply_mem y)
  change W.starProjection u = W.starProjection y at huy
  refine Submodule.mem_sup.2 ⟨_, ⟨u, hu, rfl⟩,
    (ℝ ∙ Δ).starProjection y - (ℝ ∙ Δ).starProjection u,
    Submodule.sub_mem _ ((ℝ ∙ Δ).starProjection_apply_mem y)
      ((ℝ ∙ Δ).starProjection_apply_mem u), ?_⟩
  show Y.starProjection u + ((ℝ ∙ Δ).starProjection y - (ℝ ∙ Δ).starProjection u) = y
  conv_rhs => rw [← Submodule.starProjection_eq_self_iff.2 hy, ← hW y, ← huy]
  rw [← hW u]
  abel

end CobordismProgram.Emptying
