/-
A vertical ribbon with a standard start, read in the cube.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.LiftDiff
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension

/-!
# Plain columns are model columns

A plain column in a frame whose beginning is standard is, in the coordinates of the frame, a
vertical line down to the height `1 / 4` and from there a model column; its framing is in the
classes of those of the lines and of the column.

## Main definitions

* `DefectTQFT.FRS.startCoord`: the height coordinate of the standard beginning.
* `DefectTQFT.FRS.BulkFrame.Shows`: a ribbon point with given coordinates.

## Main results

* `DefectTQFT.FRS.exists_startTime`: the time at which the standard beginning is at `1 / 4`.
* `DefectTQFT.FRS.BulkFrame.exists_modelColumn`: the reading.
-/

open CategoryTheory Set
open DGGPR.Spanning (squash unsquash)
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

theorem unsquash_neg (x : ℝ) : unsquash (-x) = -unsquash x := by
  simp [unsquash, neg_div]

theorem squash_zero : squash 0 = 0 := by
  simp [squash]

theorem unsquash_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < unsquash x := by
  refine DGGPR.Spanning.strictMono_squash.lt_iff_lt.1 ?_
  rw [DGGPR.Spanning.squash_unsquash (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩), squash_zero]
  exact hx.1

theorem exists_hasDerivAt_unsquash {x : ℝ} (hx : |x| < 1) :
    ∃ d, 0 < d ∧ HasDerivAt unsquash d x := by
  have hd := ((DGGPR.Spanning.contDiffAt_unsquash hx).differentiableAt (by simp)).hasDerivAt
  refine ⟨_, ?_, hd⟩
  have h1 : HasDerivAt (fun y => squash (unsquash y))
      (deriv squash (unsquash x) * deriv unsquash x) x :=
    ((DGGPR.Spanning.contDiff_squash.differentiable (by simp) _).hasDerivAt).comp x hd
  have h2 : HasDerivAt (fun y => squash (unsquash y)) 1 x :=
    (hasDerivAt_id x).congr_of_eventuallyEq
      (by filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hx] with y hy
          exact DGGPR.Spanning.squash_unsquash hy)
  exact (pos_iff_pos_of_mul_pos (h1.unique h2 ▸ one_pos)).1 (DGGPR.Spanning.deriv_squash_pos _)

theorem exists_hasDerivAt_columnHeight {R m s : ℝ} (hm : 0 < m) (hmR : m ≤ R) (hs : s < 1) :
    ∃ d, d < 0 ∧ HasDerivAt (columnHeight R m) d s := by
  have h1 := (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (2 * s)
  have hS : 0 ≤ deriv smoothTransition (2 * s) := smoothTransition.monotone.deriv_nonneg
  have hx : 0 < 1 - s := sub_pos.2 hs
  have hE : HasDerivAt expNegInvGlue (Real.exp (-(1 - s)⁻¹) * (-(-((1 - s) ^ 2)⁻¹))) (1 - s) := by
    refine ((Real.hasDerivAt_exp _).comp (1 - s)
      (hasDerivAt_inv hx.ne').neg).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hy)]
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  refine ⟨_, ?_, (((h1.hasDerivAt.comp s h2).const_sub 1).const_mul (R - m)).add
    (((hE.comp s ((hasDerivAt_id s).const_sub 1)).div_const (expNegInvGlue 1)).const_mul m)⟩
  have he : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  have hc : 0 < Real.exp (-(1 - s)⁻¹) * (((1 - s) ^ 2)⁻¹) :=
    mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos hx 2))
  have : m * (Real.exp (-(1 - s)⁻¹) * -(-((1 - s) ^ 2)⁻¹) * -1 / expNegInvGlue 1) < 0 := by
    rw [neg_neg, mul_neg_one, neg_div, mul_neg, neg_lt_zero]
    exact mul_pos hm (div_pos hc he)
  nlinarith [mul_nonneg (sub_nonneg.2 hmR) (mul_nonneg hS (zero_le_two : (0 : ℝ) ≤ 2))]

/-- The height coordinate of the standard beginning of a column. -/
def startCoord (R m Λ s : ℝ) : ℝ :=
  unsquash (columnHeight R m s / R) / Λ

theorem columnHeight_zero (R m : ℝ) : columnHeight R m 0 = R := by
  rw [columnHeight, mul_zero, smoothTransition.zero, sub_zero,
    div_self (expNegInvGlue.pos_of_pos one_pos).ne']
  ring

theorem columnHeight_pos {R m s : ℝ} (hm : 0 < m) (hmR : m ≤ R) (hs : s < 1) :
    0 < columnHeight R m s :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hmR)
    (sub_nonneg.2 (smoothTransition.le_one _))) (mul_pos hm (div_pos
      (expNegInvGlue.pos_of_pos (sub_pos.2 hs)) (expNegInvGlue.pos_of_pos one_pos)))

theorem columnHeight_lt {R m s t : ℝ} (hm : 0 < m) (hmR : m ≤ R) (hst : s < t) (ht : t < 1) :
    columnHeight R m t < columnHeight R m s := by
  refine strictAntiOn_of_deriv_neg (convex_Iic t)
    (f := columnHeight R m) (fun x hx => ?_) (fun x hx => ?_) hst.le self_mem_Iic hst
  · obtain ⟨d, -, h⟩ := exists_hasDerivAt_columnHeight hm hmR (lt_of_le_of_lt hx ht)
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Iic] at hx
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_columnHeight hm hmR (hx.trans ht)
    exact h.deriv ▸ hd

theorem startRatio_mem {R m s : ℝ} (hm : 0 < m) (hmR : m ≤ R) (hs : s ∈ Ioo (0 : ℝ) 1) :
    columnHeight R m s / R ∈ Ioo (0 : ℝ) 1 := by
  have hR := hm.trans_le hmR
  refine ⟨div_pos (columnHeight_pos hm hmR hs.2) hR, (div_lt_one hR).2 ?_⟩
  exact (columnHeight_lt hm hmR hs.1 hs.2).trans_eq (columnHeight_zero R m)

theorem exists_hasDerivAt_startCoord {R m Λ s : ℝ} (hm : 0 < m) (hmR : m ≤ R) (hΛ : 0 < Λ)
    (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ d, d < 0 ∧ HasDerivAt (startCoord R m Λ) d s := by
  obtain ⟨a, ha, h1⟩ := exists_hasDerivAt_columnHeight hm hmR hs.2
  have hr := startRatio_mem hm hmR hs
  obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_unsquash (abs_lt.2 ⟨by linarith [hr.1], hr.2⟩)
  have h3 : HasDerivAt (startCoord R m Λ) (c * (a / R) / Λ) s :=
    (HasDerivAt.comp (h := fun t => columnHeight R m t / R) s h2 (h1.div_const R)).div_const Λ
  exact ⟨_, div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hc (div_neg_of_neg_of_pos ha (hm.trans_le hmR))) hΛ, h3⟩

theorem startCoord_lt {R m Λ s t : ℝ} (hm : 0 < m) (hmR : m ≤ R) (hΛ : 0 < Λ) (hs : 0 < s)
    (hst : s < t) (ht : t < 1) : startCoord R m Λ t < startCoord R m Λ s := by
  refine strictAntiOn_of_deriv_neg (convex_Icc s t)
    (f := startCoord R m Λ) (fun x hx => ?_) (fun x hx => ?_) (left_mem_Icc.2 hst.le)
    (right_mem_Icc.2 hst.le) hst
  · obtain ⟨d, -, h⟩ := exists_hasDerivAt_startCoord hm hmR hΛ
      ⟨hs.trans_le hx.1, hx.2.trans_lt ht⟩
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Icc] at hx
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_startCoord hm hmR hΛ ⟨hs.trans hx.1, hx.2.trans ht⟩
    exact h.deriv ▸ hd

/-- Every height from `1 / 4` on is met before the time of the height `1 / 4`. -/
theorem exists_startCoord_eq {R m Λ t x : ℝ} (hm : 0 < m) (hmR : m ≤ R) (hΛ : 0 < Λ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : startCoord R m Λ t ≤ x) :
    ∃ s ∈ Ioc 0 t, startCoord R m Λ s = x := by
  have hR := hm.trans_le hmR
  have hr := startRatio_mem hm hmR ht
  have h1 : columnHeight R m t ≤ R * squash (Λ * x) := by
    have h2 : unsquash (columnHeight R m t / R) ≤ Λ * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hΛ).1 hx
    have := DGGPR.Spanning.strictMono_squash.monotone h2
    rw [DGGPR.Spanning.squash_unsquash (abs_lt.2 ⟨by linarith [hr.1], hr.2⟩), div_le_iff₀ hR]
      at this
    linarith
  have h2 : R * squash (Λ * x) < R :=
    mul_lt_of_lt_one_right hR (abs_lt.1 (DGGPR.Spanning.abs_squash_lt _)).2
  have hcont : ContinuousOn (columnHeight R m) (Icc 0 t) := fun y hy => by
    obtain ⟨d, -, h⟩ := exists_hasDerivAt_columnHeight hm hmR (hy.2.trans_lt ht.2)
    exact h.continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht.1.le hcont
    ⟨h1, by rw [columnHeight_zero]; exact h2.le⟩
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun e => ?_, hs.2⟩, ?_⟩
  · rw [← e, columnHeight_zero] at he
    linarith
  · rw [startCoord, he, mul_div_cancel_left₀ _ hR.ne', DGGPR.Spanning.unsquash_squash,
      mul_div_cancel_left₀ _ hΛ.ne']

/-- The time at which the standard beginning is at the height `1 / 4`. -/
theorem exists_startTime {R m Λ s₁ : ℝ} (hm : 0 < m) (hmR : m ≤ R) (hΛ : 0 < Λ)
    (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1) (h : startCoord R m Λ s₁ < 1 / 4) :
    ∃ s₀ ∈ Ioo 0 s₁, startCoord R m Λ s₀ = 1 / 4 := by
  obtain ⟨s, hs, he⟩ := exists_startCoord_eq hm hmR hΛ hs₁ h.le
  exact ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun e => by rw [e] at he; linarith⟩, he⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {D : Double X}

namespace BulkFrame

variable (F : BulkFrame X b)

/-- At the time `s` the framed curve `f`, `ν` has the coordinates `u`, its velocity is along `τ`
and its framing in the class of `n`. -/
def Shows (h : X.carrier → ℝ) (Λ : ℝ) (f : ℝ → X.carrier × ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (s : ℝ) (u τ n : ℝ × ℝ × ℝ) : Prop :=
  f s = F.liftMap h Λ u ∧ (∃ l : ℝ, 0 < l ∧ curveVelocity f s = l • F.liftDiff h Λ u τ) ∧
    ∃ β : ℝ, 0 < β ∧ ∃ γ : ℝ, ν s = β • F.liftDiff h Λ u n + γ • F.liftDiff h Λ u τ

omit [RightRigidCategory C] in
theorem map_origin (above : Bool) : F (columnSlot above * 0, 0) = X.bulkPt b := by
  rw [mul_zero]
  exact F.map_zero

omit [RightRigidCategory C] in
theorem origin_mem_dom : ((0, 0) : ℝ × ℝ) ∈ F.dom :=
  F.rect_subset ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

omit [RightRigidCategory C] in
theorem slot_mem_dom (above : Bool) {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) :
    ((columnSlot above * g, g) : ℝ × ℝ) ∈ F.dom := by
  refine F.rect_subset ⟨?_, ⟨by linarith [hg.1], by linarith [hg.2]⟩⟩
  cases above <;> simp only [columnSlot, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
    constructor <;> linarith [hg.1, hg.2]

omit [RightRigidCategory C] in
/-- On the verticals the standard framing is in the class of the direction to the viewer. -/
theorem exists_class_start (D : Double X) {Λ : ℝ} (hΛ : 0 < Λ) (a : ℝ) (above : Bool) {s η : ℝ}
    (hs : s < 1 / 2) (hs' : s ≤ 1 / 4) (hη : 1 / 8 < columnSide above * η) :
    ∃ β : ℝ, 0 < β ∧ ∃ γ : ℝ, F.columnFraming a above s =
      β • F.liftDiff D.height Λ (η, 0, 0) (viewerVec (frameAngle a) η) +
        γ • F.liftDiff D.height Λ (η, 0, 0) (1, 0, 0) := by
  have hp : columnProfile s = 0 := by
    rw [columnProfile, expNegInvGlue.zero_of_nonpos (by linarith), zero_div]
  have hr : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  set u : ℝ × ℝ × ℝ := (η, 0, 0)
  set x := F.columnFraming a above s -
    ((1 - s) * Real.sqrt (1 + a ^ 2)) • F.liftDiff D.height Λ u (viewerVec (frameAngle a) η)
  have hK := F.liftDiff_vertical_pos D hΛ (u := u) F.origin_mem_dom
  have hx : x.1 = 0 := by
    simp only [x, columnFraming, hp, mul_zero, smoothTransition.zero_of_nonpos
      (show 4 * s - 2 ≤ 0 by linarith), smoothTransition.zero_of_nonpos
      (show 4 * s - 1 ≤ 0 by linarith), sub_zero, mul_one, viewerVec_frameAngle a hη,
      Prod.fst_sub, liftDiff_fst, u, ← map_smul, ← map_sub, Prod.smul_mk,
      smul_eq_mul]
    rw [← _root_.map_zero (F.diff ((0, 0) : ℝ × ℝ))]
    congr 1
    ext <;> simp <;> field_simp <;> ring
  refine ⟨_, mul_pos (show (0 : ℝ) < 1 - s by linarith) hr,
    x.2 / (F.liftDiff D.height Λ u (1, 0, 0)).2,
    eq_add_of_sub_eq' (Prod.ext ?_ ?_)⟩
  · refine hx.trans ?_
    rw [Prod.smul_fst, liftDiff_fst]
    exact ((smul_eq_zero_of_right _ (_root_.map_zero _))).symm
  · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hK.ne']

variable {F} {above : Bool} {f : ℝ → X.carrier × ℝ} {ν νs : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  {m a Λ s₀ s₁ : ℝ}

/-- The coordinates `(H, slot · G, G)` of the curve `f` from the time `s₀` on, which stands
vertically, as the standard beginning, up to `s₁`. -/
structure IsCoordPath (D : Double X) (F : BulkFrame X b) (Λ m : ℝ) (above : Bool)
    (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (s₀ s₁ : ℝ)
    (H G : ℝ → ℝ) : Prop where
  contDiff_height : ContDiff ℝ ∞ H
  contDiff_profile : ContDiff ℝ ∞ G
  eq : ∀ s ∈ Icc s₀ 1, f s = F.liftMap D.height Λ (columnPath above H G s)
  mem_dom : ∀ s ∈ Icc s₀ 1, (columnPath above H G s).2 ∈ F.dom
  velocity : ∀ s ∈ Icc s₀ 1, curveVelocity f s =
    F.liftDiff D.height Λ (columnPath above H G s) (deriv (columnPath above H G) s)
  lead : ∀ s ∈ Icc s₀ s₁, H s = columnSide above *
    startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s ∧ G s = 0
  sign : ∀ s ∈ Ico s₀ 1, 0 < columnSide above * H s
  low : ∀ s ∈ Icc s₁ 1, |H s| ≤ 1 / 16
  monotone : MonotoneOn G (Icc s₀ 1)
  end_eq : H 1 = 0 ∧ G 1 = 1 ∧ deriv H 1 = 0 ∧ 0 < deriv G 1
  leaning : ∀ s ∈ Ioo s₀ 1, ∃ α β : ℝ,
    (ν s).1 = F.diff (columnPath above H G s).2 (α, β) ∧
      (G s = 0 → 0 < columnSide above * α ∧ deriv G s = 0) ∧
      (G s ≠ 0 → 0 ≤ columnSide above * (α - columnSlot above * β))

omit [RightRigidCategory C] in
theorem snd_liftDiff_end (D : Double X) (F : BulkFrame X b) (Λ : ℝ) (above : Bool)
    (v : ℝ × ℝ × ℝ) :
    (F.liftDiff D.height Λ (0, columnSlot above, 1) v).2 =
      v.1 * (F.liftDiff D.height Λ (0, columnSlot above, 1) (1, 0, 0)).2 := by
  have hdom1 : ((columnSlot above, 1) : ℝ × ℝ) ∈ F.dom := by
    simpa using F.slot_mem_dom above (right_mem_Icc.2 zero_le_one)
  conv_lhs => rw [show v = v.1 • (1, 0, 0) + ((0 : ℝ), v.2) by simp [Prod.ext_iff]]
  rw [map_add, map_smul, Prod.snd_add, F.liftDiff_slice D Λ hdom1, add_zero]
  rfl

omit [RightRigidCategory C] in
/-- The coordinates of a plain column with a standard start. -/
theorem exists_coordPath (hΛ : 0 < Λ)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (hcol : IsPlainColumn D.height F above f ν)
    (hend : (f 1).2 = 0 ∧ ν 1 = (0, 1) ∧ ∃ c l : ℝ, 0 < l ∧
      curveVelocity f 1 = (F.diff (columnSlot above, 1) (c, l), 0))
    (hs₁ : s₁ ∈ Ioc (0 : ℝ) (1 / 4))
    (hstart : ∀ s ∈ Icc 0 s₁,
      f s = F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s ∧
        ν s = F.columnFraming a above s)
    (hlow : ∀ s ∈ Icc s₁ 1, |unsquash ((f s).2 / Real.sqrt (D.height (f s).1)) / Λ| ≤ 1 / 16)
    (hs₀ : s₀ ∈ Ioo 0 s₁) :
    (∀ s ∈ Ioc 0 s₁, f s = F.liftMap D.height Λ
      (columnSide above * startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s, 0, 0)) ∧
    ∃ H G, IsCoordPath D F Λ m above f ν s₀ s₁ H G := by
  obtain ⟨g₀, hg₀m, hg₀0, hg₀1, hg₀f, hprof⟩ := hcol.profile
  have hg₀mem : ∀ s ∈ Icc (0 : ℝ) 1, g₀ s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨hg₀0 ▸ hg₀m (left_mem_Icc.2 zero_le_one) hs hs.1,
      hg₀1 ▸ hg₀m hs (right_mem_Icc.2 zero_le_one) hs.2⟩
  have hO : ∀ s ∈ Ioc (0 : ℝ) 1, (f s).1 ∈ F '' F.dom ∧ (f s).2 ^ 2 < D.height (f s).1 := by
    intro s hs
    refine ⟨hg₀f s (Ioc_subset_Icc_self hs) ▸ mem_image_of_mem F
      (F.slot_mem_dom above (hg₀mem s (Ioc_subset_Icc_self hs))), ?_⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · rw [hend.1, zero_pow two_ne_zero, hg₀f 1 (right_mem_Icc.2 zero_le_one)]
      exact F.height_pos D (F.slot_mem_dom above (hg₀mem 1 (right_mem_Icc.2 zero_le_one)))
    · exact (hcol.side s ⟨hs.1, h1⟩).2
  set w := fun s => F.liftCoord D.height Λ (f s)
  have hwf : ∀ s ∈ Ioc (0 : ℝ) 1, F.liftMap D.height Λ (w s) = f s := fun s hs =>
    F.liftMap_liftCoord D hΛ.ne' (hO s hs).1 (hO s hs).2
  have hw2 : ∀ s ∈ Icc (0 : ℝ) 1, (w s).2 = (columnSlot above * g₀ s, g₀ s) := fun s hs => by
    show F.chart.inv (f s).1 = _
    rw [hg₀f s hs]
    exact F.chart.inv_apply (F.slot_mem_dom above (hg₀mem s hs))
  have h41 : s₁ < 1 := by linarith [hs₁.2]
  have hwstart : ∀ s ∈ Ioc 0 s₁, w s = (columnSide above *
      startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s, 0, 0) := fun s hs => by
    have hp : columnProfile s = 0 := by
      rw [columnProfile, expNegInvGlue.zero_of_nonpos (by linarith [hs.2, hs₁.2]), zero_div]
    show F.liftCoord D.height Λ (f s) = _
    rw [(hstart s ⟨hs.1.le, hs.2⟩).1, columnStrand, hp, liftCoord, F.map_origin above,
      show F.chart.inv (X.bulkPt b) = (0, 0) by
        rw [← F.map_zero]; exact F.chart.inv_apply F.origin_mem_dom, startCoord]
    refine Prod.ext ?_ rfl
    show unsquash _ / Λ = columnSide above * (unsquash _ / Λ)
    rw [← mul_div_assoc]
    cases above <;> simp [columnSide, neg_div, unsquash_neg]
  refine ⟨fun s hs => by rw [← hwstart s hs, hwf s ⟨hs.1, hs.2.trans h41.le⟩], ?_⟩
  set a₀ := s₀ / 2 with ha₀
  have ha₀1 : a₀ < 1 := by linarith [hs₀.2]
  have ha₀0 : 0 < a₀ := by linarith [hs₀.1]
  have hsub : Icc a₀ 1 ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨ha₀0.trans_le hs.1, hs.2⟩
  have hwd : ContDiffOn ℝ ∞ w (Icc a₀ 1) := fun s hs => by
    have hs' := hsub hs
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      ((F.contMDiffAt_liftCoord D Λ (hO s hs').1 (hO s hs').2).comp_contMDiffWithinAt s
        ((hf s (Ioc_subset_Icc_self hs')).mono (hsub.trans Ioc_subset_Icc_self)))
  obtain ⟨H, hH, hHw⟩ := Canon.exists_contDiff_eqOn_Icc ha₀1
    (contDiff_fst.comp_contDiffOn hwd : ContDiffOn ℝ ∞ (fun s => (w s).1) (Icc a₀ 1))
  obtain ⟨G, hG, hGw⟩ := Canon.exists_contDiff_eqOn_Icc ha₀1
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hwd :
      ContDiffOn ℝ ∞ (fun s => (w s).2.2) (Icc a₀ 1))
  have hGg : ∀ s ∈ Icc a₀ 1, G s = g₀ s := fun s hs => by
    rw [hGw hs]
    exact congrArg Prod.snd (hw2 s (Ioc_subset_Icc_self (hsub hs)))
  have hwP : ∀ s ∈ Icc a₀ 1, w s = columnPath above H G s := fun s hs => by
    refine Prod.ext (hHw hs).symm ?_
    show _ = (columnSlot above * G s, G s)
    rw [hw2 s (Ioc_subset_Icc_self (hsub hs)), hGg s hs]
  have hsI : ∀ s ∈ Icc s₀ 1, s ∈ Icc a₀ 1 := fun s hs => ⟨by linarith [hs.1, hs₀.1], hs.2⟩
  have hdP := hasDerivAt_columnPath (above := above) hH hG
  have hdom : ∀ s ∈ Icc a₀ 1, (columnPath above H G s).2 ∈ F.dom := fun s hs => by
    rw [← hwP s hs, hw2 s (Ioc_subset_Icc_self (hsub hs))]
    exact F.slot_mem_dom above (hg₀mem s (Ioc_subset_Icc_self (hsub hs)))
  have hvel : ∀ s ∈ Icc s₀ 1, curveVelocity f s = F.liftDiff D.height Λ (columnPath above H G s)
      (deriv (columnPath above H G) s) := fun s hs => by
    have hev : f =ᶠ[𝓝[Icc 0 1] s] fun t => F.liftMap D.height Λ (columnPath above H G t) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show a₀ < s by linarith [hs.1, hs₀.1])), self_mem_nhdsWithin] with t ht htI
      rw [← hwP t ⟨le_of_lt ht, htI.2⟩, hwf t (hsub ⟨le_of_lt ht, htI.2⟩)]
    exact F.curveVelocity_eq_liftDiff D Λ ⟨hs₀.1.le.trans hs.1, hs.2⟩ hev (hdom s (hsI s hs))
      (hdP s).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hone : (1 : ℝ) ∈ Icc s₀ 1 := right_mem_Icc.2 (by linarith [hs₀.2])
  have hP1 : columnPath above H G 1 = (0, columnSlot above, 1) := by
    rw [← hwP 1 (hsI 1 hone)]
    refine Prod.ext ?_ ?_
    · simp [w, liftCoord, hend.1, unsquash]
    · rw [hw2 1 (right_mem_Icc.2 zero_le_one), hg₀1, mul_one]
  have hdom1 : ((columnSlot above, 1) : ℝ × ℝ) ∈ F.dom := by
    simpa using F.slot_mem_dom above (right_mem_Icc.2 zero_le_one)
  obtain ⟨c, l, hl, hv1⟩ := hend.2.2
  have hvel1 := hvel 1 hone
  rw [hP1, hv1, (hdP 1).deriv] at hvel1
  refine ⟨H, G, hH, hG, fun s hs => ?_, fun s hs => hdom s (hsI s hs), hvel, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_, fun x hx y hy hxy => ?_, ⟨congrArg Prod.fst hP1, ?_, ?_, ?_⟩,
    fun s hs => ?_⟩
  · rw [← hwP s (hsI s hs), hwf s ⟨hs₀.1.trans_le hs.1, hs.2⟩]
  · have e := (hwP s (hsI s ⟨hs.1, hs.2.trans h41.le⟩)).symm.trans
      (hwstart s ⟨hs₀.1.trans_le hs.1, hs.2⟩)
    exact ⟨congrArg Prod.fst e, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e⟩
  · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.1.trans_le hs.1, hs.2⟩
    obtain ⟨hσt, hlt⟩ := hcol.side _ hs'
    have hh : 0 < D.height (f s).1 := (sq_nonneg _).trans_lt hlt
    have hx : columnSide above * (f s).2 / Real.sqrt (D.height (f s).1) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos hσt (Real.sqrt_pos.2 hh), (div_lt_one (Real.sqrt_pos.2 hh)).2 ?_⟩
      rw [Real.lt_sqrt hσt.le, mul_pow, sq (columnSide above), columnSide_mul_self, one_mul]
      exact hlt
    have := div_pos (unsquash_pos hx) hΛ
    rw [show H s = unsquash ((f s).2 / Real.sqrt (D.height (f s).1)) / Λ from
      hHw (hsI s (Ico_subset_Icc_self hs))]
    cases above <;> simpa [columnSide, neg_div, unsquash_neg] using this
  · rw [show H s = unsquash ((f s).2 / Real.sqrt (D.height (f s).1)) / Λ from
      hHw ⟨by linarith [hs.1, hs₀.1, hs₀.2], hs.2⟩]
    exact hlow s hs
  · rw [hGg x (hsI x hx), hGg y (hsI y hy)]
    exact hg₀m (Ioc_subset_Icc_self (hsub (hsI x hx))) (Ioc_subset_Icc_self (hsub (hsI y hy))) hxy
  · exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hP1
  · have := congrArg Prod.snd hvel1
    rw [snd_liftDiff_end] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (F.liftDiff_vertical_pos D hΛ hdom1).ne'
  · have := (F.chart.bijective_diff hdom1).injective (congrArg Prod.fst hvel1)
    exact lt_of_lt_of_eq hl (congrArg Prod.snd this)
  · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.1.trans hs.1, hs.2⟩
    have hq : (columnPath above H G s).2 = (columnSlot above * g₀ s, g₀ s) := by
      show (columnSlot above * G s, G s) = _
      rw [hGg s (hsI s (Ioo_subset_Icc_self hs))]
    obtain ⟨α, β, γ, hν1, -, hz, hnz⟩ := hprof s hs'
    refine ⟨α, β, hq ▸ hν1, fun h0 => ⟨hz ?_, IsLocalMin.deriv_eq_zero ?_⟩, fun h0 => (hnz ?_).1⟩
    · rw [← hGg s (hsI s (Ioo_subset_Icc_self hs)), h0]
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
      rw [h0, hGg t (hsI t ht)]
      exact (hg₀mem t (Ioc_subset_Icc_self (hsub (hsI t ht)))).1
    · rwa [← hGg s (hsI s (Ioo_subset_Icc_self hs))]

omit [RightRigidCategory C] in
/-- A smooth framing of the coordinates in the classes, along the first axis at the end. -/
theorem IsCoordPath.exists_framing {H G : ℝ → ℝ} (hP : IsCoordPath D F Λ m above f ν s₀ s₁ H G)
    (hΛ : 0 < Λ) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hνs : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun s => (⟨f s, νs s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1))
    (hcls : ∀ s ∈ Icc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧ νs s = β • ν s + γ • curveVelocity f s)
    (hν1 : ν 1 = (0, 1)) :
    ∃ N₁ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ N₁ ∧ (N₁ 1).2 = 0 ∧ 0 < (N₁ 1).1 ∧
      ∀ s ∈ Icc s₀ 1, ∃ β γ : ℝ, 0 < β ∧
        F.liftDiff D.height Λ (columnPath above H G s) (N₁ s) =
          β • ν s + γ • curveVelocity f s := by
  have hcoord : ∀ s ∈ Icc s₀ 1, F.liftCoord D.height Λ (f s) = columnPath above H G s :=
    fun s hs => by rw [hP.eq s hs, F.liftCoord_liftMap D hΛ.ne' (hP.mem_dom s hs)]
  obtain ⟨n₀, hn₀, hn₀ν⟩ := F.exists_pullback D hΛ
    (hνs.mono (Icc_subset_Icc hs₀.1.le le_rfl) : ContMDiffOn _ _ _ _ (Icc s₀ 1)) fun s hs => by
      rw [hP.eq s hs]
      exact ⟨mem_image_of_mem F (hP.mem_dom s hs), F.sq_liftHeight_lt D Λ (hP.mem_dom s hs)⟩
  obtain ⟨ne, hne, hne0⟩ := Canon.exists_contDiff_eqOn_Icc hs₀.2 hn₀
  have hone : (1 : ℝ) ∈ Icc s₀ 1 := right_mem_Icc.2 hs₀.2.le
  have hP1 : columnPath above H G 1 = (0, columnSlot above, 1) := by
    simp [columnPath, hP.end_eq.1, hP.end_eq.2.1]
  have hdom1 : ((columnSlot above, 1) : ℝ × ℝ) ∈ F.dom := by
    simpa using F.slot_mem_dom above (right_mem_Icc.2 zero_le_one)
  have hd := (hasDerivAt_columnPath (above := above) hP.contDiff_height hP.contDiff_profile 1).deriv
  have hneν : ∀ s ∈ Icc s₀ 1, ∃ β γ : ℝ, 0 < β ∧
      F.liftDiff D.height Λ (columnPath above H G s) (ne s) =
        β • ν s + γ • curveVelocity f s := fun s hs => by
    rw [← hcoord s hs, hne0 hs, hn₀ν s hs]
    exact hcls s ⟨hs₀.1.le.trans hs.1, hs.2⟩
  set κ₁ := (ne 1).2.2 / deriv G 1
  refine ⟨fun s => ne s - κ₁ • deriv (columnPath above H G) s,
    hne.sub ((contDiff_infty_iff_deriv.1
      (contDiff_columnPath hP.contDiff_height hP.contDiff_profile)).2.const_smul κ₁), ?_, ?_,
    fun s hs => ?_⟩
  rotate_right
  · obtain ⟨β, γ, hβ, e⟩ := hneν s hs
    refine ⟨β, γ - κ₁, hβ, ?_⟩
    rw [map_sub, map_smul, e, ← hP.velocity s hs, sub_smul, add_sub_assoc]
  all_goals
    obtain ⟨β, γ, hβ, e⟩ := hneν 1 hone
    rw [hP.velocity 1 hone, hP1, hν1, hd, hP.end_eq.2.2.1] at e
    have e2 : (ne 1).2 = γ • ((columnSlot above * deriv G 1, deriv G 1) : ℝ × ℝ) := by
      refine (F.chart.bijective_diff hdom1).injective ?_
      show F.diff (columnSlot above, 1) _ = F.diff (columnSlot above, 1) _
      rw [map_smul]
      simpa [liftDiff_fst] using congrArg Prod.fst e
    have hγ : κ₁ = γ := by
      simp only [κ₁, e2, Prod.smul_snd, smul_eq_mul, mul_div_cancel_right₀ _ hP.end_eq.2.2.2.ne']
  · show (ne 1).2 - κ₁ • (deriv (columnPath above H G) 1).2 = 0
    rw [hd, e2, hγ, sub_self]
  · show 0 < (ne 1).1 - κ₁ * (deriv (columnPath above H G) 1).1
    rw [hd, hP.end_eq.2.2.1, mul_zero, sub_zero]
    have e1 := congrArg Prod.snd e
    rw [snd_liftDiff_end D F Λ above (ne 1), Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
      F.liftDiff_slice D Λ hdom1] at e1
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at e1
    have hK := F.liftDiff_vertical_pos D hΛ (u := ((0 : ℝ), columnSlot above, (1 : ℝ))) hdom1
    exact (pos_iff_pos_of_mul_pos (hβ.trans_eq e1.symm)).2 hK

omit [RightRigidCategory C] in
/-- On the vertical part the velocity is vertical and the viewer is in the class of the framing. -/
theorem IsCoordPath.class_lead {H G : ℝ → ℝ} (hP : IsCoordPath D F Λ m above f ν s₀ s₁ H G)
    (hΛ : 0 < Λ) (hm : 0 < m) (hmR : m ≤ Real.sqrt (D.height (X.bulkPt b))) (hs₀ : 0 < s₀)
    (hlt : s₀ < s₁) (hs₁ : s₁ ≤ 1 / 4) (hν : ∀ s ∈ Icc 0 s₁, ν s = F.columnFraming a above s)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) (h8 : 1 / 8 < columnSide above * H s) :
    (deriv G s = 0 ∧ columnSide above * deriv H s < 0) ∧ ∃ β γ : ℝ, 0 < β ∧
      F.liftDiff D.height Λ (columnPath above H G s) (viewerVec (frameAngle a) (H s)) =
        β • ν s + γ • curveVelocity f s := by
  obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_startCoord hm hmR hΛ
    (s := s) ⟨hs₀.trans_le hs.1, by linarith [hs.2]⟩
  have hu : UniqueDiffWithinAt ℝ (Icc s₀ s₁) s := uniqueDiffOn_Icc hlt _ hs
  have hw1 : deriv H s = columnSide above * d := hu.eq_deriv _
    (hP.contDiff_height.differentiable (by simp) _).hasDerivAt.hasDerivWithinAt
    ((hdd.const_mul _).hasDerivWithinAt.congr (fun t ht => (hP.lead t ht).1) (hP.lead s hs).1)
  have hw2 : deriv G s = 0 := hu.eq_deriv _
    (hP.contDiff_profile.differentiable (by simp) _).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const s (Icc s₀ s₁) (0 : ℝ)).congr (fun t ht => (hP.lead t ht).2)
      (hP.lead s hs).2)
  have hneg : columnSide above * deriv H s < 0 := by
    rw [hw1, ← mul_assoc, columnSide_mul_self, one_mul]; exact hd
  refine ⟨⟨hw2, hneg⟩, ?_⟩
  obtain ⟨β, hβ, γ, e⟩ := F.exists_class_start D hΛ a above (s := s) (η := H s)
    (by linarith [hs.2]) (hs.2.trans hs₁) h8
  have hpath : columnPath above H G s = (H s, 0, 0) := by simp [columnPath, (hP.lead s hs).2]
  have hne : deriv H s ≠ 0 := fun h0 => by simp [h0] at hneg
  have hv : curveVelocity f s = deriv H s • F.liftDiff D.height Λ (H s, 0, 0) (1, 0, 0) := by
    rw [hP.velocity s ⟨hs.1, by linarith [hs.2]⟩, hpath,
      (hasDerivAt_columnPath hP.contDiff_height hP.contDiff_profile s).deriv, hw2, ← map_smul]
    simp
  refine ⟨β⁻¹, -(β⁻¹ * γ) / deriv H s, inv_pos.2 hβ, ?_⟩
  rw [hν s ⟨hs₀.le.trans hs.1, hs.2⟩, hpath, e, hv, smul_add, smul_smul, smul_smul, smul_smul,
    inv_mul_cancel₀ hβ.ne', one_smul, div_mul_cancel₀ _ hne, neg_smul]
  abel

theorem timeChange_mem (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    s₀ + (1 - s₀) * u ∈ Icc s₀ 1 :=
  ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hs₀.2) hu.1],
    by nlinarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hs₀.2)]⟩

omit [RightRigidCategory C] in
/-- A framing of the coordinates which looks at the viewer at the beginning. -/
theorem IsCoordPath.exists_blend {H G : ℝ → ℝ} (hP : IsCoordPath D F Λ m above f ν s₀ s₁ H G)
    (hΛ : 0 < Λ) (hm : 0 < m) (hmR : m ≤ Real.sqrt (D.height (X.bulkPt b))) (hs₀ : 0 < s₀)
    (hlt : s₀ < s₁) (hs₁ : s₁ ≤ 1 / 4) (hν : ∀ s ∈ Icc 0 s₁, ν s = F.columnFraming a above s)
    (hη₀ : startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s₀ = 1 / 4)
    {N₁ : ℝ → ℝ × ℝ × ℝ} (hN₁ : ContDiff ℝ ∞ N₁)
    (hcls : ∀ s ∈ Icc s₀ 1, ∃ β γ : ℝ, 0 < β ∧
      F.liftDiff D.height Λ (columnPath above H G s) (N₁ s) = β • ν s + γ • curveVelocity f s) :
    ∃ n : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ n ∧ n 1 = N₁ 1 ∧
      (∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), n u = viewerVec (frameAngle a) (H (s₀ + (1 - s₀) * u))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧
        F.liftDiff D.height Λ (columnPath above H G (s₀ + (1 - s₀) * u)) (n u) =
          β • ν (s₀ + (1 - s₀) * u) + γ • curveVelocity f (s₀ + (1 - s₀) * u) := by
  have h10 : 0 < 1 - s₀ := by linarith
  have hφc : ContDiff ℝ ∞ fun u : ℝ => s₀ + (1 - s₀) * u := by fun_prop
  have h0 : 1 / 8 < columnSide above * H (s₀ + (1 - s₀) * 0) := by
    rw [mul_zero, add_zero, (hP.lead s₀ (left_mem_Icc.2 hlt.le)).1, hη₀, ← mul_assoc,
      columnSide_mul_self]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((continuous_const.mul
    ((hP.contDiff_height.comp hφc).continuous)).isOpen_preimage _ isOpen_Ioi) 0 h0
  set δ := min ((s₁ - s₀) / (1 - s₀)) (ε / 2)
  have hδ : 0 < δ := lt_min (div_pos (sub_pos.2 hlt) h10) (by linarith)
  set c₀ := fun u => smoothTransition (2 - 4 / δ * u)
  have hc₀c : ContDiff ℝ ∞ c₀ := smoothTransition.contDiff.comp (by fun_prop)
  have hc₀0 : ∀ u, δ / 2 ≤ u → c₀ u = 0 := fun u hu => smoothTransition.zero_of_nonpos (by
    have : 4 / δ * (δ / 2) = 2 := by field_simp; norm_num
    linarith [mul_le_mul_of_nonneg_left hu (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ.le)])
  have h1δ : δ / 2 ≤ 1 := by
    have : (s₁ - s₀) / (1 - s₀) ≤ 1 := (div_le_one h10).2 (by linarith)
    linarith [min_le_left ((s₁ - s₀) / (1 - s₀)) (ε / 2)]
  refine ⟨fun u => c₀ u • viewerVec (frameAngle a) (H (s₀ + (1 - s₀) * u)) +
    (1 - c₀ u) • N₁ (s₀ + (1 - s₀) * u), ?_, ?_, ?_, fun u hu => ?_⟩
  · have hv : ContDiff ℝ ∞ fun u => viewerVec (frameAngle a) (H (s₀ + (1 - s₀) * u)) :=
      (((contDiff_cubeMap (frameAngle a)).fderiv_right (m := ∞) (by simp)).comp
        ((contDiff_cubeCoord _).comp ((hP.contDiff_height.comp hφc).prodMk
          (contDiff_const (c := ((0 : ℝ), (0 : ℝ))))))).clm_apply contDiff_const
    exact (hc₀c.smul hv).add ((contDiff_const.sub hc₀c).smul (hN₁.comp hφc))
  · simp [hc₀0 1 h1δ]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < δ / 4 by linarith))]
      with u hu
    have : c₀ u = 1 := smoothTransition.one_of_one_le (by
      have : 4 / δ * u ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hδ]; linarith [mem_Iio.1 hu]
      linarith)
    simp [this]
  · have hmem := timeChange_mem ⟨hs₀.le, by linarith⟩ hu
    obtain ⟨β, γ, hβ, e⟩ := hcls _ hmem
    rcases le_or_gt δ u with hu' | hu'
    · refine ⟨β, γ, hβ, ?_⟩
      simp only [hc₀0 u (by linarith), zero_smul, zero_add, sub_zero, one_smul]
      exact e
    have hl : s₀ + (1 - s₀) * u ∈ Icc s₀ s₁ := by
      refine ⟨hmem.1, ?_⟩
      have h := mul_le_mul_of_nonneg_left (hu'.le.trans (min_le_left _ _)) h10.le
      rw [mul_div_cancel₀ _ h10.ne'] at h
      linarith
    have h8 : 1 / 8 < columnSide above * H (s₀ + (1 - s₀) * u) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [min_le_right ((s₁ - s₀) / (1 - s₀)) (ε / 2)])
    obtain ⟨-, β', γ', hβ', e'⟩ := hP.class_lead hΛ hm hmR hs₀ hlt hs₁ hν hl h8
    refine ⟨c₀ u * β' + (1 - c₀ u) * β, c₀ u * γ' + (1 - c₀ u) * γ, ?_, ?_⟩
    · rcases (smoothTransition.le_one (2 - 4 / δ * u)).lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (smoothTransition.nonneg _) hβ'.le) (mul_pos (sub_pos.2 h) hβ)
      · simp only [c₀, h, sub_self, zero_mul, add_zero, one_mul, hβ']
    · rw [map_add, map_smul, map_smul, e, e']
      module

variable {H G : ℝ → ℝ} {n : ℝ → ℝ × ℝ × ℝ}

omit [RightRigidCategory C] in
/-- The coordinates from `s₀` on, over the unit interval, are a model column. -/
theorem IsCoordPath.isModelColumn (hP : IsCoordPath D F Λ m above f ν s₀ s₁ H G)
    (hΛ : 0 < Λ) (hm : 0 < m) (hmR : m ≤ Real.sqrt (D.height (X.bulkPt b))) (hs₀ : 0 < s₀)
    (hlt : s₀ < s₁) (hs₁ : s₁ ≤ 1 / 4)
    (hη₀ : startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s₀ = 1 / 4)
    (hfi : InjOn f (Icc 0 1))
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity f s, ν s])
    (hn : ContDiff ℝ ∞ n) (hn1 : (n 1).2 = 0) (hn1' : 0 < (n 1).1)
    (hnstart : ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ),
      n u = viewerVec (frameAngle a) (H (s₀ + (1 - s₀) * u)))
    (hclass : ∀ u ∈ Icc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧
      F.liftDiff D.height Λ (columnPath above H G (s₀ + (1 - s₀) * u)) (n u) =
        β • ν (s₀ + (1 - s₀) * u) + γ • curveVelocity f (s₀ + (1 - s₀) * u)) :
    IsModelColumn (frameAngle a) above ((s₁ - s₀) / (1 - s₀))
      (fun u => H (s₀ + (1 - s₀) * u)) (fun u => G (s₀ + (1 - s₀) * u)) n := by
  set φ := fun u : ℝ => s₀ + (1 - s₀) * u with hφ
  have h10 : 0 < 1 - s₀ := by linarith
  have hφc : ContDiff ℝ ∞ φ := by fun_prop
  have hφmem : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc s₀ 1 := fun u hu =>
    timeChange_mem ⟨hs₀.le, by linarith⟩ hu
  have hφI : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨hs₀.le.trans (hφmem u hu).1, (hφmem u hu).2⟩
  set u₁ := (s₁ - s₀) / (1 - s₀) with hu₁
  have hu₁1 : u₁ < 1 := (div_lt_one h10).2 (by linarith)
  have hu₁' : (1 - s₀) * u₁ = s₁ - s₀ := by rw [hu₁, mul_div_cancel₀ _ h10.ne']
  have hlead : ∀ u ∈ Icc 0 u₁, φ u ∈ Icc s₀ s₁ := fun u hu =>
    ⟨(hφmem u ⟨hu.1, hu.2.trans hu₁1.le⟩).1, by
      simp only [φ]; linarith [mul_le_mul_of_nonneg_left hu.2 h10.le]⟩
  have hH := hP.contDiff_height
  have hG := hP.contDiff_profile
  have hdφ : ∀ u, HasDerivAt φ (1 - s₀) u := fun u => by
    exact (((hasDerivAt_id u).const_mul (1 - s₀)).const_add s₀).congr_deriv (mul_one _)
  have hdη : ∀ u, deriv (fun u => H (φ u)) u = deriv H (φ u) * (1 - s₀) := fun u =>
    ((hH.differentiable (by simp) _).hasDerivAt.comp u (hdφ u)).deriv
  have hdg : ∀ u, deriv (fun u => G (φ u)) u = deriv G (φ u) * (1 - s₀) := fun u =>
    ((hG.differentiable (by simp) _).hasDerivAt.comp u (hdφ u)).deriv
  have hdP := hasDerivAt_columnPath (above := above) hH hG
  refine ⟨hH.comp hφc, hG.comp hφc, hn, ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun x hx y hy hxy => ?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun x hx y hy e => ?_, hnstart,
    ⟨hn1, hn1'⟩, fun u hu => ?_, fun u hu => ?_⟩
  · show H (φ 0) = _
    simp only [φ, mul_zero, add_zero]
    rw [(hP.lead s₀ (left_mem_Icc.2 hlt.le)).1, hη₀]
    ring
  · have hl := hlead u hu
    refine ⟨(hP.lead _ hl).2, ?_⟩
    obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_startCoord hm hmR hΛ
      (s := φ u) ⟨hs₀.trans_le hl.1, by linarith [hl.2]⟩
    have hw1 : deriv H (φ u) = columnSide above * d := (uniqueDiffOn_Icc hlt _ hl).eq_deriv _
      (hH.differentiable (by simp) _).hasDerivAt.hasDerivWithinAt
      ((hdd.const_mul _).hasDerivWithinAt.congr (fun t ht => (hP.lead t ht).1) (hP.lead _ hl).1)
    rw [hdη, hw1, ← mul_assoc, ← mul_assoc, columnSide_mul_self, one_mul]
    exact mul_neg_of_neg_of_pos hd h10
  · have hs : φ u ∈ Ico s₀ 1 :=
      ⟨(hφmem u (Ioo_subset_Icc_self hu)).1, by simp only [φ]; nlinarith [hu.2]⟩
    refine ⟨hP.sign _ hs, ?_⟩
    rcases le_or_gt u u₁ with hle | hgt
    · show columnSide above * H (φ u) < 1 / 4
      rw [(hP.lead _ (hlead u ⟨hu.1.le, hle⟩)).1, ← mul_assoc, columnSide_mul_self, one_mul, ← hη₀]
      exact startCoord_lt hm hmR hΛ hs₀ (by simp only [φ]; nlinarith [hu.1]) hs.2
    · have := hP.low (φ u) ⟨by simp only [φ]; nlinarith, hs.2.le⟩
      calc columnSide above * H (φ u) ≤ |columnSide above * H (φ u)| := le_abs_self _
        _ = |H (φ u)| := by rw [abs_mul, abs_columnSide, one_mul]
        _ < 1 / 4 := this.trans_lt (by norm_num)
  · refine hP.low _ ⟨show s₁ ≤ s₀ + (1 - s₀) * u by
      nlinarith [mul_le_mul_of_nonneg_left hu.1 h10.le],
      (hφmem u ⟨(div_nonneg (sub_nonneg.2 hlt.le) h10.le).trans hu.1, hu.2⟩).2⟩
  · exact hP.monotone (hφmem x hx) (hφmem y hy) (by simp only [φ]; nlinarith)
  · show G (φ 1) = 1
    simp [φ, hP.end_eq.2.1]
  · show H (φ 1) = 0
    simp [φ, hP.end_eq.1]
  · rw [hdη]
    simp [φ, hP.end_eq.2.2.1]
  · rw [hdg]
    simp only [φ, mul_one, add_sub_cancel]
    exact mul_pos hP.end_eq.2.2.2 h10
  · by_contra! hne'
    rw [hdη, hdg] at hne'
    have := (hind _ (hφI u hu)).ne_zero 0
    rw [Matrix.cons_val_zero, hP.velocity _ (hφmem u hu), (hdP _).deriv,
      (mul_eq_zero.1 hne'.1).resolve_right h10.ne',
      (mul_eq_zero.1 hne'.2).resolve_right h10.ne', mul_zero] at this
    exact this (_root_.map_zero _)
  · have e' : φ x = φ y := hfi (hφI x hx) (hφI y hy) (by
      rw [hP.eq _ (hφmem x hx), hP.eq _ (hφmem y hy)]
      exact congrArg _ e)
    simpa [φ, h10.ne'] using e'
  · obtain ⟨β, γ, hβ, e⟩ := hclass u hu
    rw [show deriv (columnPath above (fun u => H (φ u)) fun u => G (φ u)) u =
      (1 - s₀) • deriv (columnPath above H G) (φ u) from
        ((hdP (φ u)).differentiableAt.hasDerivAt.scomp u (hdφ u)).deriv,
      LinearIndependent.pair_iff]
    intro x y hxy
    have := congrArg (F.liftDiff D.height Λ (columnPath above H G (φ u))) hxy
    rw [_root_.map_zero, map_add, map_smul, map_smul, map_smul, e,
      ← hP.velocity _ (hφmem u hu)] at this
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hind _ (hφI u hu))
      (x * (1 - s₀) + y * γ) (y * β) (by rw [← this]; module)
    have hy : y = 0 := (mul_eq_zero.1 h2).resolve_right hβ.ne'
    subst hy
    exact ⟨(mul_eq_zero.1 (by linarith : x * (1 - s₀) = 0)).resolve_right h10.ne', rfl⟩
  · obtain ⟨β, γ, hβ, e⟩ := hclass u (Ioo_subset_Icc_self hu)
    have hs : φ u ∈ Ioo s₀ 1 :=
      ⟨by simp only [φ]; nlinarith [hu.1], by simp only [φ]; nlinarith [hu.2]⟩
    obtain ⟨α, β', hν1, hz, hnz⟩ := hP.leaning _ hs
    have hd := hP.mem_dom _ (Ioo_subset_Icc_self hs)
    have hn2 : (n u).2 = β • (α, β') + γ • (deriv (columnPath above H G) (φ u)).2 := by
      refine (F.chart.bijective_diff hd).injective ?_
      have e1 := congrArg Prod.fst e
      rw [liftDiff_fst, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hν1,
        hP.velocity _ (Ioo_subset_Icc_self hs), liftDiff_fst] at e1
      show F.diff _ _ = F.diff _ _
      rw [map_add, map_smul, map_smul]
      exact e1
    rw [(hdP _).deriv] at hn2
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hα, hG'⟩ := hz h0
      rw [hG'] at hn2
      have h2 : (n u).2.1 = β * α := by rw [hn2]; simp
      rw [h2, mul_left_comm]
      exact mul_pos hβ hα
    · have h2 : sideLean above (n u) = β * (columnSide above * (α - columnSlot above * β')) := by
        rw [sideLean, hn2]
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
        ring
      rw [h2]
      exact mul_nonneg hβ.le (hnz h0)

omit [RightRigidCategory C] in
/-- **The reading.**  A plain column with a standard start up to `s₁`, low in the coordinates
afterwards, is from the time `s₀` on a model column, and before a vertical line. -/
theorem exists_modelColumn (hΛ : 0 < Λ)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)) (hfi : InjOn f (Icc 0 1))
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity f s, ν s])
    (hνs : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun s => (⟨f s, νs s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1))
    (hcls : ∀ s ∈ Icc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧ νs s = β • ν s + γ • curveVelocity f s)
    (hcol : IsPlainColumn D.height F above f ν)
    (hend : (f 1).2 = 0 ∧ ν 1 = (0, 1) ∧ ∃ c l : ℝ, 0 < l ∧
      curveVelocity f 1 = (F.diff (columnSlot above, 1) (c, l), 0))
    (hm : 0 < m) (hmR : m ≤ Real.sqrt (D.height (X.bulkPt b)))
    (hs₁ : s₁ ∈ Ioc (0 : ℝ) (1 / 4))
    (hstart : ∀ s ∈ Icc 0 s₁,
      f s = F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s ∧
        ν s = F.columnFraming a above s)
    (hlow : ∀ s ∈ Icc s₁ 1, |unsquash ((f s).2 / Real.sqrt (D.height (f s).1)) / Λ| ≤ 1 / 16)
    (hs₀ : s₀ ∈ Ioo 0 s₁)
    (hη₀ : startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s₀ = 1 / 4) :
    ∃ (η g : ℝ → ℝ) (n : ℝ → ℝ × ℝ × ℝ),
      IsModelColumn (frameAngle a) above ((s₁ - s₀) / (1 - s₀)) η g n ∧
      (∀ u ∈ Icc 0 ((s₁ - s₀) / (1 - s₀)), η u = columnSide above *
        startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ (s₀ + (1 - s₀) * u)) ∧
      (∀ s ∈ Ioc 0 s₀, F.Shows D.height Λ f ν s
        (columnSide above * startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s, 0, 0)
        (-columnSide above, 0, 0) (viewerVec (frameAngle a)
          (columnSide above * startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, F.Shows D.height Λ f ν (s₀ + (1 - s₀) * u)
        (columnPath above η g u) (deriv (columnPath above η g) u) (n u) := by
  have h10 : 0 < 1 - s₀ := by linarith [hs₀.2, hs₁.2]
  have hs₀1 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.1, by linarith⟩
  obtain ⟨hhead, H, G, hP⟩ := exists_coordPath hΛ hf hcol hend hs₁ hstart hlow hs₀
  obtain ⟨N₁, hN₁, h1, h1', hN₁c⟩ := hP.exists_framing hΛ hs₀1 hνs hcls hend.2.1
  have hν := fun s hs => (hstart s hs).2
  obtain ⟨n, hn, hn1, hnstart, hnc⟩ :=
    hP.exists_blend hΛ hm hmR hs₀.1 hs₀.2 hs₁.2 hν hη₀ hN₁ hN₁c
  refine ⟨fun u => H (s₀ + (1 - s₀) * u), fun u => G (s₀ + (1 - s₀) * u), n,
    hP.isModelColumn hΛ hm hmR hs₀.1 hs₀.2 hs₁.2 hη₀ hfi hind hn (hn1.symm ▸ h1) (hn1.symm ▸ h1')
      hnstart hnc, fun u hu => (hP.lead _ ⟨?_, ?_⟩).1, fun s hs => ?_, fun u hu => ?_⟩
  · nlinarith [mul_nonneg h10.le hu.1]
  · have h := mul_le_mul_of_nonneg_left hu.2 h10.le
    rw [mul_div_cancel₀ _ h10.ne'] at h
    linarith
  · obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_startCoord hm hmR hΛ
      (s := s) ⟨hs.1, by linarith [hs.2]⟩
    set z := columnSide above * startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s
    have hsc : 1 / 4 ≤ startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ s := by
      rcases hs.2.eq_or_lt with rfl | h'
      · exact hη₀.ge
      · exact hη₀ ▸ (startCoord_lt hm hmR hΛ hs.1 h' hs₀1.2).le
    have hev : f =ᶠ[𝓝[Icc 0 1] s] fun t => F.liftMap D.height Λ
        (columnSide above * startCoord (Real.sqrt (D.height (X.bulkPt b))) m Λ t, 0, 0) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds hs.1 (hs.2.trans_lt hs₀.2))] with t ht
      exact hhead t (Ioo_subset_Ioc_self ht)
    have hv : curveVelocity f s = F.liftDiff D.height Λ (z, 0, 0) (columnSide above * d, 0, 0) :=
      F.curveVelocity_eq_liftDiff D Λ ⟨hs.1.le, hs.2.trans hs₀1.2.le⟩ hev F.origin_mem_dom
        ((hdd.const_mul _).prodMk (hasDerivAt_const s (((0 : ℝ), (0 : ℝ))))).hasDerivWithinAt
    obtain ⟨β, hβ, γ, e⟩ := F.exists_class_start D hΛ a above (s := s) (η := z)
      (by linarith [hs.2, hs₀.2, hs₁.2]) (by linarith [hs.2, hs₀.2, hs₁.2])
      (by show 1 / 8 < columnSide above * (columnSide above * _)
          rw [← mul_assoc, columnSide_mul_self, one_mul]; linarith)
    refine ⟨hhead s ⟨hs.1, by linarith [hs.2, hs₀.2]⟩, ⟨-d, neg_pos.2 hd, ?_⟩, β, hβ,
      -columnSide above * γ, ?_⟩
    · rw [hv, ← map_smul]
      simp [mul_comm]
    · rw [hν s ⟨hs.1.le, by linarith [hs.2, hs₀.2]⟩, e]
      congr 1
      simp only [← map_smul, Prod.smul_mk, smul_eq_mul, mul_zero]
      rw [show -columnSide above * γ * -columnSide above =
        γ * (columnSide above * columnSide above) by ring, columnSide_mul_self]
  · obtain ⟨β, γ, hβ, e⟩ := hnc u hu
    have hs := timeChange_mem ⟨hs₀.1.le, hs₀1.2.le⟩ hu
    have hv : curveVelocity f (s₀ + (1 - s₀) * u) = (1 - s₀)⁻¹ •
        F.liftDiff D.height Λ (columnPath above H G (s₀ + (1 - s₀) * u))
          (deriv (columnPath above (fun u => H (s₀ + (1 - s₀) * u))
            fun u => G (s₀ + (1 - s₀) * u)) u) := by
      rw [show deriv (columnPath above (fun u => H (s₀ + (1 - s₀) * u))
          fun u => G (s₀ + (1 - s₀) * u)) u =
          (1 - s₀) • deriv (columnPath above H G) (s₀ + (1 - s₀) * u) from
        ((hasDerivAt_columnPath hP.contDiff_height hP.contDiff_profile
          _).differentiableAt.hasDerivAt.scomp u
            ((((hasDerivAt_id u).const_mul (1 - s₀)).const_add s₀).congr_deriv (mul_one _))).deriv,
        map_smul, smul_smul, inv_mul_cancel₀ h10.ne', one_smul]
      exact hP.velocity _ hs
    refine ⟨hP.eq _ hs, ⟨(1 - s₀)⁻¹, inv_pos.2 h10, hv⟩, β⁻¹, inv_pos.2 hβ,
      -(β⁻¹ * γ) * (1 - s₀)⁻¹, ?_⟩
    show ν (s₀ + (1 - s₀) * u) = β⁻¹ • F.liftDiff D.height Λ
      (columnPath above H G (s₀ + (1 - s₀) * u)) (n u) + _ • F.liftDiff D.height Λ
      (columnPath above H G (s₀ + (1 - s₀) * u)) _
    rw [e, hv, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
    module

end BulkFrame

end DefectTQFT.FRS

end
