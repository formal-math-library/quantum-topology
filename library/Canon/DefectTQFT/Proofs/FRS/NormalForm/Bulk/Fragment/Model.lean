/-
The model of the fragments with one exit at all bulk insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.Redrawing
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.StandardColumn
import Canon.DefectTQFT.Proofs.FRS.Transport.Differential
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelShape

/-!
# The model fragments

In disjoint frames at the bulk insertions a network is drawn which shows in each the fragment with
one exit, the middle line coming from below along a given bend and the ribbon which replaces the
line above the field going on upwards, and the two standard vertical ribbons.

## Main definitions

* `DefectTQFT.FRS.BulkFrame.fragmentPart`: the planar part in one frame.
* `DefectTQFT.FRS.fragmentModel`: the model.

## Main results

* `DefectTQFT.FRS.fragmentModel_strand`, `DefectTQFT.FRS.fragmentModel_plaque`: its ribbons and
  squares.
-/

open CategoryTheory Set
open RibbonGraphB (unitSquare level outward)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

/-- The level of the model ribbon at a parameter. -/
def ExitRibbon.modelLevel (r : ExitRibbon) (s : ℝ) : ℝ :=
  r.modelSpan.1 + s * (r.modelSpan.2 - r.modelSpan.1)

theorem ExitRibbon.modelLevel_level (r : ExitRibbon) (e : Bool) :
    r.modelLevel (level e) = bif e then r.modelSpan.2 else r.modelSpan.1 := by
  cases e <;> simp [modelLevel, level]

theorem ExitRibbon.modelLevel_mem (r : ExitRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    r.modelLevel s ∈ Icc r.modelSpan.1 r.modelSpan.2 := by
  have := r.modelSpan_lt
  exact ⟨by simp only [modelLevel]; nlinarith [hs.1], by simp only [modelLevel]; nlinarith [hs.2]⟩

/-- The curve of a model ribbon in the plane of a frame. -/
def ExitRibbon.modelCurve (a : ℝ → ℝ) (r : ExitRibbon) (s : ℝ) : ℝ × ℝ :=
  (r.modelPlace a (r.modelLevel s), r.modelLevel s)

/-- The square of a rectangle in the plane of a frame. -/
def ExitCoupon.modelSquare (c : ExitCoupon) (q : ℝ × ℝ) : ℝ × ℝ :=
  (c.rect.1.1 + q.1 * (c.rect.1.2 - c.rect.1.1), c.rect.2.1 + q.2 * (c.rect.2.2 - c.rect.2.1))

theorem ExitCoupon.contDiff_modelSquare (c : ExitCoupon) : ContDiff ℝ ∞ c.modelSquare :=
  (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
    (contDiff_const.add (contDiff_snd.mul contDiff_const))

theorem ExitCoupon.modelSquare_mem (c : ExitCoupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    c.modelSquare q ∈ Icc c.rect.1.1 c.rect.1.2 ×ˢ Icc c.rect.2.1 c.rect.2.2 := by
  obtain ⟨-, h1, -, h2⟩ := c.rect_bounds
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [modelSquare] <;>
    nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

theorem ExitCoupon.modelSquare_injective (c : ExitCoupon) :
    Function.Injective c.modelSquare := fun q q' h => by
  obtain ⟨-, h1, -, h2⟩ := c.rect_bounds
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  exact Prod.ext (mul_right_cancel₀ (by linarith) (add_left_cancel e1))
    (mul_right_cancel₀ (by linarith) (add_left_cancel e2))

theorem ExitCoupon.modelSquare_mem_frameRect (c : ExitCoupon) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : c.modelSquare q ∈ frameRect := by
  obtain ⟨hx, hy⟩ := c.modelSquare_mem hq
  have := chartEps_le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases c <;> simp only [rect, mem_Icc] at hx hy <;>
    linarith [hx.1, hx.2, hy.1, hy.2, chartEps_pos]

/-- The legs at a base of a rectangle. -/
def ExitCoupon.modelLegs (c : ExitCoupon) (top : Bool) : List ExitRibbon :=
  bif top then c.above else c.below

variable {a : ℝ → ℝ} (ha : IsBend a)

include ha in
theorem ExitRibbon.contDiff_modelCurve (r : ExitRibbon) : ContDiff ℝ ∞ (r.modelCurve a) := by
  have h : ContDiff ℝ ∞ r.modelLevel := contDiff_const.add (contDiff_id.mul contDiff_const)
  exact ((r.contDiff_modelPlace ha).comp h).prodMk h

include ha in
theorem ExitRibbon.modelCurve_mem_frameRect (r : ExitRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    r.modelCurve a s ∈ frameRect := by
  have hy := r.modelLevel_mem hs
  obtain ⟨hx1, hx2⟩ := r.modelPlace_mem ha hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show -10 ≤ r.modelPlace a _
    linarith
  · show r.modelPlace a _ ≤ 12
    linarith
  all_goals
    show _ ≤ _
    cases r <;> simp only [ExitRibbon.modelSpan, ExitRibbon.levels, mem_Icc] at hy <;>
      simp only [ExitRibbon.modelCurve] <;>
      linarith [hy.1, hy.2, chartEps_pos, chartEps_le]

include ha in
theorem ExitRibbon.hasDerivAt_modelCurve (r : ExitRibbon) (s : ℝ) :
    HasDerivAt (r.modelCurve a)
      ((r.modelSpan.2 - r.modelSpan.1) • (deriv (r.modelPlace a) (r.modelLevel s), 1)) s := by
  have h : HasDerivAt r.modelLevel (r.modelSpan.2 - r.modelSpan.1) s :=
    (((hasDerivAt_id' s).mul_const _).const_add _).congr_deriv (one_mul _)
  exact ((((r.contDiff_modelPlace ha).differentiable (by simp) _).hasDerivAt.comp s h).prodMk
    h).congr_deriv (Prod.ext (mul_comm _ _) (mul_one _).symm)

namespace BulkFrame

variable (F : BulkFrame X b)

omit [RightRigidCategory C] in
/-- The velocity of a curve in the plane of a frame. -/
theorem mfderivWithin_curve {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hγ : HasDerivAt γ γ' s) (hm : γ s ∈ F.dom) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => F (γ s)) (Icc 0 1) s (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = F.diff (γ s) γ' := by
  have h1 := ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hm)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt (s := Icc (0 : ℝ) 1) s
      hγ.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  refine (congrArg (fun L => L (1 : ℝ)) (h1.mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt)).trans ?_
  show F.diff (γ s) (ContinuousLinearMap.toSpanSingleton ℝ γ' (1 : ℝ)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

omit [RightRigidCategory C] in
/-- The derivative of a square in the plane of a frame. -/
theorem squareDeriv_modelSquare (c : ExitCoupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    squareDeriv (fun q => F (c.modelSquare q)) q v = F.diff (c.modelSquare q)
      (v.1 * (c.rect.1.2 - c.rect.1.1), v.2 * (c.rect.2.2 - c.rect.2.1)) := by
  have hd : HasFDerivAt c.modelSquare
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (c.rect.1.2 - c.rect.1.1)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c.rect.2.2 - c.rect.2.1))) q :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (c.rect.1.2 - c.rect.1.1)).hasFDerivAt.const_add
      c.rect.1.1).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c.rect.2.2 - c.rect.2.1)).hasFDerivAt.const_add
      c.rect.2.1)
  have h1 := ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds (F.rect_subset
    (c.modelSquare_mem_frameRect hq)))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt (s := unitSquare) q
      hd.hasMFDerivAt.hasMFDerivWithinAt
  exact congrArg (fun L => L v) (h1.mfderivWithin (((uniqueDiffOn_Icc zero_lt_one).prod
    (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt)

/-- The kind of a rectangle of the fragment. -/
def fragmentKind (b : X.Bulk) : ExitCoupon → CouponKind X
  | .pair => .pair b
  | .stub => .vertex
  | .stubEdge => .edge
  | .field => .bulkField b
  | .fan => .vertex
  | .leftEdge => .edge
  | .rightEdge => .edge

include ha in
omit [RightRigidCategory C] in
theorem exists_isAttachedAt_model (c : ExitCoupon) (top : Bool) {r : ExitRibbon}
    (hr : r ∈ c.modelLegs top) :
    ∃ x ∈ Ioo (0 : ℝ) 1, x = ((r.place (bif top then c.rect.2.2 else c.rect.2.1)) - c.rect.1.1) /
        (c.rect.1.2 - c.rect.1.1) ∧
      IsAttachedAt (fun s => (F (r.modelCurve a s), (0 : ℝ))) (fun _ => (0, 1))
        (fun q => F (c.modelSquare q)) (!top) top x := by
  obtain ⟨-, hw, -, hh⟩ := c.rect_bounds
  obtain ⟨hlev, hplace, hin⟩ : r.modelLevel (level (!top)) = (bif top then c.rect.2.2 else
      c.rect.2.1) ∧ r.modelPlace a (r.modelLevel (level (!top))) =
        r.place (bif top then c.rect.2.2 else c.rect.2.1) ∧
      r.place (bif top then c.rect.2.2 else c.rect.2.1) ∈ Ioo c.rect.1.1 c.rect.1.2 := by
    cases top
    · obtain ⟨h1, -, -, h4⟩ := c.finish_below r hr
      have hne : r ≠ .out := by
        rintro rfl
        cases c <;> simp [ExitCoupon.modelLegs, ExitCoupon.below] at hr
      have e : r.modelLevel (level (!false)) = c.rect.2.1 := by
        rw [r.modelLevel_level, ← h1]
        exact ExitRibbon.modelSpan_snd hne
      refine ⟨e, ?_, h4⟩
      rw [e, ← h1]
      exact ExitRibbon.modelPlace_snd ha hne
    · obtain ⟨h1, -, -, h4⟩ := c.start_above r hr
      have e : r.modelLevel (level (!true)) = c.rect.2.2 := by
        rw [r.modelLevel_level, ← h1]
        cases c <;> simp [ExitCoupon.modelLegs, ExitCoupon.above] at hr <;>
          rcases hr with rfl | rfl | rfl <;> rfl
      refine ⟨e, ?_, h4⟩
      rw [e]
      cases c <;> simp [ExitCoupon.modelLegs, ExitCoupon.above] at hr <;>
        rcases hr with rfl | rfl | rfl <;> rfl
  set y := bif top then c.rect.2.2 else c.rect.2.1
  have hx : (r.place y - c.rect.1.1) / (c.rect.1.2 - c.rect.1.1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hin.1]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [hin.2])⟩
  set x := (r.place y - c.rect.1.1) / (c.rect.1.2 - c.rect.1.1) with hxdef
  have hq : (x, level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  have hsq : c.modelSquare (x, level top) = r.modelCurve a (level (!top)) := by
    refine Prod.ext ?_ ?_
    · show c.rect.1.1 + x * _ = r.modelPlace a _
      rw [hplace, hxdef, div_mul_cancel₀ _ (by linarith : c.rect.1.2 - c.rect.1.1 ≠ 0)]
      ring
    · show c.rect.2.1 + level top * _ = r.modelLevel _
      rw [hlev]
      cases top <;> simp [y, level]
  have hs : level (!top) ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
  set L := r.modelSpan.2 - r.modelSpan.1
  have hL : 0 < L := sub_pos.2 r.modelSpan_lt
  set p := deriv (r.modelPlace a) (r.modelLevel (level (!top)))
  refine ⟨x, hx, rfl, by simp only [hsq], ⟨outward top * L * p / (c.rect.1.2 - c.rect.1.1),
    L / (c.rect.2.2 - c.rect.2.1), div_pos hL (by linarith), ?_⟩, rfl⟩
  have hd := r.hasDerivAt_modelCurve ha (level (!top))
  have hm := F.rect_subset (r.modelCurve_mem_frameRect ha hs)
  have hdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => F (r.modelCurve a s)) (Icc 0 1)
      (level (!top)) :=
    (((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hm)).mdifferentiableAt (by simp)).comp _
      hd.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
  rw [curveVelocity_slice hs hdiff, F.squareDeriv_modelSquare c hq, F.squareDeriv_modelSquare c hq,
    hsq]
  erw [F.mfderivWithin_curve hs hd hm]
  refine Prod.ext ?_ (smul_zero _)
  show -outward (!top) • F.diff _ _ = _
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add]
  congr 1
  have : c.rect.1.2 - c.rect.1.1 ≠ 0 := by linarith
  have : c.rect.2.2 - c.rect.2.1 ≠ 0 := by linarith
  cases top <;> refine Prod.ext ?_ ?_ <;> simp [outward, L, p] <;> field_simp <;> ring

/-- The fragment with one exit in the frame, in the slice. -/
def fragmentPart : LocalPart X 0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) where
  Coupon := ExitCoupon
  Inner := ExitRibbon
  colour := (exitSketch A (X.bulkField b)).colour
  kind := fragmentKind b
  plaque c q := F (c.modelSquare q)
  core r s := F (r.modelCurve a s)
  legs c top := (c.modelLegs top).map Sum.inl
  morph c := Arrow.mk ((exitSketch A (X.bulkField b)).morph c)
  morph_left c := by cases c <;> rfl
  morph_right c := by cases c <;> rfl
  plaque_smooth c := F.contMDiffOn.comp c.contDiff_modelSquare.contMDiff.contMDiffOn
    fun q hq => F.rect_subset (c.modelSquare_mem_frameRect hq)
  plaque_interior c q hq := F.mapsTo_interior (F.rect_subset (c.modelSquare_mem_frameRect hq))
  plaque_positive c q hq := by
    obtain ⟨-, hw, -, hh⟩ := c.rect_bounds
    rw [F.squareDeriv_modelSquare c hq, F.squareDeriv_modelSquare c hq]
    have e1 : ∀ w h : ℝ, F.diff (c.modelSquare q) (w * 1, h * 0) =
        w • F.diff (c.modelSquare q) (1, 0) := fun w h => by rw [← map_smul]; simp
    have e2 : ∀ w h : ℝ, F.diff (c.modelSquare q) (w * 0, h * 1) =
        h • F.diff (c.modelSquare q) (0, 1) := fun w h => by rw [← map_smul]; simp
    simp only [mul_comm _ (c.rect.1.2 - c.rect.1.1), mul_comm _ (c.rect.2.2 - c.rect.2.1), e1, e2]
    exact (isPositivePair_smul_iff (sub_pos.2 hw) (sub_pos.2 hh)).2
      (F.positive _ (F.rect_subset (c.modelSquare_mem_frameRect hq)))
  plaque_injective c c' q hq q' hq' h := by
    have e := F.injOn (F.rect_subset (c.modelSquare_mem_frameRect hq))
      (F.rect_subset (c'.modelSquare_mem_frameRect hq')) h
    obtain rfl : c = c' := by
      by_contra hne
      obtain ⟨hx, hy⟩ := c.modelSquare_mem hq
      obtain ⟨hx', hy'⟩ := c'.modelSquare_mem hq'
      rw [e] at hx hy
      rcases ExitCoupon.rect_disjoint hne with h | h | h | h <;>
        linarith [hx.1, hx.2, hy.1, hy.2, hx'.1, hx'.2, hy'.1, hy'.2]
    exact ⟨rfl, c.modelSquare_injective e⟩
  core_smooth r := F.contMDiffOn.comp (r.contDiff_modelCurve ha).contMDiff.contMDiffOn
    fun s hs => F.rect_subset (r.modelCurve_mem_frameRect ha hs)
  core_regular r s hs h := by
    have hm := F.rect_subset (r.modelCurve_mem_frameRect ha hs)
    have h' := (F.mfderivWithin_curve hs (r.hasDerivAt_modelCurve ha s) hm).symm.trans h
    have := congrArg Prod.snd ((F.bijective_diff hm).1 (h'.trans (_root_.map_zero (F.diff _)).symm))
    simp at this
    linarith [r.modelSpan_lt]
  core_injective r r' s hs s' hs' h := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (F.injOn (F.rect_subset (r.modelCurve_mem_frameRect ha hs))
      (F.rect_subset (r'.modelCurve_mem_frameRect ha hs')) h)
    rw [← e2] at e1
    obtain rfl := ExitRibbon.modelPlace_apart ha r r' (r.modelLevel_mem hs)
      (e2 ▸ r'.modelLevel_mem hs') e1
    exact ⟨rfl, mul_right_cancel₀ (sub_pos.2 r.modelSpan_lt).ne' (add_left_cancel e2)⟩
  core_plaque r c s hs q hq h := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (F.injOn (F.rect_subset (r.modelCurve_mem_frameRect ha hs))
      (F.rect_subset (c.modelSquare_mem_frameRect hq)) h)
    obtain ⟨hx, hy⟩ := c.modelSquare_mem hq
    obtain ⟨-, -, -, hh⟩ := c.rect_bounds
    have hL := r.modelSpan_lt
    change r.modelLevel s = (c.modelSquare q).2 at e2
    change r.modelPlace a _ = (c.modelSquare q).1 at e1
    rcases ExitRibbon.modelPlace_avoid ha r c (r.modelLevel_mem hs) (e2 ▸ hy) (e1 ▸ hx)
      with ⟨hm, he⟩ | ⟨hm, he⟩
    · obtain ⟨h1, -⟩ := c.finish_below r hm
      have hne : r ≠ .out := by
        rintro rfl
        cases c <;> simp [ExitCoupon.below] at hm
      refine ⟨false, List.mem_map_of_mem hm, ?_, ?_⟩
      · simp only [ExitRibbon.modelLevel] at he
        show s = 1
        nlinarith
      · rw [he, ExitRibbon.modelSpan_snd hne, h1] at e2
        simp only [ExitCoupon.modelSquare] at e2
        show q.2 = 0
        nlinarith
    · obtain ⟨h1, -⟩ := c.start_above r hm
      refine ⟨true, List.mem_map_of_mem hm, ?_, ?_⟩
      · simp only [ExitRibbon.modelLevel] at he
        show s = 0
        nlinarith
      · have e : r.modelSpan.1 = r.levels.1 := by
          cases c <;> simp [ExitCoupon.above] at hm <;> rcases hm with rfl | rfl | rfl <;> rfl
        rw [he, e, h1] at e2
        simp only [ExitCoupon.modelSquare] at e2
        show q.2 = 1
        nlinarith
  core_slot _ j := Fin.elim0 j
  legs_nodup c top := by cases c <;> cases top <;> simp [ExitCoupon.modelLegs, ExitCoupon.below,
    ExitCoupon.above]
  legs_unique c c' top x hx hx' := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r', hr', e⟩ := List.mem_map.1 hx'
    obtain rfl : r' = r := Sum.inl.inj e
    cases c <;> cases c' <;> cases top <;>
      simp [ExitCoupon.modelLegs, ExitCoupon.below, ExitCoupon.above] at hr hr' ⊢ <;>
      aesop
  legs_out _ _ j := Fin.elim0 j
  slot_leg j := Fin.elim0 j
  legs_attached c top := by
    refine ⟨(c.modelLegs top).map fun r =>
      ((r.place (bif top then c.rect.2.2 else c.rect.2.1)) - c.rect.1.1) /
        (c.rect.1.2 - c.rect.1.1), ?_, ?_, ?_⟩
    · obtain ⟨-, hw, -, -⟩ := c.rect_bounds
      refine List.Pairwise.sortedLT ?_
      rw [List.pairwise_map]
      have hp : (c.modelLegs top).Pairwise fun r r' =>
          framePlace (r.place (bif top then c.rect.2.2 else c.rect.2.1)) <
            framePlace (r'.place (bif top then c.rect.2.2 else c.rect.2.1)) := by
        cases top
        · exact (exitSketch A (X.bulkField b)).below_sorted c
        · exact (exitSketch A (X.bulkField b)).above_sorted c
      refine hp.imp fun hlt => ?_
      exact (div_lt_div_iff_of_pos_right (sub_pos.2 hw)).2 (by linarith [framePlace_lt.1 hlt])
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      obtain ⟨x, hx, rfl, -⟩ := F.exists_isAttachedAt_model ha c top hr
      exact hx
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro r hr
      obtain ⟨x, -, rfl, h⟩ := F.exists_isAttachedAt_model ha c top hr
      exact h

omit [RightRigidCategory C] in
theorem fragmentPart_image_subset : (F.fragmentPart ha).image ⊆ F '' frameRect := by
  rintro x (hx | hx) <;> obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
  · exact mem_image_of_mem F (ExitCoupon.modelSquare_mem_frameRect i hy)
  · exact mem_image_of_mem F (ExitRibbon.modelCurve_mem_frameRect ha i hy)

end BulkFrame

variable {F : ∀ b, BulkFrame X b} {D : Double X} {m κ : X.Bulk → ℝ}

/-- The planar parts in all frames. -/
def fragmentGluing (h₀ : IsColumnData D F m κ) : Gluing X where
  Place := X.Bulk
  size _ := 0
  pt _ j := Fin.elim0 j
  vec _ j := Fin.elim0 j
  out _ j := Fin.elim0 j
  col _ j := Fin.elim0 j
  part b := (F b).fragmentPart ha
  Seg := Empty
  seg σ := σ.elim
  segColour σ := σ.elim
  slot _ j := Fin.elim0 j
  slot_unique _ _ j := Fin.elim0 j
  slot_point _ j := Fin.elim0 j
  slot_velocity _ j := Fin.elim0 j
  slot_colour _ j := Fin.elim0 j
  seg_smooth σ := σ.elim
  seg_regular σ := σ.elim
  seg_injective σ := σ.elim
  apart b b' hne := (h₀.disjoint b b' hne).mono
    (((F b).fragmentPart_image_subset ha).trans (image_mono (F b).rect_subset))
    (((F b').fragmentPart_image_subset ha).trans (image_mono (F b').rect_subset))
  seg_part _ σ := σ.elim

/-- The side of the vertical ribbons of the fragment. -/
def ExitRibbon.side : ExitRibbon → Option Bool
  | .left => some true
  | .right => some false
  | _ => none

theorem ExitRibbon.side_none_iff {r : ExitRibbon} :
    r.side = none ↔ r ≠ .left ∧ r ≠ .right := by
  cases r <;> simp [ExitRibbon.side]

theorem ExitRibbon.modelPlace_side {r : ExitRibbon} {above : Bool} (h : r.side = some above) :
    r.modelPlace a = (fun y => columnSlot above * y) ∧ r.modelSpan = (1 - chartEps, 1) := by
  cases r <;> simp only [ExitRibbon.side, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    exact ⟨rfl, rfl⟩

namespace BulkFrame

variable {b : X.Bulk}

/-- A ribbon of the model in one frame: the vertical ones are the standard columns. -/
def fragmentStrand (F : BulkFrame X b) (R m : ℝ) (a : ℝ → ℝ) (r : ExitRibbon) :
    ℝ → X.carrier × ℝ :=
  match r.side with
  | some above => F.columnStrand R m above
  | none => fun s => (F (r.modelCurve a s), 0)

/-- Its framing. -/
def fragmentFraming (F : BulkFrame X b) (κ : ℝ) (r : ExitRibbon) :
    ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
  match r.side with
  | some above => F.columnFraming κ above
  | none => fun _ => (0, 1)

end BulkFrame

variable (h₀ : IsColumnData D F m κ)

/-- The ribbon of the model with a given name in a given frame. -/
def fragmentRibbon (b : X.Bulk) (r : ExitRibbon) :
    Fin (fragmentGluing ha h₀).network.graph.ribbons :=
  (fragmentGluing ha h₀).ribbonEquiv (Sum.inl ⟨b, r⟩)

/-- The coupon of the model with a given name in a given frame. -/
def fragmentCoupon (b : X.Bulk) (c : ExitCoupon) :
    Fin (fragmentGluing ha h₀).network.graph.coupons :=
  (fragmentGluing ha h₀).couponEquiv ⟨b, c⟩

/-- The frame and name of a ribbon of the model. -/
def fragmentName (ρ : Fin (fragmentGluing ha h₀).network.graph.ribbons) :
    X.Bulk × ExitRibbon :=
  Sum.elim (fun p => (p.1, p.2)) (fun σ => σ.elim) ((fragmentGluing ha h₀).ribbonEquiv.symm ρ)

theorem fragmentName_ribbon (b : X.Bulk) (r : ExitRibbon) :
    fragmentName ha h₀ (fragmentRibbon ha h₀ b r) = (b, r) := by
  unfold fragmentName fragmentRibbon
  erw [Equiv.symm_apply_apply]
  rfl

theorem exists_fragmentRibbon (ρ : Fin (fragmentGluing ha h₀).network.graph.ribbons) :
    ∃ b r, fragmentRibbon ha h₀ b r = ρ := by
  obtain ⟨x, hx⟩ := (fragmentGluing ha h₀).ribbonEquiv.surjective ρ
  rcases x with ⟨b, r⟩ | σ
  exacts [⟨b, r, hx⟩, σ.elim]

theorem exists_fragmentCoupon (c : Fin (fragmentGluing ha h₀).network.graph.coupons) :
    ∃ b d, fragmentCoupon ha h₀ b d = c := by
  obtain ⟨⟨b, d⟩, hx⟩ := (fragmentGluing ha h₀).couponEquiv.surjective c
  exact ⟨b, d, hx⟩

theorem fragmentGluing_strand (b : X.Bulk) (r : ExitRibbon) :
    (fragmentGluing ha h₀).network.strand (fragmentRibbon ha h₀ b r) =
      fun s => (F b (r.modelCurve a s), (0 : ℝ)) := by
  funext s
  show ((fragmentGluing ha h₀).core ((fragmentGluing ha h₀).ribbonEquiv.symm _) s, (0 : ℝ)) = _
  unfold fragmentRibbon
  erw [Equiv.symm_apply_apply]
  rfl

theorem fragmentGluing_isLift (b : X.Bulk) {r : ExitRibbon} {above : Bool}
    (h : r.side = some above) :
    (fragmentGluing ha h₀).network.IsLift (fragmentRibbon ha h₀ b r) (columnSide above)
      (F b '' (F b).dom) ((F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above)
      ((F b).columnFraming (κ b) above) where
  free := by
    refine ⟨rfl, fun c top hmem => ?_⟩
    obtain ⟨⟨b', c⟩, rfl⟩ := (fragmentGluing ha h₀).couponEquiv.surjective c
    unfold fragmentRibbon at hmem
    erw [(fragmentGluing ha h₀).graph_legs] at hmem
    obtain ⟨l, hl, he⟩ := List.mem_map.1 hmem
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain rfl : top = true := by simpa using e2
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 (show l ∈ (c.modelLegs true).map Sum.inl from hl)
    have e := Sum.inl.inj ((fragmentGluing ha h₀).ribbonEquiv.injective e1)
    obtain ⟨rfl, hrr⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl : r' = r := eq_of_heq hrr
    cases c <;> simp [ExitCoupon.modelLegs, ExitCoupon.above] at hr' <;>
      rcases hr' with rfl | rfl | rfl <;> simp [ExitRibbon.side] at h
  smooth := (F b).contMDiff_columnStrand _ _ above
  framed := ⟨(F b).contMDiff_columnFraming _ _ _ above, fun _ hs =>
    (F b).independent_columnStrand (h₀.pos b)
      (BulkFrame.bound_le_sqrt D (F b) (h₀.below b)) _ hs⟩
  mem s hs := mem_image_of_mem _ ((F b).columnPoint_mem_dom above hs)
  side s hs := by
    have hpos := columnHeight_pos (h₀.pos b) (BulkFrame.bound_le_sqrt D (F b) (h₀.below b)) hs.2
    show 0 < columnSide above * (columnSide above * columnHeight _ _ s)
    rwa [← mul_assoc, columnSide_mul_self, one_mul]
  injective := (F b).injOn_columnStrand (h₀.pos b)
    (BulkFrame.bound_le_sqrt D (F b) (h₀.below b)) above
  end_eq := by
    obtain ⟨hp, hsp⟩ := ExitRibbon.modelPlace_side (a := a) h
    rw [fragmentGluing_strand, ((F b).columnStrand_end _ _ (κ b) above).1]
    simp [ExitRibbon.modelCurve, ExitRibbon.modelLevel, hp, hsp]
  end_velocity := by
    obtain ⟨hp, hsp⟩ := ExitRibbon.modelPlace_side (a := a) h
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hd := r.hasDerivAt_modelCurve ha 1
    have hm := (F b).rect_subset (r.modelCurve_mem_frameRect ha h1)
    have hcur : r.modelCurve a 1 = (columnSlot above, 1) := by
      simp [ExitRibbon.modelCurve, ExitRibbon.modelLevel, hp, hsp]
    refine ⟨deriv columnProfile 1 / chartEps,
      div_pos (deriv_columnProfile_pos (by norm_num)) chartEps_pos, ?_⟩
    have hdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => F b (r.modelCurve a s))
        (Icc 0 1) 1 :=
      ((((F b).contMDiffOn.contMDiffAt ((F b).isOpen_dom.mem_nhds hm)).mdifferentiableAt
        (by simp)).comp _ hd.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
    rw [fragmentGluing_strand, ((F b).columnStrand_end _ _ (κ b) above).2.2,
      curveVelocity_slice h1 hdiff]
    refine Prod.ext ?_ (smul_zero _).symm
    show _ = _ • _
    erw [(F b).mfderivWithin_curve h1 hd hm]
    rw [hcur, ← map_smul, hp, hsp]
    have hl : deriv (fun y : ℝ => columnSlot above * y) ((r.modelLevel 1)) = columnSlot above := by
      simp
    have := chartEps_pos.ne'
    simp only [hl]
    refine congrArg _ (Prod.ext ?_ ?_) <;> simp <;> field_simp
  end_framing := ((F b).columnStrand_end (Real.sqrt (D.height (X.bulkPt b))) (m b) (κ b) above).2.1

/-- **The model**: at every bulk insertion the fragment with one exit along the bend `a`, and the
standard vertical ribbons. -/
def fragmentModel : Network X :=
  (fragmentGluing ha h₀).network.redrawn (fun _ _ _ => rfl)
    (fun ρ => (F (fragmentName ha h₀ ρ).1).fragmentStrand
      (Real.sqrt (D.height (X.bulkPt (fragmentName ha h₀ ρ).1))) (m (fragmentName ha h₀ ρ).1) a
      (fragmentName ha h₀ ρ).2)
    (fun ρ => (F (fragmentName ha h₀ ρ).1).fragmentFraming (κ (fragmentName ha h₀ ρ).1)
      (fragmentName ha h₀ ρ).2)
    (fun ρ => (fragmentName ha h₀ ρ).2.side.elim 1 columnSide)
    (fun ρ => F (fragmentName ha h₀ ρ).1 '' (F (fragmentName ha h₀ ρ).1).dom)
    {ρ | (fragmentName ha h₀ ρ).2.side ≠ none}
    (fun ρ hρ => by
      obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
      rw [mem_ofPred_eq, fragmentName_ribbon] at hρ
      obtain ⟨above, h⟩ := Option.ne_none_iff_exists'.1 hρ
      rw [fragmentName_ribbon]
      simp only [BulkFrame.fragmentStrand, BulkFrame.fragmentFraming, h, Option.elim_some]
      exact fragmentGluing_isLift ha h₀ b h)
    (fun ρ hρ => by
      obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
      rw [mem_ofPred_eq, fragmentName_ribbon, not_not] at hρ
      rw [fragmentName_ribbon]
      simp only [BulkFrame.fragmentStrand, BulkFrame.fragmentFraming, hρ]
      exact ⟨(fragmentGluing_strand ha h₀ b r).symm,
        isSmoothFraming_slice (((F b).fragmentPart ha).core_smooth r)
          (((F b).fragmentPart ha).core_regular r), fun _ _ => rfl⟩)
    (fun ρ hρ ρ' hρ' hne => by
      obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
      obtain ⟨b', r', rfl⟩ := exists_fragmentRibbon ha h₀ ρ'
      rw [mem_ofPred_eq, fragmentName_ribbon] at hρ hρ'
      rw [fragmentName_ribbon, fragmentName_ribbon]
      by_cases hbb : b = b'
      · subst hbb
        refine Or.inl ?_
        have hrr : r ≠ r' := fun e => hne (by rw [e])
        cases r <;> simp [ExitRibbon.side] at hρ <;>
          cases r' <;> simp [ExitRibbon.side] at hρ' hrr ⊢ <;> norm_num [columnSide]
      · exact Or.inr (h₀.disjoint b b' hbb))

/-- The ribbons of the model. -/
theorem fragmentModel_strand (b : X.Bulk) (r : ExitRibbon) :
    (fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) =
        (F b).fragmentStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) a r ∧
      (fragmentModel ha h₀).framing (fragmentRibbon ha h₀ b r) =
        (F b).fragmentFraming (κ b) r ∧
      (fragmentModel ha h₀).colouring.ribbon (fragmentRibbon ha h₀ b r) =
        (exitSketch A (X.bulkField b)).colour r := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun p : X.Bulk × ExitRibbon => (F p.1).fragmentStrand
      (Real.sqrt (D.height (X.bulkPt p.1))) (m p.1) a p.2) (fragmentName_ribbon ha h₀ b r)
  · exact congrArg (fun p : X.Bulk × ExitRibbon => (F p.1).fragmentFraming (κ p.1) p.2)
      (fragmentName_ribbon ha h₀ b r)
  · exact congrArg (fragmentGluing ha h₀).colour
      ((fragmentGluing ha h₀).ribbonEquiv.symm_apply_apply (Sum.inl ⟨b, r⟩))

/-- The squares, kinds and morphisms of the model. -/
theorem fragmentModel_plaque (b : X.Bulk) (c : ExitCoupon) :
    (fragmentModel ha h₀).plaque (fragmentCoupon ha h₀ b c) =
        (fun q => F b (c.modelSquare q)) ∧
      (fragmentModel ha h₀).kind (fragmentCoupon ha h₀ b c) = BulkFrame.fragmentKind b c := by
  refine ⟨(fragmentGluing ha h₀).plaque_couponEquiv_symm b c, ?_⟩
  show ((fragmentGluing ha h₀).part ((fragmentGluing ha h₀).couponEquiv.symm _).1).kind _ = _
  unfold fragmentCoupon
  erw [Equiv.symm_apply_apply]
  rfl

/-- The legs of the model. -/
theorem fragmentModel_legs (b : X.Bulk) (c : ExitCoupon) (top : Bool) :
    (fragmentModel ha h₀).graph.legs (fragmentCoupon ha h₀ b c) top =
      (c.modelLegs top).map fun r => (fragmentRibbon ha h₀ b r, !top) := by
  refine ((fragmentGluing ha h₀).graph_legs b c top).trans ?_
  show List.map _ ((c.modelLegs top).map Sum.inl) = _
  exact List.map_map

/-- The morphisms of the model. -/
theorem fragmentModel_coupon (b : X.Bulk) (c : ExitCoupon) :
    Arrow.mk ((fragmentModel ha h₀).colouring.coupon (fragmentCoupon ha h₀ b c)) =
      Arrow.mk ((exitSketch A (X.bulkField b)).morph c) := by
  have key : ∀ (f : Arrow C) {Y Z : C} (h : Y = f.left) (h' : f.right = Z),
      Arrow.mk (eqToHom h ≫ f.hom ≫ eqToHom h') = f := by
    rintro f Y Z rfl rfl
    exact (congrArg Arrow.mk (show 𝟙 f.left ≫ f.hom ≫ 𝟙 f.right = f.hom by simp)).trans rfl
  refine (key _ _ _).trans ?_
  exact congrArg (fun x : (fragmentGluing ha h₀).Coupon =>
    ((fragmentGluing ha h₀).part x.1).morph x.2)
      ((fragmentGluing ha h₀).couponEquiv.symm_apply_apply ⟨b, c⟩)

end DefectTQFT.FRS
