/-
A planar piece with one coupon moved linearly towards the standard picture.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponOrder
import Canon.Lemmas.RibbonGraph.HeightProfiles
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# Deforming a coupon piece

The heights and places of a piece with lanes are moved linearly to the standard ones. The ribbons
stay graphs over the heights in the same order, so every stage draws a diagram.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.CouponLanes.IsProfile`: the change of heights.
* `DefectTQFT.FrobeniusNetwork.CouponLanes.deformCurves`: the stages.

## Main results

* `DefectTQFT.FrobeniusNetwork.CouponLanes.isGood_deformCurves`: every stage is good.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {D : Diagram X Y}

namespace CouponLanes

variable (L : CouponLanes D)

/-- An increasing change of heights that keeps both faces and carries the coupon to the standard
interval at constant speed. -/
structure IsProfile (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  deriv_pos : ∀ h, 0 < deriv φ h
  map_zero : φ 0 = 0
  map_one : φ 1 = 1
  map_coupon : ∀ q ∈ Icc (0 : ℝ) 1, φ (L.bot + (L.top - L.bot) * q) = 7 / 12 + q / 12

/-- The lane of a ribbon in the standard picture, over the heights. -/
def lane (e : Fin D.graph.ribbons → ℝ → ℝ) (r : Fin D.graph.ribbons) : ℝ → ℝ :=
  laneTarget (e r) (L.pos r 0) (L.pos r 1)

/-- The stage `u` of the motion to the standard picture. -/
def deformCurves (e : Fin D.graph.ribbons → ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    PlanarCurves D.graph where
  curve r s := ((1 - u) * (D.strand r s).2.1 + u * L.lane e r (φ (ribbonHeight D r s)),
    (1 - u) * ribbonHeight D r s + u * φ (ribbonHeight D r s))
  across _ q := (1 - u) * (L.left + (L.right - L.left) * q.1) + u * (5 / 16 + q.1 / 8)
  low _ := (1 - u) * L.bot + u * (7 / 12)
  high _ := (1 - u) * (L.top - L.bot) + u * (1 / 12)

/-- There is a change of heights. -/
theorem exists_profile : ∃ φ, L.IsProfile φ := by
  have hbt := L.bot_lt_top
  set κ : ℝ := 1 / 12 / (L.top - L.bot) with hκ
  have hκp : 0 < κ := div_pos (by norm_num) (sub_pos.2 hbt)
  have hκt : κ * (L.top - L.bot) = 1 / 12 := div_mul_cancel₀ _ (sub_pos.2 hbt).ne'
  obtain ⟨φ, hc, hd, -, -, hm, -, -, h0, h1⟩ := exists_height_profile
    (b := 7 / 12 - κ * L.bot) hκp L.bot_pos hbt L.top_lt_one (by linarith) (by linarith [hκt])
  refine ⟨φ, hc, hd, h0, h1, fun q hq => ?_⟩
  rw [(hm _ ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩).1]
  linear_combination q * hκt

variable {e : Fin D.graph.ribbons → ℝ → ℝ} {φ : ℝ → ℝ}

/-- A change of heights increases and puts the coupon between `7 / 12` and `2 / 3`. -/
theorem IsProfile.bounds {L : CouponLanes D} (hφ : L.IsProfile φ) :
    StrictMono φ ∧ φ L.bot = 7 / 12 ∧ φ L.top = 2 / 3 := by
  refine ⟨strictMono_of_deriv_pos hφ.deriv_pos, ?_, ?_⟩
  · simpa using hφ.map_coupon 0 (left_mem_Icc.2 zero_le_one)
  · have h := hφ.map_coupon 1 (right_mem_Icc.2 zero_le_one)
    norm_num at h
    exact h

/-- Each stage changes the heights increasingly. -/
theorem IsProfile.strictMono_combo {L : CouponLanes D} (hφ : L.IsProfile φ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMono (fun h => (1 - u) * h + u * φ h) ∧ ∀ h, 0 < (1 - u) + u * deriv φ h := by
  refine ⟨fun x y hxy => combo_lt hu hxy (hφ.bounds.1 hxy), fun h => ?_⟩
  rcases hu.1.lt_or_eq with h' | h'
  · nlinarith [mul_pos h' (hφ.deriv_pos h), hu.2]
  · subst h'
    norm_num

/-- The height of the square at each stage is the changed height of the coupon. -/
theorem IsProfile.low_add_high {L : CouponLanes D} (hφ : L.IsProfile φ) (u : ℝ)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    (1 - u) * L.bot + u * (7 / 12) + ((1 - u) * (L.top - L.bot) + u * (1 / 12)) * q =
      (1 - u) * (L.bot + (L.top - L.bot) * q) + u * φ (L.bot + (L.top - L.bot) * q) := by
  rw [hφ.map_coupon q hq]
  ring

/-- The stages have smooth curves. -/
theorem contDiff_deformCurves (he : L.IsTarget e) (hφ : L.IsProfile φ) (u : ℝ)
    (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ ((L.deformCurves e φ u).curve r) := by
  have ht : ContDiff ℝ ∞ (ribbonHeight D r) := (D.strand_contDiff r).snd.snd
  have hF : ContDiff ℝ ∞ (L.lane e r) := contDiff_laneTarget (he.contDiff r) _ _
  exact ((contDiff_const.mul (D.strand_contDiff r).snd.fst).add
    (contDiff_const.mul (hF.comp (hφ.contDiff.comp ht)))).prodMk
    ((contDiff_const.mul ht).add (contDiff_const.mul (hφ.contDiff.comp ht)))

/-- The vertical velocity along a stage. -/
theorem deriv_deformCurves_snd (he : L.IsTarget e) (hφ : L.IsProfile φ) (u : ℝ)
    (r : Fin D.graph.ribbons) (s : ℝ) :
    (deriv ((L.deformCurves e φ u).curve r) s).2 =
      ((1 - u) + u * deriv φ (ribbonHeight D r s)) * (deriv (D.strand r) s).2.2 := by
  have h1 := hasDerivAt_ribbonHeight (D := D) r s
  have h2 := ((hφ.contDiff.differentiable (by simp)) (ribbonHeight D r s)).hasDerivAt.comp s h1
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (((L.contDiff_deformCurves he hφ u r).differentiable (by simp)) s).hasDerivAt).unique
      (((h1.const_mul (1 - u)).add (h2.const_mul u)).congr_deriv (by ring))

/-- The place of a ribbon over its height. -/
theorem strand_snd_fst (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (D.strand r s).2.1 = L.pos r (ribbonHeight D r s) :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (L.strand_eq r s hs)

/-- Near the faces a standard lane is at the point of the face. -/
theorem lane_near_face (he : L.IsTarget e) (r : Fin D.graph.ribbons) {k : ℝ} :
    (k ≤ 1 / 6 → L.lane e r k = L.pos r 0) ∧ (11 / 12 ≤ k → L.lane e r k = L.pos r 1) := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rw [lane, laneTarget_of_le (he.const_low _) _ _ (by linarith), slidePath,
      smoothStep_of_le (by norm_num) (show 2 * k ≤ 1 / 3 by linarith)]
    ring
  · rw [lane, laneTarget_of_ge (he.const_high _) _ _ (by linarith), slidePath,
      smoothStep_of_ge (by norm_num) (show 2 / 3 ≤ 4 * k - 3 by linarith)]
    ring

/-- A standard lane stays in the open interval. -/
theorem lane_mem (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) (he : L.IsTarget e)
    (hφ : L.IsProfile φ) (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    L.lane e r (φ (ribbonHeight D r s)) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hm, h1, h2⟩ := hφ.bounds
  refine laneTarget_mem (he.const_low r) (he.const_high r) (he.mem r) (fun h => ?_) fun h => ?_
  · have h' : ribbonHeight D r s < L.bot := hm.lt_iff_lt.1 (by linarith)
    simpa [level] using L.pos_mem_of_face hD hX hY (top := false) (L.mem_face_of_notMem.1
      fun hr => by linarith [(L.height_mem hmono r hs).2.2 hr, L.bot_lt_top])
  · have h' : L.top < ribbonHeight D r s := hm.lt_iff_lt.1 (by linarith)
    simpa [level] using L.pos_mem_of_face hD hX hY (top := true) (L.mem_face_of_notMem.2
      fun hr => by linarith [(L.height_mem hmono r hs).2.1 hr, L.bot_lt_top])

/-- The curves of a stage do not meet. -/
theorem injective_deformCurves
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) (he : L.IsTarget e)
    (hφ : L.IsProfile φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (r r' : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1)
    (heq : (L.deformCurves e φ u).curve r s = (L.deformCurves e φ u).curve r' s') :
    r = r' ∧ s = s' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj heq
  have eh : ribbonHeight D r s = ribbonHeight D r' s' := (hφ.strictMono_combo hu).1.injective e2
  by_cases hrr : r = r'
  · subst hrr
    exact ⟨rfl, injOn_ribbonHeight hmono r hs hs' eh⟩
  exfalso
  obtain ⟨hm, hb', ht'⟩ := hφ.bounds
  rw [L.strand_snd_fst r hs, L.strand_snd_fst r' hs', ← eh] at e1
  have hb : r ∈ L.below ∨ r' ∈ L.below → ribbonHeight D r s ≤ L.bot := by
    rintro (h | h)
    · exact (L.height_mem hmono r hs).2.1 h
    · exact eh ▸ (L.height_mem hmono r' hs').2.1 h
  have ha : r ∈ L.above ∨ r' ∈ L.above → L.top ≤ ribbonHeight D r s := by
    rintro (h | h)
    · exact (L.height_mem hmono r hs).2.2 h
    · exact eh ▸ (L.height_mem hmono r' hs').2.2 h
  have hlo : φ (ribbonHeight D r s) < 1 / 2 → ribbonHeight D r s < L.bot := fun h =>
    hm.lt_iff_lt.1 (by linarith)
  have hhi : 3 / 4 < φ (ribbonHeight D r s) → L.top < ribbonHeight D r s := fun h =>
    hm.lt_iff_lt.1 (by linarith)
  rcases L.lanes_order he hrr (L.height_mem hmono r hs).1 hb ha with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact (combo_lt hu h1 (laneTarget_lt (he.const_low r) (he.const_low r') (he.const_high r)
      (he.const_high r') h2 (fun h => h3 (hlo h)) fun h => h4 (hhi h))).ne e1
  · exact (combo_lt hu h1 (laneTarget_lt (he.const_low r') (he.const_low r) (he.const_high r')
      (he.const_high r) h2 (fun h => h3 (hlo h)) fun h => h4 (hhi h))).ne e1.symm

/-- The curves of a stage meet its square only where legs are attached. -/
theorem avoids_deformCurves
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) (he : L.IsTarget e)
    (hφ : L.IsProfile φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (r : Fin D.graph.ribbons)
    (c : Fin D.graph.coupons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (heq : (L.deformCurves e φ u).curve r s = (L.deformCurves e φ u).square c q) :
    ∃ b top, (r, b) ∈ D.graph.legs c top ∧ s = level b ∧ q.2 = level top := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  obtain ⟨e1, e2⟩ := Prod.mk.inj heq
  have hbt := L.bot_lt_top
  have hlr := L.left_lt_right
  obtain ⟨hm, hb', ht'⟩ := hφ.bounds
  have eh : ribbonHeight D r s = L.bot + (L.top - L.bot) * q.2 :=
    (hφ.strictMono_combo hu).1.injective (e2.trans (hφ.low_add_high u ⟨h3, h4⟩))
  have hh : ribbonHeight D r s ∈ Icc L.bot L.top := eh ▸ ⟨by nlinarith, by nlinarith⟩
  have hk : φ (ribbonHeight D r s) ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
    have a1 := hm.monotone hh.1
    have a2 := hm.monotone hh.2
    constructor <;> linarith
  rw [L.strand_snd_fst r hs, lane, laneTarget_of_mem _ _ _ hk] at e1
  have hall := L.mem_all r
  simp only [List.mem_append] at hall
  rcases hall with ((h | h) | h) | h
  · exfalso
    exact (combo_lt hu ((L.mid_left r h _ hh).trans_le
      (by nlinarith : L.left ≤ L.left + (L.right - L.left) * q.1))
      ((he.mid_left r h _).trans_le (by linarith : (5 : ℝ) / 16 ≤ 5 / 16 + q.1 / 8))).ne e1
  · have es : ribbonHeight D r s = L.bot :=
      le_antisymm ((L.height_mem hmono r hs).2.1 h) hh.1
    refine ⟨true, false, ?_,
      injOn_ribbonHeight hmono r hs (right_mem_Icc.2 zero_le_one) (es.trans ?_), ?_⟩
    · rw [L.unique c, L.legs_false]
      exact List.mem_map_of_mem h
    · exact (L.below_ends r h).2.symm
    · simp only [level, Bool.false_eq_true, if_false]
      nlinarith
  · exfalso
    exact (combo_lt hu ((by nlinarith : L.left + (L.right - L.left) * q.1 ≤ L.right).trans_lt
      (L.mid_right r h _ hh))
      ((by linarith : (5 : ℝ) / 16 + q.1 / 8 ≤ 7 / 16).trans_lt (he.mid_right r h _))).ne' e1
  · have es : ribbonHeight D r s = L.top :=
      le_antisymm hh.2 ((L.height_mem hmono r hs).2.2 h)
    refine ⟨false, true, ?_,
      injOn_ribbonHeight hmono r hs (left_mem_Icc.2 zero_le_one) (es.trans ?_), ?_⟩
    · rw [L.unique c, L.legs_true]
      exact List.mem_map_of_mem h
    · exact (L.above_ends r h).1.symm
    · simp only [level, if_true]
      nlinarith

/-- The legs of a stage are attached in their order. -/
theorem attached_deformCurves
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) (he : L.IsTarget e)
    (hφ : L.IsProfile φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (c : Fin D.graph.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => (L.deformCurves e φ u).curve b.1 (level b.2) =
        (L.deformCurves e φ u).square c (x, level top) ∧
        0 < outward top *
          (-outward b.2 * (deriv ((L.deformCurves e φ u).curve b.1) (level b.2)).2))
        (D.graph.legs c top) xs := by
  obtain rfl := L.unique c
  obtain ⟨-, hb', ht'⟩ := hφ.bounds
  have hlev : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  obtain ⟨ls, z, k, hl, hz, hp, hp', hend⟩ : ∃ (ls : List (Fin D.graph.ribbons)) (z k : ℝ),
      D.graph.legs L.coupon top = ls.map (fun r => (r, !top)) ∧
      (z = (if top then L.top else L.bot) ∧ φ z = (if top then 2 / 3 else 7 / 12) ∧
        k = 4 * φ z - 2) ∧
      (ls.Pairwise (fun r r' => L.pos r z < L.pos r' z) ∧
        ∀ r ∈ ls, L.pos r z ∈ Ioo L.left L.right) ∧
      (ls.Pairwise (fun r r' => e r k < e r' k) ∧
        ∀ r ∈ ls, e r k ∈ Ioo (5 / 16 : ℝ) (7 / 16)) ∧
      ∀ r ∈ ls, ribbonHeight D r (level !top) = z ∧
        0 < (deriv (D.strand r) (level !top)).2.2 := by
    cases top
    · refine ⟨L.below, L.bot, 1 / 3, L.legs_false, ⟨rfl, hb', by rw [hb']; norm_num⟩,
        ⟨(List.pairwise_append.1 (List.pairwise_append.1
          (L.low_order L.bot (right_mem_Icc.2 L.bot_pos.le))).1).2.1, L.below_mem⟩,
        ⟨(List.pairwise_append.1 (List.pairwise_append.1
          (he.face_order false (1 / 3))).1).2.1, he.below_mem⟩, fun r hr => ⟨?_, ?_⟩⟩
      · simpa [level] using (L.below_ends r hr).2
      · exact (deriv_ribbonHeight_sign hmono r (hlev _)).1
          (by rw [(L.below_ends r hr).1, (L.below_ends r hr).2]; exact L.bot_pos)
    · refine ⟨L.above, L.top, 2 / 3, L.legs_true, ⟨rfl, ht', by rw [ht']; norm_num⟩,
        ⟨(List.pairwise_append.1 (List.pairwise_append.1
          (L.high_order L.top (left_mem_Icc.2 L.top_lt_one.le))).1).2.1, L.above_mem⟩,
        ⟨(List.pairwise_append.1 (List.pairwise_append.1
          (he.face_order true (2 / 3))).1).2.1, he.above_mem⟩, fun r hr => ⟨?_, ?_⟩⟩
      · simpa [level] using (L.above_ends r hr).1
      · exact (deriv_ribbonHeight_sign hmono r (hlev _)).1
          (by rw [(L.above_ends r hr).1, (L.above_ends r hr).2]; exact L.top_lt_one)
  set o : ℝ := (1 - u) * L.left + u * (5 / 16) with ho
  set w : ℝ := (1 - u) * (L.right - L.left) + u * (1 / 8) with hw
  have hw0 : 0 < w := by
    rcases hu.1.lt_or_eq with h | h
    · rw [hw]
      nlinarith [hu.2, L.left_lt_right]
    · subst h
      simp [hw, L.left_lt_right]
  refine ⟨ls.map fun r => ((1 - u) * L.pos r z + u * e r k - o) / w, ?_, ?_, ?_⟩
  · refine List.sortedLT_iff_pairwise.2 (List.pairwise_map.2 ?_)
    refine List.pairwise_iff_forall_sublist.2 fun {a b} hs => ?_
    rw [div_lt_div_iff_of_pos_right hw0]
    have := combo_lt hu (List.pairwise_iff_forall_sublist.1 hp.1 hs)
      (List.pairwise_iff_forall_sublist.1 hp'.1 hs)
    linarith
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    rw [mem_Ioo, lt_div_iff₀ hw0, div_lt_one hw0]
    have h1 := combo_lt hu (hp.2 r hr).1 (hp'.2 r hr).1
    have h2 := combo_lt hu (hp.2 r hr).2 (hp'.2 r hr).2
    constructor <;> linarith
  · rw [hl, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro r hr
    obtain ⟨e3, e4⟩ := hend r hr
    have hk : L.lane e r (φ z) = e r k := by
      rw [lane, laneTarget_of_mem _ _ _ (by
        rw [hz.2.1]; cases top <;> norm_num), hz.2.2]
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · simp only [deformCurves, PlanarCurves.square, L.strand_snd_fst r (hlev _), e3, hk]
      have hx := mul_div_cancel₀ ((1 - u) * L.pos r z + u * e r k - o) hw0.ne'
      linear_combination (norm := (simp only [ho, hw]; ring)) -hx
    · simp only [deformCurves, PlanarCurves.square, e3]
      rw [hz.2.1, hz.1]
      cases top <;> simp [level]
      ring
    · rw [L.deriv_deformCurves_snd he hφ]
      have := mul_pos ((hφ.strictMono_combo hu).2 (ribbonHeight D r (level !top))) e4
      cases top <;> simpa [outward] using this

/-- **Every stage is good.** -/
theorem isGood_deformCurves (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) (he : L.IsTarget e)
    (hφ : L.IsProfile φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (L.deformCurves e φ u).IsGood D.colouring X Y := by
  obtain ⟨hm, hb', ht'⟩ := hφ.bounds
  have hlev : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  have hbt := L.bot_lt_top
  have hlr := L.left_lt_right
  have hφl : ∀ top, φ (level top) = level top := fun top => by
    cases top <;> simp [level, hφ.map_zero, hφ.map_one]
  have hlane : ∀ top r, L.lane e r (level top) = L.pos r (level top) := fun top r => by
    cases top
    · simpa [level] using (L.lane_near_face he r).1 (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    · simpa [level] using (L.lane_near_face he r).2 (show (11 / 12 : ℝ) ≤ 1 by norm_num)
  refine
    { annular := hD.annular
      contDiff := L.contDiff_deformCurves he hφ u
      regular := fun r s hs h0 => ?_
      injective := fun r r' s hs s' hs' h => L.injective_deformCurves hmono he hφ hu r r' hs hs' h
      contDiff_across := fun c => ?_
      across_increases := fun c q _ => ?_
      high_pos := fun _ => ?_
      square_mem := fun c q hq => ?_
      square_injective := fun c c' _ _ _ _ _ => (L.unique c).trans (L.unique c').symm
      avoids := fun r c s hs q hq h => L.avoids_deformCurves hmono he hφ hu r c hs hq h
      attached := L.attached_deformCurves hmono he hφ hu
      mem := fun r s hs hf => ?_
      free := fun b hb => ?_
      covered := fun top a ha => ?_ }
  · have h := L.deriv_deformCurves_snd he hφ u r s
    rw [h0] at h
    exact mul_ne_zero ((hφ.strictMono_combo hu).2 _).ne' (hmono r s hs) h.symm
  · simp only [deformCurves]
    fun_prop
  · have hd : HasFDerivAt ((L.deformCurves e φ u).across c)
        (((1 - u) * (L.right - L.left) + u * (1 / 8)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      have e : (L.deformCurves e φ u).across c = fun q : ℝ × ℝ =>
          ((1 - u) * L.left + u * (5 / 16)) +
            ((1 - u) * (L.right - L.left) + u * (1 / 8)) * q.1 := by
        funext q
        simp only [deformCurves]
        ring
      rw [e]
      exact (hasFDerivAt_fst.const_mul _).const_add _
    rw [hd.fderiv]
    rcases hu.1.lt_or_eq with h | h
    · simp only [FunLike.coe_smul, ContinuousLinearMap.coe_fst',
        Pi.smul_apply, smul_eq_mul, mul_one]
      nlinarith [hu.2]
    · subst h
      simp [hlr]
  · simp only [deformCurves]
    rcases hu.1.lt_or_eq with h | h
    · nlinarith [hu.2]
    · subst h
      linarith
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    have := L.left_pos
    have := L.right_lt_one
    have := L.bot_pos
    have := L.top_lt_one
    refine ⟨combo_mem hu ⟨by nlinarith, by nlinarith⟩ ⟨by linarith, by linarith⟩, ?_⟩
    show (1 - u) * L.bot + u * (7 / 12) + ((1 - u) * (L.top - L.bot) + u * (1 / 12)) * q.2 ∈ _
    rw [hφ.low_add_high u ⟨h3, h4⟩, hφ.map_coupon _ ⟨h3, h4⟩]
    exact combo_mem hu ⟨by nlinarith, by nlinarith⟩ ⟨by linarith, by linarith⟩
  · have h := D.strand_mem_openCube r s hs hf
    refine ⟨combo_mem hu h.1.2 (L.lane_mem hD hX hY hmono he hφ r hs), combo_mem hu h.2 ⟨?_, ?_⟩⟩
    · simpa [hφ.map_zero, ribbonHeight] using hm h.2.1
    · simpa [hφ.map_one, ribbonHeight] using hm h.2.2
  · obtain ⟨top, a, ha, hcol, hdir, hv, -, hev⟩ := D.free_end b hb
    have eh : ribbonHeight D b.1 (level b.2) = level top :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
    have hpos : L.pos b.1 (level top) = a.1.2 := by
      rw [← eh, ← L.strand_snd_fst b.1 (hlev _), hv]
    have hFev : ∀ᶠ s in 𝓝[Icc 0 1] (level b.2),
        L.lane e b.1 (φ (ribbonHeight D b.1 s)) = a.1.2 := by
      have hc : Filter.Tendsto (fun s => φ (ribbonHeight D b.1 s)) (𝓝[Icc 0 1] (level b.2))
          (𝓝 (φ (ribbonHeight D b.1 (level b.2)))) :=
        (hφ.contDiff.continuous.comp
          (D.strand_contDiff b.1).continuous.snd.snd).continuousAt.continuousWithinAt
      rw [eh, hφl] at hc
      cases top
      · filter_upwards [hc (Iic_mem_nhds (show level false < 1 / 6 by norm_num [level]))] with s hs
        simpa [level] using ((L.lane_near_face he b.1).1 hs).trans (by simpa [level] using hpos)
      · filter_upwards [hc (Ici_mem_nhds (show 11 / 12 < level true by norm_num [level]))] with s hs
        simpa [level] using ((L.lane_near_face he b.1).2 hs).trans (by simpa [level] using hpos)
    refine ⟨top, a, ha, hcol, hdir, Prod.ext ?_ ?_, ?_⟩
    · simp only [deformCurves, hv, eh, hφl, hlane, hpos]
      ring
    · simp only [deformCurves, eh, hφl]
      ring
    · filter_upwards [hev, hFev] with s h1 h2
      simp only [deformCurves, h2, h1.2.1]
      ring
  · obtain ⟨b, hb, hpt⟩ := D.boundary_covered top a ha
    have eh : ribbonHeight D b.1 (level b.2) = level top :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hpt
    have hpos : L.pos b.1 (level top) = a.1.2 := by
      rw [← eh, ← L.strand_snd_fst b.1 (hlev _), hpt]
    refine ⟨b, hb, Prod.ext ?_ ?_⟩
    · simp only [deformCurves, hpt, eh, hφl, hlane, hpos]
      ring
    · simp only [deformCurves, eh, hφl]
      ring

end CouponLanes

end DefectTQFT.FrobeniusNetwork

end
