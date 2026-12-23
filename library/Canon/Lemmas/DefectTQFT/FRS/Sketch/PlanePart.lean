/-
Some ribbons and rectangles of a sketch drawn in the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Basic

/-!
# Sketches in the plane

Forgetting the depths, some ribbons of a sketch over chosen heights and some rectangles on whose
bases only these ribbons stand make a part of the plane, as soon as no two of them meet there.
The place `p` at the height `h` is drawn at `(x₀ + w * p, h)`.

## Main definitions

* `DefectTQFT.FRS.GraphSketch.PlaneSelection`: ribbons, heights and rectangles which do not meet.
* `DefectTQFT.FRS.GraphSketch.PlaneSelection.planePart`: the part of the plane.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace GraphSketch

/-- Where the place `p` at the height `h` is drawn. -/
def planePoint (x₀ wd p h : ℝ) : Plane :=
  !₂[x₀ + wd * p, h]

theorem planePoint_injective {x₀ wd : ℝ} (hwd : wd ≠ 0) {p h p' h' : ℝ}
    (e : planePoint x₀ wd p h = planePoint x₀ wd p' h') : p = p' ∧ h = h' :=
  ⟨mul_left_cancel₀ hwd (add_left_cancel (a := x₀)
      (show x₀ + wd * p = x₀ + wd * p' by simpa [planePoint] using congrArg (· 0) e)),
    by simpa [planePoint] using congrArg (· 1) e⟩

variable (S : GraphSketch C)

/-- Ribbons over chosen heights and rectangles, with all ribbons on the bases, which do not meet
when the depths are forgotten. -/
structure PlaneSelection where
  /-- The ribbons. -/
  ribbons : Set S.Ribbon
  /-- The rectangles. -/
  coupons : Set S.Coupon
  /-- The height from which a ribbon is taken. -/
  lo : S.Ribbon → ℝ
  /-- The height up to which it is taken. -/
  hi : S.Ribbon → ℝ
  start_le : ∀ r ∈ ribbons, S.start r ≤ lo r
  lo_lt_hi : ∀ r ∈ ribbons, lo r < hi r
  le_finish : ∀ r ∈ ribbons, hi r ≤ S.finish r
  below_mem : ∀ c ∈ coupons, ∀ r ∈ S.below c, r ∈ ribbons ∧ hi r = S.finish r
  above_mem : ∀ c ∈ coupons, ∀ r ∈ S.above c, r ∈ ribbons ∧ lo r = S.start r
  depth_eq : ∀ r ∈ ribbons, ∀ r' ∈ ribbons, ∀ h ∈ Icc (lo r) (hi r), h ∈ Icc (lo r') (hi r') →
    S.path r h = S.path r' h → S.depth r h = S.depth r' h
  depth_rect : ∀ r ∈ ribbons, ∀ c ∈ coupons, ∀ h ∈ Icc (lo r) (hi r),
    h ∈ Icc (S.bot c) (S.top c) → S.path r h ∈ Icc (S.left c) (S.right c) → S.depth r h = 1 / 2

namespace PlaneSelection

variable {S} (P : S.PlaneSelection)

/-- The height of a chosen ribbon at a time. -/
def height (r : S.Ribbon) (s : ℝ) : ℝ :=
  P.lo r + s * (P.hi r - P.lo r)

theorem height_level (r : S.Ribbon) (e : Bool) :
    P.height r (level e) = bif e then P.hi r else P.lo r := by
  cases e <;> simp [height, level]

theorem height_mem {r : S.Ribbon} (hr : r ∈ P.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.height r s ∈ Icc (P.lo r) (P.hi r) := by
  have := P.lo_lt_hi r hr
  constructor <;> simp only [height] <;> nlinarith [hs.1, hs.2]

theorem height_mem_span {r : S.Ribbon} (hr : r ∈ P.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.height r s ∈ Icc (S.start r) (S.finish r) :=
  ⟨(P.start_le r hr).trans (P.height_mem hr hs).1, (P.height_mem hr hs).2.trans (P.le_finish r hr)⟩

/-- The curve of a chosen ribbon in the plane. -/
def curve (x₀ wd : ℝ) (r : S.Ribbon) (s : ℝ) : Plane :=
  planePoint x₀ wd (S.path r (P.height r s)) (P.height r s)

theorem hasDerivAt_curve (x₀ wd : ℝ) (r : S.Ribbon) (s : ℝ) :
    HasDerivAt (P.curve x₀ wd r)
      ((P.hi r - P.lo r) • !₂[wd * deriv (S.path r) (P.height r s), 1]) s := by
  have h : HasDerivAt (P.height r) (P.hi r - P.lo r) s :=
    (((hasDerivAt_id' s).mul_const _).const_add _).congr_deriv (one_mul _)
  have hp : HasDerivAt (fun t => x₀ + wd * S.path r (P.height r t))
      (wd * (deriv (S.path r) (P.height r s) * (P.hi r - P.lo r))) s :=
    ((((S.contDiff_path r).differentiable (by simp) _).hasDerivAt.comp s h).const_mul
      wd).const_add x₀
  have e : P.curve x₀ wd r = fun t => (x₀ + wd * S.path r (P.height r t)) • (!₂[1, 0] : Plane) +
      P.height r t • (!₂[0, 1] : Plane) := by
    funext t
    ext i
    fin_cases i <;> simp [curve, planePoint]
  rw [e]
  refine ((hp.smul_const _).add (h.smul_const _)).congr_deriv ?_
  ext i
  fin_cases i <;> simp <;> ring

theorem contDiff_curve (x₀ wd : ℝ) (r : S.Ribbon) : ContDiff ℝ ∞ (P.curve x₀ wd r) := by
  have h : ContDiff ℝ ∞ (P.height r) := contDiff_const.add (contDiff_id.mul contDiff_const)
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul ((S.contDiff_path r).comp h))
  · exact h

theorem affineSquare_rect (x₀ wd : ℝ) (c : S.Coupon) (q : ℝ × ℝ) :
    affineSquare (planePoint x₀ wd (S.left c) (S.bot c)) !₂[wd * (S.right c - S.left c), 0]
        !₂[0, S.top c - S.bot c] q =
      planePoint x₀ wd (S.left c + q.1 * (S.right c - S.left c))
        (S.bot c + q.2 * (S.top c - S.bot c)) := by
  ext i
  fin_cases i <;> (simp [affineSquare, planePoint]; try ring)

theorem rect_mem (c : S.Coupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    S.left c + q.1 * (S.right c - S.left c) ∈ Icc (S.left c) (S.right c) ∧
      S.bot c + q.2 * (S.top c - S.bot c) ∈ Icc (S.bot c) (S.top c) := by
  have := S.left_lt_right c
  have := S.bot_lt_top c
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

/-- The place of a ribbon on a base, along the base. -/
def legPlace (c : S.Coupon) (top : Bool) (r : S.Ribbon) : ℝ :=
  (S.path r (bif top then S.top c else S.bot c) - S.left c) / (S.right c - S.left c)

/-- The chosen ribbons at a base. -/
def baseLegs (c : {c // c ∈ P.coupons}) : Bool → List {r // r ∈ P.ribbons}
  | false => (S.below c.1).attach.map fun r => ⟨r.1, (P.below_mem c.1 c.2 r.1 r.2).1⟩
  | true => (S.above c.1).attach.map fun r => ⟨r.1, (P.above_mem c.1 c.2 r.1 r.2).1⟩

theorem map_baseLegs (c : {c // c ∈ P.coupons}) (top : Bool) :
    (P.baseLegs c top).map (fun r => r.1) = cond top (S.above c.1) (S.below c.1) := by
  cases top <;> simp only [baseLegs, List.map_map, cond] <;>
    exact List.attach_map_subtype_val _

theorem mem_baseLegs {c : {c // c ∈ P.coupons}} {top : Bool} {r : {r // r ∈ P.ribbons}} :
    r ∈ P.baseLegs c top ↔ r.1 ∈ cond top (S.above c.1) (S.below c.1) := by
  rw [← P.map_baseLegs c top, List.mem_map_of_injective Subtype.val_injective]

/-- At a base a chosen ribbon stands at its height there, in the interior of the base. -/
theorem leg_spec {c : {c // c ∈ P.coupons}} {top : Bool} {r : {r // r ∈ P.ribbons}}
    (hr : r ∈ P.baseLegs c top) :
    P.height r.1 (level (!top)) = (bif top then S.top c.1 else S.bot c.1) ∧
      legPlace c.1 top r.1 ∈ Ioo (0 : ℝ) 1 ∧
      S.left c.1 + legPlace c.1 top r.1 * (S.right c.1 - S.left c.1) =
        S.path r.1 (bif top then S.top c.1 else S.bot c.1) := by
  rw [P.mem_baseLegs] at hr
  have hw := sub_pos.2 (S.left_lt_right c.1)
  obtain ⟨hh, hp⟩ : P.height r.1 (level (!top)) = (bif top then S.top c.1 else S.bot c.1) ∧
      S.path r.1 (bif top then S.top c.1 else S.bot c.1) ∈ Ioo (S.left c.1) (S.right c.1) := by
    cases top
    · obtain ⟨h1, -, -, h4⟩ := S.finish_below c.1 r.1 hr
      exact ⟨by rw [P.height_level]; exact ((P.below_mem c.1 c.2 r.1 hr).2).trans h1, h4⟩
    · obtain ⟨h1, -, -, h4⟩ := S.start_above c.1 r.1 hr
      exact ⟨by rw [P.height_level]; exact ((P.above_mem c.1 c.2 r.1 hr).2).trans h1, h4⟩
  refine ⟨hh, ⟨div_pos (by linarith [hp.1]) hw, (div_lt_one hw).2 (by linarith [hp.2])⟩, ?_⟩
  rw [legPlace, div_mul_cancel₀ _ hw.ne']
  ring

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C] {A : C} [FrobeniusObj A]
  {X : WorldSheet k A} (kind : S.Coupon → CouponKind X) (x₀ : ℝ) {wd : ℝ} (hwd : 0 < wd)
  {U : Set Plane}

open Classical in
/-- **The part of the plane** shown by a selection of a sketch, the places scaled by `wd` and
moved by `x₀`. -/
def planePart (hcurve : ∀ r ∈ P.ribbons, ∀ h ∈ Icc (P.lo r) (P.hi r),
      planePoint x₀ wd (S.path r h) h ∈ U)
    (hrect : ∀ c ∈ P.coupons, ∀ p ∈ Icc (S.left c) (S.right c), ∀ h ∈ Icc (S.bot c) (S.top c),
      planePoint x₀ wd p h ∈ U) :
    PlanePart X U 1 0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) where
  Coupon := {c // c ∈ P.coupons}
  fintypeCoupon := Fintype.ofFinite _
  Inner := {r // r ∈ P.ribbons}
  fintypeInner := Fintype.ofFinite _
  colour r := S.colour r.1
  kind c := kind c.1
  corner c := planePoint x₀ wd (S.left c.1) (S.bot c.1)
  base c := !₂[wd * (S.right c.1 - S.left c.1), 0]
  height c := !₂[0, S.top c.1 - S.bot c.1]
  core r := P.curve x₀ wd r.1
  legs c top := (P.baseLegs c top).map Sum.inl
  morph c := Arrow.mk (S.morph c.1)
  morph_left c := by
    show tensorList _ = _
    rw [List.map_map]
    exact congrArg tensorList ((congrArg (List.map S.colour) (P.map_baseLegs c false)).symm.trans
      List.map_map)
  morph_right c := by
    show tensorList _ = _
    rw [List.map_map]
    exact congrArg tensorList ((congrArg (List.map S.colour) (P.map_baseLegs c true)).symm.trans
      List.map_map)
  positive c := by
    have h1 := sub_pos.2 (S.left_lt_right c.1)
    have h2 := sub_pos.2 (S.bot_lt_top c.1)
    simp only [area, one_mul]
    simpa using mul_pos (mul_pos hwd h1) h2
  square_mem c q hq := by
    rw [affineSquare_rect]
    exact hrect c.1 c.2 _ (rect_mem c.1 hq).1 _ (rect_mem c.1 hq).2
  square_disjoint c c' hne := by
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    rw [affineSquare_rect, affineSquare_rect] at e
    obtain ⟨ep, eh⟩ := planePoint_injective hwd.ne' e
    obtain ⟨a1, a2⟩ := rect_mem c.1 hq
    obtain ⟨b1, b2⟩ := rect_mem c'.1 hq'
    rw [ep] at b1
    rw [eh] at b2
    rcases S.rect_disjoint c.1 c'.1 (fun h => hne (Subtype.ext h)) with h | h | h | h <;>
      linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  core_smooth r := (P.contDiff_curve x₀ wd r.1).contDiffOn
  core_mem r s hs := hcurve r.1 r.2 _ (P.height_mem r.2 hs)
  core_regular r s hs := by
    rw [(P.hasDerivAt_curve x₀ wd r.1 s).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)]
    intro h
    have := congrArg (· 1) h
    simp at this
    linarith [P.lo_lt_hi r.1 r.2]
  core_injective r r' s hs s' hs' e := by
    obtain ⟨ep, eh⟩ := planePoint_injective hwd.ne' e
    rw [← eh] at ep
    have hm := P.height_mem r.2 hs
    have hm' : P.height r.1 s ∈ Icc (P.lo r'.1) (P.hi r'.1) := eh ▸ P.height_mem r'.2 hs'
    obtain rfl : r = r' := Subtype.ext (S.apart r.1 r'.1 _ (P.height_mem_span r.2 hs)
      (eh ▸ P.height_mem_span r'.2 hs') (P.depth_eq r.1 r.2 r'.1 r'.2 _ hm hm' ep) ep)
    exact ⟨rfl, mul_right_cancel₀ (sub_pos.2 (P.lo_lt_hi r.1 r.2)).ne' (add_left_cancel eh)⟩
  core_square r c s hs q hq e := by
    rw [affineSquare_rect] at e
    obtain ⟨ep, eh⟩ := planePoint_injective hwd.ne' e
    obtain ⟨hp, hh⟩ := rect_mem c.1 hq
    rw [← ep] at hp
    rw [← eh] at hh
    have hb := sub_pos.2 (S.bot_lt_top c.1)
    have hd := sub_pos.2 (P.lo_lt_hi r.1 r.2)
    rcases S.avoid r.1 c.1 _ (P.height_mem_span r.2 hs) hh
      (P.depth_rect r.1 r.2 c.1 c.2 _ (P.height_mem r.2 hs) hh hp) hp with ⟨hmem, he⟩ | ⟨hmem, he⟩
    · refine ⟨false, List.mem_map_of_mem (P.mem_baseLegs.2 hmem), ?_, ?_⟩
      · have h1 : P.height r.1 s = P.hi r.1 := he.trans (P.below_mem c.1 c.2 r.1 hmem).2.symm
        have : (s - 1) * (P.hi r.1 - P.lo r.1) = 0 := by simp only [height] at h1; linarith
        simpa [level] using sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd.ne')
      · have h1 : S.bot c.1 + q.2 * (S.top c.1 - S.bot c.1) = S.bot c.1 := by
          rw [← eh, he, (S.finish_below c.1 r.1 hmem).1]
        simpa [level, hb.ne'] using h1
    · refine ⟨true, List.mem_map_of_mem (P.mem_baseLegs.2 hmem), ?_, ?_⟩
      · have h1 : P.height r.1 s = P.lo r.1 := he.trans (P.above_mem c.1 c.2 r.1 hmem).2.symm
        have : s * (P.hi r.1 - P.lo r.1) = 0 := by simp only [height] at h1; linarith
        simpa [level] using (mul_eq_zero.1 this).resolve_right hd.ne'
      · have h1 : S.bot c.1 + q.2 * (S.top c.1 - S.bot c.1) = S.top c.1 := by
          rw [← eh, he, (S.start_above c.1 r.1 hmem).1]
        have : (q.2 - 1) * (S.top c.1 - S.bot c.1) = 0 := by linarith
        simpa [level] using sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hb.ne')
  pt_mem j := j.elim0
  core_pt _ j := j.elim0
  legs_nodup c top := by
    refine List.Nodup.map Sum.inl_injective (List.Nodup.of_map (fun r => r.1) ?_)
    rw [P.map_baseLegs]
    cases top
    exacts [S.below_nodup c.1, S.above_nodup c.1]
  legs_unique c c' top x hx hx' := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_map_of_injective Sum.inl_injective, P.mem_baseLegs] at hx'
    rw [P.mem_baseLegs] at hr
    cases top
    exacts [Subtype.ext (S.below_unique hr hx'), Subtype.ext (S.above_unique hr hx')]
  legs_out _ _ j := j.elim0
  slot_leg j := j.elim0
  legs_attached c top := by
    refine ⟨(P.baseLegs c top).map fun r => legPlace c.1 top r.1, ?_, fun x hx => ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, show (P.baseLegs c top).map (fun r => legPlace c.1 top r.1) =
          ((P.baseLegs c top).map fun r => r.1).map (legPlace c.1 top) by
            rw [List.map_map]; rfl,
        P.map_baseLegs, List.pairwise_map]
      have hw := sub_pos.2 (S.left_lt_right c.1)
      cases top
      exacts [(S.below_sorted c.1).imp fun h => div_lt_div_of_pos_right (sub_lt_sub_right h _) hw,
        (S.above_sorted c.1).imp fun h => div_lt_div_of_pos_right (sub_lt_sub_right h _) hw]
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact (P.leg_spec hr).2.1
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro r hr
      obtain ⟨hh, -, hp⟩ := P.leg_spec hr
      have hb := (sub_pos.2 (S.bot_lt_top c.1)).ne'
      have hw := (sub_pos.2 (S.left_lt_right c.1)).ne'
      simp only [Sum.elim_inl]
      refine ⟨?_, outward top * (P.hi r.1 - P.lo r.1) *
          deriv (S.path r.1) (P.height r.1 (level (!top))) /
            (S.right c.1 - S.left c.1), (P.hi r.1 - P.lo r.1) / (S.top c.1 - S.bot c.1),
        div_pos (sub_pos.2 (P.lo_lt_hi r.1 r.2)) (sub_pos.2 (S.bot_lt_top c.1)), ?_⟩
      · rw [affineSquare_rect]
        show planePoint x₀ wd (S.path r.1 (P.height r.1 _)) (P.height r.1 _) = _
        rw [hh, hp]
        cases top <;> simp [level]
      · rw [(P.hasDerivAt_curve x₀ wd r.1 _).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one _ (by cases top <;> simp [level]))]
        ext i
        cases top <;> fin_cases i <;> simp [outward] <;> field_simp <;> ring

end PlaneSelection

end GraphSketch

end DefectTQFT.FRS

end
