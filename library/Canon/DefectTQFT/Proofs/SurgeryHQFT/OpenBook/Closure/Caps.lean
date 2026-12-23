/-
The cups and caps that close a diagram along the belt.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Stadium
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Trace
import Canon.Lemmas.LatticeConjectures.Skein.Loop.PlanarArches
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.Stacking
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# The bends of a closure

Over a centred boundary `A` the upper bend of the belt carries nested caps from `A` beside its
mirror image, and the lower bend nested cups.  Their figures, retracted to their layers, are the
images of the vertical ribbons over `A` under the bent closure, and their values are the nested
cups and caps of the letters.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.mirror A`: the mirror image of a boundary, directed back.
* `DefectTQFT.SurgeryHQFT.OpenBook.bendDiagram`: the cups (`top`) or caps over a boundary.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.figure_bendDiagram_map`: the figures of the bends.
* `DefectTQFT.SurgeryHQFT.OpenBook.presentedVal_bendDiagram_true`,
  `presentedVal_bendDiagram_false`: their values.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Real
open LatticeConjectures.Modular
open LatticeConjectures.Skein (wordObj_eq_listObj)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The mirror image of a boundary -/

/-- A point mirrored in the line `y = 1 / 2` and directed back. -/
def mirrorPt (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((a.1.1, 1 - a.1.2), a.2.1, a.2.2.1, !a.2.2.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mirrorPt_injective : Function.Injective (mirrorPt : _ → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  Function.LeftInverse.injective (g := mirrorPt) fun a => by simp [mirrorPt]

/-- The boundary of the mirrored points. -/
def mirror (A : Boundary C) : Boundary C where
  pts := mirrorPt '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    have h := A.mem_openSquare a ha
    simp only [openSquare, mem_prod, mem_Ioo] at h
    simp only [mirrorPt, openSquare, mem_prod, mem_Ioo]
    exact ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    simp only [mirrorPt, Prod.mk.injEq] at h
    rw [A.position_injective a ha b hb (Prod.ext h.1 (by linarith [h.2]))]

variable {A : Boundary C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem isCentred_mirror (hA : A.IsCentred) : (mirror A).IsCentred := by
  rintro _ ⟨a, ha, rfl⟩
  exact hA a ha

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem pointList_mirror (hA : A.IsCentred) :
    (mirror A).pointList = (A.pointList.map mirrorPt).reverse := by
  refine (Boundary.eq_pointList _ ?_ fun a => ?_).symm
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine A.pairwise_pointList.imp_of_mem fun {a b} ha hb h => ?_
    rcases h with h | ⟨-, h⟩
    · exact Or.inl (by simp only [mirrorPt]; linarith)
    · rw [(hA a (A.mem_pointList.1 ha)).1, (hA b (A.mem_pointList.1 hb)).1] at h
      exact absurd h (lt_irrefl _)
  · simp [mirror]

/-- The points of a boundary on the left side of the belt. -/
def leftWord (A : Boundary C) : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  A.pointList.map (Boundary.movePt Block.lHalf)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mirrorPt_movePt (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    mirrorPt (Boundary.movePt Block.lHalf a) = Boundary.movePt Block.rHalf (mirrorPt a) := by
  simp only [mirrorPt, Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect,
    Prod.mk.injEq, and_true]
  exact ⟨trivial, by ring⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Both sides of the belt are read as a word and its mirrored word in the opposite order. -/
theorem pointList_tensor_mirror (hA : A.IsCentred) :
    (A.tensor (mirror A)).pointList = leftWord A ++ ((leftWord A).map mirrorPt).reverse := by
  rw [Boundary.pointList_tensor, pointList_mirror hA, List.map_reverse, List.map_map, leftWord,
    List.map_map]
  congr 2
  exact List.map_congr_left fun a _ => (mirrorPt_movePt a).symm

/-! ### The curves of the bends -/

/-- Where a bend starts on the belt: the upper one at `1`, the lower one at `3`. -/
def bendBase (top : Bool) : ℝ :=
  if top then 3 else 1

/-- A bend stretched over the cube at the distance `r`: the cups for `top`, else the caps. -/
def bendStrand (top : Bool) (r s : ℝ) : ℝ × ℝ × ℝ :=
  if top then (1 / 2, 1 / 2 + r * cos (bend (1 + s)) / 2, 3 / 2 + beltHeight r (1 + s) / 8)
  else (1 / 2, 1 / 2 - r * cos (bend (1 + s)) / 2, -1 - beltHeight r (1 + s) / 4)

/-- The cube retracted to the layer of a bend. -/
def bendSqueeze (top : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if top then squeeze false p else squeeze true (squeeze true p)

theorem bendSqueeze_bendStrand (top : Bool) (r s : ℝ) :
    bendSqueeze top (bendStrand top r s) = stadium (1 / 2, 1 - r, bendBase top + s) := by
  have h3 : bendBase true + s = 1 + s + 2 := by simp [bendBase]; ring
  cases top
  · simp only [bendSqueeze, bendStrand, bendBase, Bool.false_eq_true, if_false, squeeze, level,
      if_true, stadium_apply, sub_sub_cancel, Prod.mk.injEq, true_and]
    ring
  · rw [h3, stadium_apply, sub_sub_cancel, bend_add_two, cos_sub_pi, beltHeight_add_two]
    simp only [bendSqueeze, bendStrand, squeeze, level, if_true, Bool.false_eq_true, if_false,
      Prod.mk.injEq, true_and]
    constructor <;> ring

theorem contDiff_beltHeight (r : ℝ) : ContDiff ℝ ∞ (beltHeight r) := by
  unfold beltHeight swept
  simp only [mixedAngle_one]
  exact (contDiff_const.mul contDiff_bend.sin).add (contDiff_const.mul contDiff_centreShift)

theorem contDiff_bendStrand (top : Bool) (r : ℝ) : ContDiff ℝ ∞ (bendStrand top r) := by
  have hs : ContDiff ℝ ∞ fun s : ℝ => 1 + s := contDiff_const.add contDiff_id
  have hc := ((contDiff_const (c := r)).mul (contDiff_bend.comp hs).cos).div_const 2
  have hg := (contDiff_beltHeight r).comp hs
  cases top
  · exact contDiff_const.prodMk ((contDiff_const.sub hc).prodMk
      (contDiff_const.sub (hg.div_const 4)))
  · exact contDiff_const.prodMk ((contDiff_const.add hc).prodMk
      (contDiff_const.add (hg.div_const 8)))

/-- The sign of the first coordinate and the factor of the height of a bend. -/
theorem hasDerivAt_bendStrand (top : Bool) (r s : ℝ) :
    HasDerivAt (bendStrand top r)
      (0, (if top then 1 else -1) * (r * (-sin (bend (1 + s)) * deriv bend (1 + s)) / 2),
        (if top then 1 / 8 else -1 / 4) *
          (cos (bend (1 + s)) * (r * deriv bend (1 + s) - 4))) s := by
  have hc : HasDerivAt (fun s => r * cos (bend (1 + s)) / 2)
      (r * (-sin (bend (1 + s)) * deriv bend (1 + s)) / 2) s :=
    (((contDiff_bend.differentiable (by simp) (1 + s)).hasDerivAt.cos.comp_const_add 1 s).const_mul
      r).div_const 2
  have hg : HasDerivAt (fun s => beltHeight r (1 + s))
      (cos (bend (1 + s)) * (r * deriv bend (1 + s) - 4)) s :=
    (hasDerivAt_beltHeight r (1 + s)).comp_const_add 1 s
  cases top
  · exact ((hasDerivAt_const s _).prodMk ((hc.const_sub (1 / 2)).prodMk
      ((hg.div_const 4).const_sub (-1)))).congr_deriv (by simp; ring)
  · exact ((hasDerivAt_const s _).prodMk ((hc.const_add (1 / 2)).prodMk
      ((hg.div_const 8).const_add (3 / 2)))).congr_deriv (by simp; ring)

/-- A bend is horizontal only at its turning point, where it moves sideways. -/
theorem deriv_bendStrand_height_eq_zero_iff (top : Bool) {r : ℝ} (hr : 0 ≤ r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (deriv (bendStrand top r) s).2.2 = 0 ↔ s = 1 / 2 := by
  rw [(hasDerivAt_bendStrand top r s).deriv]
  have hn : (if top then (1 : ℝ) / 8 else -1 / 4) ≠ 0 := by split <;> norm_num
  simp only [mul_eq_zero, hn, (mul_deriv_bend_sub_neg hr (1 + s)).ne, false_or, or_false,
    cos_bend_eq_zero_iff (u := 1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  constructor <;> intro h <;> linarith

theorem deriv_bendStrand_ne_zero (top : Bool) {r : ℝ} (hr : 0 < r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (bendStrand top r) s).2.1 ≠ 0 ∨ (deriv (bendStrand top r) s).2.2 ≠ 0 := by
  by_cases h : (deriv (bendStrand top r) s).2.2 = 0
  · obtain rfl := (deriv_bendStrand_height_eq_zero_iff top hr.le hs).1 h
    refine Or.inl ?_
    rw [(hasDerivAt_bendStrand top r _).deriv, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      ← mixedAngle_one, mixedAngle_three_halves, sin_neg, sin_pi_div_two]
    have hn : (if top then (1 : ℝ) else -1) ≠ 0 := by split <;> norm_num
    simp only [neg_neg, one_mul]
    exact mul_ne_zero hn (div_ne_zero (mul_ne_zero hr.ne' deriv_bend_three_halves.ne) two_ne_zero)
  · exact Or.inr h

theorem iteratedDeriv_two_bendStrand (top : Bool) (r s : ℝ) :
    iteratedDeriv 2 (fun s => (bendStrand top r s).2.2) s =
      (if top then 1 / 8 else -1 / 4) * iteratedDeriv 2 (beltHeight r) (1 + s) := by
  have hd : deriv (fun s => (bendStrand top r s).2.2) =
      fun s => (if top then (1 : ℝ) / 8 else -1 / 4) * deriv (beltHeight r) (1 + s) :=
    funext fun v => by
      rw [(hasDerivAt_beltHeight r (1 + v)).deriv]
      exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        ).hasFDerivAt.comp_hasDerivAt v (hasDerivAt_bendStrand top r v)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_const_mul_field, deriv_comp_const_add]

theorem bendStrand_start (top : Bool) (r : ℝ) {s : ℝ} (hs : s ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    (bendStrand top r s).2.1 = if top then 1 / 2 + r / 2 else 1 / 2 - r / 2 := by
  have : bend (1 + s) = 0 := bend_left ⟨by linarith [hs.1], by linarith [hs.2]⟩
  cases top <;> simp [bendStrand, this]

theorem bendStrand_end (top : Bool) (r : ℝ) {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    (bendStrand top r s).2.1 = if top then 1 / 2 - r / 2 else 1 / 2 + r / 2 := by
  have : bend (1 + s) = -π := bend_right ⟨by linarith [hs.1], by linarith [hs.2]⟩
  cases top <;> simp [bendStrand, this] <;> ring

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem bendStrand_level (top e : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a.1.1 = 1 / 2) :
    bendStrand top (1 - a.1.2) (level e) =
      ((if top = e then Boundary.movePt Block.lHalf a
          else mirrorPt (Boundary.movePt Block.lHalf a)).1.1,
        (if top = e then Boundary.movePt Block.lHalf a
          else mirrorPt (Boundary.movePt Block.lHalf a)).1.2, level top) := by
  have h1 : (1 : ℝ) + 1 = 2 := by norm_num
  cases top <;> cases e <;>
    simp [bendStrand, level, h1, bend_left (u := 1) ⟨by norm_num, by norm_num⟩,
      bend_right (u := 2) ⟨by norm_num, by norm_num⟩, beltHeight_one, beltHeight_two, mirrorPt,
      Boundary.movePt, Block.lHalf, Block.app_rect, ha] <;> (try constructor) <;> ring

theorem bendStrand_mem_openCube (top : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : bendStrand top r s ∈ openCube := by
  have hg := beltHeight_mem ⟨hr.1.le, hr.2.le⟩ (u := 1 + s)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc : |r * cos (bend (1 + s))| < 1 := by
    rw [abs_mul, abs_of_pos hr.1]
    calc r * |cos (bend (1 + s))| ≤ r * 1 :=
          mul_le_mul_of_nonneg_left (abs_cos_le_one _) hr.1.le
      _ < 1 := by linarith [hr.2]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hc
  cases top <;>
    simp only [bendStrand, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, if_true,
      Bool.false_eq_true, if_false] <;>
    refine ⟨⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩, ?_, ?_⟩ <;>
    linarith [hg.1, hg.2]

theorem eq_of_bendStrand_eq (top : Bool) {r r' s s' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : bendStrand top r s = bendStrand top r' s') : r = r' ∧ s = s' := by
  have e : swept 1 (r, 1 + s) = swept 1 (r', 1 + s') := by
    cases top <;>
      simp only [bendStrand, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq,
        true_and] at h <;>
      refine Prod.ext ?_ ?_ <;> simp only [beltHeight] at h <;>
      simp only [swept, mixedAngle_one] at h ⊢ <;> linarith [h.1, h.2]
  obtain ⟨hrr, k, hk⟩ := exists_of_swept_eq ⟨zero_le_one, le_rfl⟩ hr hr' e
  refine ⟨hrr, ?_⟩
  have : |(k : ℝ) * 4| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Int.cast_zero, zero_mul, add_zero, add_right_inj] at hk
    exact hk.symm
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rw [abs_mul] at *
    norm_num at *
    linarith

/-! ### The diagrams -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem ioo_of_mem_pts (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ A.pts) :
    1 - a.1.2 ∈ Ioo (0 : ℝ) 1 := by
  have h := A.mem_openSquare a ha
  simp only [openSquare, mem_prod, mem_Ioo] at h
  exact ⟨by linarith [h.2.2], by linarith [h.2.1]⟩

variable (top : Bool) (hA : A.IsCentred) (X Y : Boundary C)
  (hfar : (if top then X else Y).pts = ∅)
  (hnear : (if top then Y else X).pts = (A.tensor (mirror A)).pts)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
include hnear in
theorem mem_near (e : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) :
    (if top = e then Boundary.movePt Block.lHalf a
      else mirrorPt (Boundary.movePt Block.lHalf a)) ∈ (if top then Y else X).pts := by
  rw [hnear]
  split
  · exact Or.inl ⟨a, ha, rfl⟩
  · exact Or.inr ⟨mirrorPt a, ⟨a, ha, rfl⟩, (mirrorPt_movePt a).symm⟩

/-- The cups (`top`) or caps over a centred boundary. -/
def bendDiagram : Diagram X Y where
  graph := strands (Nat.card A.pts) fun r => (A.nthPoint r).2.2.2
  colouring := { ribbon := fun r => (A.nthPoint r).2.2.1, coupon := fun c => c.elim0 }
  strand := fun r => bendStrand top (1 - (A.nthPoint r).1.2)
  framing := fun _ _ => (1, 0, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top' a ha
    obtain rfl : top' = top := by
      by_contra hne
      have : (if top' then Y else X).pts = ∅ := by cases top <;> cases top' <;> simp_all
      rw [this] at ha
      exact ha
    rw [hnear] at ha
    obtain ⟨b, hb, rfl⟩ | ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := ha <;>
      obtain ⟨r, rfl⟩ := A.exists_nthPoint hb
    · refine ⟨(r, top'), strands_isFree _ _ _, ?_⟩
      simp [bendStrand_level top' top' _ (hA _ hb).1]
    · refine ⟨(r, !top'), strands_isFree _ _ _, ?_⟩
      simp [bendStrand_level top' (!top') _ (hA _ hb).1, ← mirrorPt_movePt]
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun r => contDiff_bendStrand top _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro r s hs
    rw [LinearIndependent.pair_iff]
    intro a b hab
    obtain ⟨hx, hy, hz⟩ : a * (deriv (bendStrand top (1 - (A.nthPoint r).1.2)) s).1 + b = 0 ∧
        a * (deriv (bendStrand top (1 - (A.nthPoint r).1.2)) s).2.1 = 0 ∧
        a * (deriv (bendStrand top (1 - (A.nthPoint r).1.2)) s).2.2 = 0 := by
      simpa [Prod.ext_iff] using hab
    obtain rfl : a = 0 := by
      rcases deriv_bendStrand_ne_zero top (ioo_of_mem_pts _ (A.nthPoint_mem r)).1 hs with h | h
      · exact (mul_eq_zero.1 hy).resolve_right h
      · exact (mul_eq_zero.1 hz).resolve_right h
    exact ⟨rfl, by simpa using hx⟩
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r hr => absurd hr (by simp [strands])
  strand_injective := by
    intro r r' s s' hs hs' h
    have h₁ := ioo_of_mem_pts _ (A.nthPoint_mem r)
    have h₂ := ioo_of_mem_pts _ (A.nthPoint_mem r')
    obtain ⟨e, e'⟩ := eq_of_bendStrand_eq top h₁.1 h₂.1 hs hs' h
    refine ⟨A.nthPoint_injective (A.position_injective _ (A.nthPoint_mem r) _
      (A.nthPoint_mem r') (Prod.ext ?_ (by linarith))), Or.inl e'⟩
    rw [(hA _ (A.nthPoint_mem r)).1, (hA _ (A.nthPoint_mem r')).1]
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s hs hfree
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    exact bendStrand_mem_openCube top (ioo_of_mem_pts _ (A.nthPoint_mem r))
      ⟨lt_of_le_of_ne hs.1 h0.symm, lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    have hr := A.nthPoint_mem r
    obtain ⟨hx, hv⟩ := hA _ hr
    refine ⟨top, _, mem_near top X Y hnear e hr, ?_, ?_, ?_, ?_, ?_⟩
    · cases top <;> cases e <;> rfl
    · cases top <;> cases e <;>
        cases hd : (A.nthPoint r).2.2.2 <;>
          simp [RibbonGraphB.upward, strands, mirrorPt, Boundary.movePt, hd]
    · exact bendStrand_level top e _ hx
    · cases top <;> cases e <;>
        simp [mirrorPt, Boundary.movePt, Block.lHalf, Block.lin_rect, hv]
    · have h1 : ∀ s, (bendStrand top (1 - (A.nthPoint r).1.2) s).1 = 1 / 2 := fun s => by
        cases top <;> rfl
      have key : ∀ᶠ s in 𝓝[Icc 0 1] (level e),
          (bendStrand top (1 - (A.nthPoint r).1.2) s).2.1 =
            (bendStrand top (1 - (A.nthPoint r).1.2) (level e)).2.1 := by
        refine nhdsWithin_le_nhds ?_
        cases e
        · filter_upwards [Icc_mem_nhds (show (-(1 / 4) : ℝ) < level false by norm_num [level])
            (show level false < (1 / 4 : ℝ) by norm_num [level])] with s hs
          rw [bendStrand_start top _ hs, bendStrand_start top _ (by norm_num [level])]
        · filter_upwards [Icc_mem_nhds (show (3 / 4 : ℝ) < level true by norm_num [level])
            (show level true < (5 / 4 : ℝ) by norm_num [level])] with s hs
          rw [bendStrand_end top _ hs, bendStrand_end top _ (by norm_num [level])]
      filter_upwards [key] with s hs
      refine ⟨?_, ?_, rfl⟩
      · rw [h1, ← h1 (level e), bendStrand_level top e _ hx]
      · rw [hs, bendStrand_level top e _ hx]

theorem inCentrePlane_bendDiagram :
    (bendDiagram top hA X Y hfar hnear).InCentrePlane := fun r s _ =>
  ⟨by cases top <;> rfl, one_pos⟩

/-! ### The figures -/

/-- The cube moved to the heights from `a` on, stretched by `b`. -/
def stretchHeight (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, a + b * p.2.2)

theorem hasFDerivAt_stretchHeight (a b : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (stretchHeight a b) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (b • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
    (((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul b).const_add a))

theorem differentiable_stretchHeight (a b : ℝ) : Differentiable ℝ (stretchHeight a b) :=
  fun p => (hasFDerivAt_stretchHeight a b p).differentiableAt

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The stretched vertical ribbons. -/
theorem map_stretchHeight_cylinder (A : Boundary C) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    A.cylinder.map (stretchHeight a b) =
      ({z | ∃ p ∈ A.pts, ∃ u ∈ Icc a (a + b), ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = ((p.1.1, p.1.2, u), (0, 0, x * outward p.2.2.2), (y * p.2.1.1, y * p.2.1.2, w),
          p.2.2.1)}, ∅) := by
  refine Prod.ext (ext fun z => ⟨?_, ?_⟩) (by simp [Figure.map, Boundary.cylinder])
  · rintro ⟨_, ⟨p, hp, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨p, hp, a + b * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, b * x, mul_pos hb hx,
      y, hy, b * w, ?_⟩
    simp [(hasFDerivAt_stretchHeight a b _).fderiv, stretchHeight, mul_assoc]
  · rintro ⟨p, hp, u, hu, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨p, hp, (u - a) / b, ⟨div_nonneg (by linarith [hu.1]) hb.le,
      (div_le_one hb).2 (by linarith [hu.2])⟩, x / b, div_pos hx hb, y, hy, w / b, rfl⟩, ?_⟩
    simp only [(hasFDerivAt_stretchHeight a b _).fderiv]
    simp [stretchHeight]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
    ring

theorem differentiable_squeeze (top : Bool) : Differentiable ℝ (squeeze top) := by
  unfold squeeze
  fun_prop

theorem differentiable_bendSqueeze (top : Bool) : Differentiable ℝ (bendSqueeze top) := by
  cases top
  · exact (differentiable_squeeze true).comp (differentiable_squeeze true)
  · exact differentiable_squeeze false

theorem fderiv_bendSqueeze_front (top : Bool) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (bendSqueeze top) p (1, 0, 0) = (1, 0, 0) := by
  have hl : HasDerivAt (fun t : ℝ => (t, p.2.1, p.2.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have h := (differentiable_bendSqueeze top p).hasFDerivAt.comp_hasDerivAt_of_eq p.1 hl rfl
  refine h.unique ?_
  cases top <;> simp only [Function.comp_def, bendSqueeze, squeeze, if_true, Bool.false_eq_true,
    if_false] <;> exact (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)

theorem fderiv_stadium_apply (q : ℝ × ℝ × ℝ) (y w : ℝ) :
    fderiv ℝ stadium q (y, 0, w) =
      y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • fderiv ℝ stadium q (0, 0, 1) := by
  rw [show ((y, 0, w) : ℝ × ℝ × ℝ) =
      y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, map_smul, fderiv_stadium_front]

/-- **The figures of the bends** are bent vertical ribbons. -/
theorem figure_bendDiagram_map :
    (bendDiagram top hA X Y hfar hnear).figure.map (bendSqueeze top) =
      (A.cylinder.map (stretchHeight (bendBase top) 1)).map stadium := by
  have key : ∀ (p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (s : ℝ), p.1.1 = 1 / 2 →
      bendSqueeze top (bendStrand top (1 - p.1.2) s) = stadium (p.1.1, p.1.2, bendBase top + s) ∧
      fderiv ℝ (bendSqueeze top) (bendStrand top (1 - p.1.2) s)
          (deriv (bendStrand top (1 - p.1.2)) s) =
        fderiv ℝ stadium (p.1.1, p.1.2, bendBase top + s) (0, 0, 1) := by
    intro p s hp
    have hS := bendSqueeze_bendStrand top (1 - p.1.2) s
    rw [sub_sub_cancel] at hS
    rw [hp]
    refine ⟨hS, ?_⟩
    have h1 := (differentiable_bendSqueeze top (bendStrand top (1 - p.1.2) s)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq s ((contDiff_bendStrand top _).differentiable (by simp) s).hasDerivAt
        rfl
    have h2 : HasDerivAt (fun s => stadium (1 / 2, p.1.2, bendBase top + s))
        (fderiv ℝ stadium (1 / 2, p.1.2, bendBase top + s) (0, 0, 1)) s :=
      (hasDerivAt_stadium _ _ _).comp_const_add (bendBase top) s
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simpa using bendSqueeze_bendStrand top (1 - p.1.2) s
  rw [map_stretchHeight_cylinder A _ one_pos]
  refine Prod.ext (ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    have hr := A.nthPoint_mem r
    obtain ⟨hp, hv⟩ := hA _ hr
    obtain ⟨k₁, k₂⟩ := key _ s hp
    refine ⟨_, ⟨A.nthPoint r, hr, bendBase top + s,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩, a, ha, b, hb, c, rfl⟩, ?_⟩
    dsimp only [bendDiagram, strands]
    rw [map_smul, map_add, map_smul, map_smul, fderiv_bendSqueeze_front, k₁, k₂, hv]
    dsimp only
    rw [mul_one, mul_zero, fderiv_stadium_apply _ 0 (a * _), fderiv_stadium_apply _ b c, zero_smul,
      zero_add]
  · rintro ⟨_, ⟨p, hp, u, hu, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨r, rfl⟩ := A.exists_nthPoint hp
    obtain ⟨hp1, hv⟩ := hA _ hp
    obtain ⟨k₁, k₂⟩ := key _ (u - bendBase top) hp1
    rw [add_sub_cancel] at k₁ k₂
    refine ⟨_, ⟨r, u - bendBase top, ⟨by linarith [hu.1], by linarith [hu.2]⟩, x, hx, y, hy, w,
      rfl⟩, ?_⟩
    dsimp only [bendDiagram, strands]
    rw [map_smul, map_add, map_smul, map_smul, fderiv_bendSqueeze_front, k₁, k₂, hv]
    dsimp only
    rw [mul_one, mul_zero, fderiv_stadium_apply _ 0 (x * _), fderiv_stadium_apply _ y w, zero_smul,
      zero_add]
  · simp [Figure.map, Diagram.figure, Diagram.couponFigure, bendDiagram, strands]

/-! ### The values -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The object of a labelled point. -/
abbrev labelObj (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : C :=
  signedObj (a.2.2.1, a.2.2.2)

/-- The cup of a point and its mirror image. -/
def pairCup (θ : 𝟭 C ≅ 𝟭 C) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    𝟙_ C ⟶ labelObj a ⊗ labelObj (mirrorPt a) :=
  (letterPairing θ (a.2.2.1, a.2.2.2)).coevaluation'

/-- The cap of a point and its mirror image. -/
def pairCap (θ : 𝟭 C ≅ 𝟭 C) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    labelObj a ⊗ labelObj (mirrorPt a) ⟶ 𝟙_ C :=
  eqToHom (congrArg signedObj
      (show (a.2.2.1, a.2.2.2) = (a.2.2.1, !!a.2.2.2) by simp)) ▷ signedObj (a.2.2.1, !a.2.2.2) ≫
    (letterPairing θ (a.2.2.1, !a.2.2.2)).evaluation'

omit [Preadditive C] [MonoidalPreadditive C] in
theorem isClosing_pair (hθ : TensorCat.IsRibbon θ) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    IsClosing θ (labelObj a) (pairCup θ a) (pairCap θ a) :=
  isClosing_letter hθ.1 (a.2.2.1, a.2.2.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] in
theorem colWord_tensor_mirror (hA : A.IsCentred) :
    (leftWord A ++ ((leftWord A).map mirrorPt).reverse).map (fun a => (a.2.2.1, a.2.2.2)) =
      (A.tensor (mirror A)).colWord := by
  rw [Boundary.colWord, pointList_tensor_mirror hA]

/-- **The value of the cups.** -/
theorem presentedVal_bendDiagram_true (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) :
    (bendDiagram true hA Boundary.empty (A.tensor (mirror A)) rfl rfl).presentedVal hθ
        Boundary.isCentred_empty (hA.tensor (isCentred_mirror hA)) =
      eqToHom Boundary.evalObj_empty ≫
        nestedCupHom (obj := labelObj) mirrorPt (pairCup θ) (leftWord A) ≫
        eqToHom ((wordObj_eq_listObj signedObj
          (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => (a.2.2.1, a.2.2.2)) _).trans
          (congrArg (Autonomous.listObj signedObj) (colWord_tensor_mirror hA))) ≫
        (A.tensor (mirror A)).evalObjIso.inv := by
  have hB := hA.tensor (isCentred_mirror hA)
  have hl : (A.tensor (mirror A)).pointList =
      (leftWord A ++ ((leftWord A).map mirrorPt).reverse).map fun a => a := by
    rw [List.map_id']
    exact pointList_tensor_mirror hA
  have hpt : ∀ a ∈ leftWord A ++ ((leftWord A).map mirrorPt).reverse,
      a ∈ (A.tensor (mirror A)).pts := fun a ha => by
    rw [← Boundary.mem_pointList, pointList_tensor_mirror hA]; exact ha
  obtain ⟨f, hf, hval⟩ := LatticeConjectures.Skein.exists_isCups_presentedVal hθ
    (bendDiagram true hA Boundary.empty (A.tensor (mirror A)) rfl rfl) rfl (fun _ => rfl) hB
    (inCentrePlane_bendDiagram true hA _ _ rfl rfl)
    (fun r s hs h => by
      have hr := ioo_of_mem_pts _ (A.nthPoint_mem r)
      obtain rfl := (deriv_bendStrand_height_eq_zero_iff true hr.1.le hs).1 h
      show 0 < iteratedDeriv 2 (fun s => (bendStrand true _ s).2.2) _
      rw [iteratedDeriv_two_bendStrand, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
      exact mul_pos (by norm_num) (iteratedDeriv_two_beltHeight hr.1.le))
    (fun r s hs s' hs' h h' => by
      have hr := (ioo_of_mem_pts _ (A.nthPoint_mem r)).1.le
      rw [(deriv_bendStrand_height_eq_zero_iff true hr hs).1 h,
        (deriv_bendStrand_height_eq_zero_iff true hr hs').1 h'])
    (fun a => a) mirrorPt _ hl
    (fun a ha b hb r e e' hne h h' => by
      have hr := A.nthPoint_mem r
      have hmem := fun e => mem_near true Boundary.empty (A.tensor (mirror A)) rfl e hr
      change bendStrand true _ (level e) = _ at h
      change bendStrand true _ (level e') = _ at h'
      rw [bendStrand_level true e _ (hA _ hr).1] at h
      rw [bendStrand_level true e' _ (hA _ hr).1] at h'
      simp only [Prod.mk.injEq, and_true] at h h'
      have ea := (A.tensor (mirror A)).position_injective _ (hpt a ha) _ (hmem e)
        (Prod.ext h.1.symm h.2.symm)
      have eb := (A.tensor (mirror A)).position_injective _ (hpt b hb) _ (hmem e')
        (Prod.ext h'.1.symm h'.2.symm)
      subst ea eb
      cases e <;> cases e' <;> simp [mirrorPt] at hne ⊢)
    (fun _ _ => rfl) (pairCup θ)
    (fun a _ => by
      show pairCup θ a ≫ labelObj a ◁ eqToHom (rfl : labelObj (mirrorPt a) = _) = _
      rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rfl)
  have hnd : (leftWord A ++ ((leftWord A).map mirrorPt).reverse).Nodup := by
    rw [← pointList_tensor_mirror hA]
    exact hB.pairwise_pointList.imp fun {a b} h e => by subst e; exact lt_irrefl _ h
  rw [hval, IsCups.unique hnd hf (isCups_nestedCupHom mirrorPt (pairCup θ) (leftWord A))]

/-- **The value of the caps.** -/
theorem presentedVal_bendDiagram_false (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) :
    (bendDiagram false hA (A.tensor (mirror A)) Boundary.empty rfl rfl).presentedVal hθ
        (hA.tensor (isCentred_mirror hA)) Boundary.isCentred_empty =
      (A.tensor (mirror A)).evalObjIso.hom ≫
        eqToHom ((congrArg (Autonomous.listObj signedObj) (colWord_tensor_mirror hA).symm).trans
          (wordObj_eq_listObj signedObj
          (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => (a.2.2.1, a.2.2.2)) _).symm) ≫
        nestedCaps (obj := labelObj) mirrorPt (pairCap θ) (leftWord A) [] ≫
        eqToHom (Boundary.evalObj_empty (C := C)).symm := by
  have hB := hA.tensor (isCentred_mirror hA)
  have hl : (A.tensor (mirror A)).pointList =
      (leftWord A ++ ((leftWord A).map mirrorPt).reverse).map fun a => a := by
    rw [List.map_id']
    exact pointList_tensor_mirror hA
  refine (presentedVal_eq_nestedCaps hθ _ rfl (fun _ => rfl) hB Boundary.isCentred_empty
    (inCentrePlane_bendDiagram false hA _ _ rfl rfl)
    (fun r s hs h => by
      have hr := ioo_of_mem_pts _ (A.nthPoint_mem r)
      obtain rfl := (deriv_bendStrand_height_eq_zero_iff false hr.1.le hs).1 h
      show iteratedDeriv 2 (fun s => (bendStrand false _ s).2.2) _ < 0
      rw [iteratedDeriv_two_bendStrand, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
      exact mul_neg_of_neg_of_pos (by norm_num) (iteratedDeriv_two_beltHeight hr.1.le))
    (fun r s hs s' hs' h h' => by
      have hr := (ioo_of_mem_pts _ (A.nthPoint_mem r)).1.le
      rw [(deriv_bendStrand_height_eq_zero_iff false hr hs).1 h,
        (deriv_bendStrand_height_eq_zero_iff false hr hs').1 h'])
    (fun a => a) mirrorPt (leftWord A) hl Boundary.pointList_empty
    (fun a b hab r e e' h h' => by
      have hr := A.nthPoint_mem r
      have hmem := fun e => mem_near false (A.tensor (mirror A)) Boundary.empty rfl e hr
      have hpt : ∀ c ∈ [a, b], c ∈ (A.tensor (mirror A)).pts := fun c hc => by
        rw [← Boundary.mem_pointList, pointList_tensor_mirror hA]; exact hab.subset hc
      change bendStrand false _ (level e) = _ at h
      change bendStrand false _ (level e') = _ at h'
      rw [bendStrand_level false e _ (hA _ hr).1] at h
      rw [bendStrand_level false e' _ (hA _ hr).1] at h'
      simp only [Prod.mk.injEq, and_true] at h h'
      have ea := (A.tensor (mirror A)).position_injective _ (hpt a (by simp)) _ (hmem e)
        (Prod.ext h.1.symm h.2.symm)
      have eb := (A.tensor (mirror A)).position_injective _ (hpt b (by simp)) _ (hmem e')
        (Prod.ext h'.1.symm h'.2.symm)
      have hlt : Boundary.Before a b := by
        have := hB.pairwise_pointList
        rw [pointList_tensor_mirror hA] at this
        exact List.pairwise_iff_forall_sublist.1 ((A.tensor (mirror A)).pairwise_pointList)
          (by rw [pointList_tensor_mirror hA]; exact hab)
      subst ea eb
      have hy := A.mem_openSquare _ hr
      simp only [openSquare, mem_prod, mem_Ioo] at hy
      cases e <;> cases e' <;>
        simp only [Bool.false_eq_true, if_true, if_false, mirrorPt, Boundary.Before,
          Boundary.movePt, Block.lHalf, Block.app_rect] at hlt ⊢
      · exact absurd hlt (by rintro (h | ⟨-, h⟩) <;> linarith)
      · exact ⟨List.mem_map.2 ⟨_, A.mem_pointList.2 hr,
          by simp [Boundary.movePt, Block.lHalf, Block.app_rect]⟩, trivial⟩
      · exact absurd hlt (by rintro (h | ⟨h, -⟩) <;> linarith [hy.2.2])
      · exact absurd hlt (by rintro (h | ⟨-, h⟩) <;> linarith))
    (pairCap θ) (fun a _ => ⟨by simp [mirrorPt], rfl⟩)).trans ?_
  congr 3
  have hnil : ∀ (L : List C) (l : List (C × Bool)) (e : L = l.map signedObj) (el : l = []),
      (eqToIso (congrArg tensorList e) ≪≫ tensorListIso signedObj l).inv =
        eqToHom ((congrArg (Autonomous.listObj signedObj) el).trans
          (by subst el e; rfl : Autonomous.listObj signedObj [] = tensorList L)) := by
    intro L l e el
    subst el e
    change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    simp
  rw [show (Boundary.empty : Boundary C).evalObjIso.inv = _ from
    hnil _ _ (Boundary.empty : Boundary C).map_ptObj_pointList Boundary.colWord_empty,
    eqToHom_trans]

end DefectTQFT.SurgeryHQFT.OpenBook
