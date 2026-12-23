/-
The value of a window of a sketch with one rectangle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Value
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponValue

/-!
# Windows with one rectangle

A window of a sketch in which all ribbons lie in the plane of the centres, and which holds one
rectangle, reads as the morphism of the rectangle between the identities of the ribbons that pass
it on the left and on the right.

## Main definitions

* `DefectTQFT.FRS.GraphSketch.IsCouponSlab`: such windows.
* `DefectTQFT.FRS.GraphSketch.couponHom`, `DefectTQFT.FRS.GraphSketch.slabHom`: the morphisms.

## Main results

* `DefectTQFT.FRS.GraphSketch.IsCouponSlab.readsAs`: the value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Autonomous
open DefectTQFT.FrobeniusNetwork (CouponLanes IsUprightDiagram endOf planarValue ribbonHeight
  lt_of_ne_on_Icc)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.GraphSketch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (S : GraphSketch C)

/-- Between the heights `a` and `b` there is the single rectangle `c`, everything lies in the
plane of the centres, and the other ribbons pass it, the `lefts` on the left and the `rights` on
the right. -/
structure IsCouponSlab (a b : ℝ) (c : S.Coupon) (lefts rights : List S.Ribbon) : Prop where
  coupon_mem : a < S.bot c ∧ S.top c < b
  only : ∀ c', a < S.bot c' → S.top c' < b → c' = c
  legs_ne : S.below c ≠ [] ∨ S.above c ≠ []
  mem_all : ∀ r, S.start r < b → a < S.finish r → r ∈ lefts ++ S.below c ++ rights ++ S.above c
  through : ∀ r ∈ lefts ++ rights, S.start r < a ∧ b < S.finish r
  planar : ∀ r, ∀ h ∈ Icc a b, h ∈ Icc (S.start r) (S.finish r) → S.depth r h = 1 / 2
  left_sorted : lefts.Pairwise fun r r' => S.path r (S.bot c) < S.path r' (S.bot c)
  right_sorted : rights.Pairwise fun r r' => S.path r (S.bot c) < S.path r' (S.bot c)
  left_lt : ∀ r ∈ lefts, S.path r (S.bot c) < S.left c
  right_lt : ∀ r ∈ rights, S.right c < S.path r (S.bot c)

variable {S}

section order

variable {a b : ℝ} {c : S.Coupon} {lefts rights : List S.Ribbon}
  (H : S.IsCouponSlab a b c lefts rights)

include H

/-- Two ribbons keep their order where both of them are. -/
theorem IsCouponSlab.path_lt {r r' : S.Ribbon} {lo hi : ℝ} (hlo : a ≤ lo) (hhi : hi ≤ b)
    (hr : Icc lo hi ⊆ Icc (S.start r) (S.finish r))
    (hr' : Icc lo hi ⊆ Icc (S.start r') (S.finish r')) {h₀ h : ℝ} (h0 : h₀ ∈ Icc lo hi)
    (hlt : S.path r h₀ < S.path r' h₀) (hh : h ∈ Icc lo hi) : S.path r h < S.path r' h := by
  refine lt_of_ne_on_Icc (S.contDiff_path r).continuous (S.contDiff_path r').continuous
    (fun k hk e => ?_) h0 hlt hh
  have hk' : k ∈ Icc a b := Icc_subset_Icc hlo hhi hk
  have := S.apart r r' k (hr hk) (hr' hk)
    ((H.planar r k hk' (hr hk)).trans (H.planar r' k hk' (hr' hk)).symm) e
  exact hlt.ne (by rw [this])

/-- A ribbon that passes stays on its side of the rectangle. -/
theorem IsCouponSlab.mid {h : ℝ} (hh : h ∈ Icc (S.bot c) (S.top c)) :
    (∀ r ∈ lefts, S.path r h < S.left c) ∧ ∀ r ∈ rights, S.right c < S.path r h := by
  have hb : S.bot c ∈ Icc (S.bot c) (S.top c) := left_mem_Icc.2 (S.bot_lt_top c).le
  have key : ∀ r ∈ lefts ++ rights, ∀ k ∈ Icc (S.bot c) (S.top c),
      S.path r k ∉ Icc (S.left c) (S.right c) := fun r hr k hk hp => by
    obtain ⟨t1, t2⟩ := H.through r hr
    have hk' : k ∈ Icc a b :=
      ⟨H.coupon_mem.1.le.trans hk.1, hk.2.trans H.coupon_mem.2.le⟩
    have hrk : k ∈ Icc (S.start r) (S.finish r) := ⟨t1.le.trans hk'.1, hk'.2.trans t2.le⟩
    rcases S.avoid r c k hrk hk (H.planar r k hk' hrk) hp with ⟨hm, -⟩ | ⟨hm, -⟩
    · linarith [(S.finish_below c r hm).1, H.coupon_mem.2, S.bot_lt_top c]
    · linarith [(S.start_above c r hm).1, H.coupon_mem.1, S.bot_lt_top c]
  have := S.left_lt_right c
  constructor <;> intro r hr
  · refine lt_of_ne_on_Icc (S.contDiff_path r).continuous continuous_const (fun k hk e => ?_)
      hb (H.left_lt r hr) hh
    exact key r (List.mem_append_left _ hr) k hk ⟨e.ge, e.le.trans this.le⟩
  · refine lt_of_ne_on_Icc continuous_const (S.contDiff_path r).continuous (fun k hk e => ?_)
      hb (H.right_lt r hr) hh
    exact key r (List.mem_append_right _ hr) k hk ⟨this.le.trans e.le, e.ge⟩

/-- A ribbon of a base reaches the edge of the window. -/
theorem IsCouponSlab.leg_ends (h : S.IsWindow a b) :
    (∀ r ∈ S.below c, S.start r < a ∧ S.finish r = S.bot c) ∧
      ∀ r ∈ S.above c, S.start r = S.top c ∧ b < S.finish r := by
  obtain ⟨ha, hb⟩ := H.coupon_mem
  have hbt := S.bot_lt_top c
  constructor <;> intro r hr
  · have e := (S.finish_below c r hr).1
    refine ⟨lt_of_not_ge fun hle => ?_, e⟩
    have hlt : a < S.start r := lt_of_le_of_ne hle (h.low.ends r).1.symm
    have hsb : S.start r < b := by linarith [S.start_lt_finish r]
    obtain ⟨c', hc'⟩ := h.attached_start r hlt hsb
    have e' := (S.start_above c' r hc').1
    have hw : a < S.bot c' :=
      lt_of_not_ge fun hle => h.low.rects c' ⟨hle, by linarith⟩
    obtain rfl := H.only c' hw (by linarith)
    linarith [S.start_lt_finish r]
  · have e := (S.start_above c r hr).1
    refine ⟨e, lt_of_not_ge fun hle => ?_⟩
    have hlt : S.finish r < b := lt_of_le_of_ne hle (h.high.ends r).2
    have has : a < S.finish r := by linarith [S.start_lt_finish r]
    obtain ⟨c', hc'⟩ := h.attached_finish r has hlt
    have e' := (S.finish_below c' r hc').1
    have hw : S.top c' < b :=
      lt_of_not_ge fun hle => h.high.rects c' ⟨by linarith, hle⟩
    obtain rfl := H.only c' (by linarith) hw
    linarith [S.start_lt_finish r]

/-- The ribbons at the height of a base are sorted there. -/
theorem IsCouponSlab.sorted (h : S.IsWindow a b) (top : Bool) {k : ℝ}
    (hk : k ∈ if top then Icc (S.top c) b else Icc a (S.bot c)) :
    (lefts ++ (if top then S.above c else S.below c) ++ rights).Pairwise
      fun r r' => S.path r k < S.path r' k := by
  obtain ⟨ha, hb⟩ := H.coupon_mem
  have hbt := S.bot_lt_top c
  set z := if top then S.top c else S.bot c with hz
  have hzm : z ∈ Icc (S.bot c) (S.top c) := by
    cases top
    exacts [left_mem_Icc.2 hbt.le, right_mem_Icc.2 hbt.le]
  have hzk : ∃ lo hi, a ≤ lo ∧ hi ≤ b ∧ z ∈ Icc lo hi ∧ k ∈ Icc lo hi ∧
      ∀ r ∈ lefts ++ (if top then S.above c else S.below c) ++ rights,
        Icc lo hi ⊆ Icc (S.start r) (S.finish r) := by
    have ht : ∀ r ∈ lefts ++ rights, Icc a b ⊆ Icc (S.start r) (S.finish r) := fun r hr =>
      Icc_subset_Icc (H.through r hr).1.le (H.through r hr).2.le
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hk hz ⊢ <;>
      simp only [hz]
    · refine ⟨a, S.bot c, le_rfl, by linarith, right_mem_Icc.2 ha.le, hk, fun r hr => ?_⟩
      simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact (Icc_subset_Icc_right (by linarith)).trans (ht r (List.mem_append_left _ hr))
      · obtain ⟨e1, e2⟩ := (H.leg_ends h).1 r hr
        exact Icc_subset_Icc e1.le e2.ge
      · exact (Icc_subset_Icc_right (by linarith)).trans (ht r (List.mem_append_right _ hr))
    · refine ⟨S.top c, b, by linarith, le_rfl, left_mem_Icc.2 hb.le, hk, fun r hr => ?_⟩
      simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact (Icc_subset_Icc_left (by linarith)).trans (ht r (List.mem_append_left _ hr))
      · obtain ⟨e1, e2⟩ := (H.leg_ends h).2 r hr
        exact Icc_subset_Icc e1.le e2.le
      · exact (Icc_subset_Icc_left (by linarith)).trans (ht r (List.mem_append_right _ hr))
  obtain ⟨lo, hi, hlo, hhi, hzI, hkI, hI⟩ := hzk
  suffices hp : (lefts ++ (if top then S.above c else S.below c) ++ rights).Pairwise
      fun r r' => S.path r z < S.path r' z from
    hp.imp_of_mem fun hr hr' hlt => H.path_lt hlo hhi (hI _ hr) (hI _ hr') hzI hlt hkI
  obtain ⟨hL, hR⟩ := H.mid hzm
  have hlegs : ∀ r ∈ (if top then S.above c else S.below c),
      S.path r z ∈ Ioo (S.left c) (S.right c) := fun r hr => by
    cases top
    exacts [(S.finish_below c r hr).2.2.2, (S.start_above c r hr).2.2.2]
  have hthrough : ∀ l : List S.Ribbon, (∀ r ∈ l, r ∈ lefts ++ rights) →
      l.Pairwise (fun r r' => S.path r (S.bot c) < S.path r' (S.bot c)) →
      l.Pairwise fun r r' => S.path r z < S.path r' z := fun l hl hp =>
    hp.imp_of_mem fun hr hr' hlt => H.path_lt ha.le hb.le
      (Icc_subset_Icc (by linarith [(H.through _ (hl _ hr)).1])
        (by linarith [(H.through _ (hl _ hr)).2]))
      (Icc_subset_Icc (by linarith [(H.through _ (hl _ hr')).1])
        (by linarith [(H.through _ (hl _ hr')).2]))
      (left_mem_Icc.2 hbt.le) hlt hzm
  simp only [List.pairwise_append, List.mem_append]
  refine ⟨⟨hthrough _ (fun r => List.mem_append_left _) H.left_sorted, ?_,
    fun r hr r' hr' => (hL r hr).trans (hlegs r' hr').1⟩,
    hthrough _ (fun r => List.mem_append_right _) H.right_sorted, ?_⟩
  · cases top
    exacts [S.below_sorted c, S.above_sorted c]
  · rintro r (hr | hr) r' hr'
    exacts [(hL r hr).trans ((S.left_lt_right c).trans (hR r' hr')),
      (hlegs r hr).2.trans (hR r' hr')]

end order

/-- Such a window over rescaled heights. -/
theorem IsCouponSlab.precomp {e : ℝ ≃o ℝ} {he : ContDiff ℝ ∞ e} {a b : ℝ} {c : S.Coupon}
    {lefts rights : List S.Ribbon} (H : S.IsCouponSlab (e a) (e b) c lefts rights) :
    (S.precomp e he).IsCouponSlab a b c lefts rights where
  coupon_mem := ⟨e.lt_symm_apply.2 H.coupon_mem.1, e.symm_apply_lt.2 H.coupon_mem.2⟩
  only c' h1 h2 := H.only c' (e.lt_symm_apply.1 h1) (e.symm_apply_lt.1 h2)
  legs_ne := H.legs_ne
  mem_all r h1 h2 := H.mem_all r (e.symm_apply_lt.1 h1) (e.lt_symm_apply.1 h2)
  through r hr := ⟨e.symm_apply_lt.2 (H.through r hr).1, e.lt_symm_apply.2 (H.through r hr).2⟩
  planar r h hab hr := H.planar r (e h) ⟨e.monotone hab.1, e.monotone hab.2⟩
    ⟨e.symm_apply_le.1 hr.1, e.le_symm_apply.1 hr.2⟩
  left_sorted := H.left_sorted.imp fun {r r'} h => by
    show S.path r (e (e.symm (S.bot c))) < S.path r' (e (e.symm (S.bot c)))
    rwa [e.apply_symm_apply]
  right_sorted := H.right_sorted.imp fun {r r'} h => by
    show S.path r (e (e.symm (S.bot c))) < S.path r' (e (e.symm (S.bot c)))
    rwa [e.apply_symm_apply]
  left_lt r hr := (congrArg (S.path r) (e.apply_symm_apply _)).trans_lt (H.left_lt r hr)
  right_lt r hr := (H.right_lt r hr).trans_eq (congrArg (S.path r) (e.apply_symm_apply _)).symm

variable (S) [RightRigidCategory C]

theorem map_word (l : List S.Ribbon) : (S.word l).map signedObj = l.map S.colour :=
  List.map_map.trans (List.map_congr_left fun _ _ => rfl)

/-- The morphism of a rectangle between the products of the words of its bases. -/
def couponHom (c : S.Coupon) :
    listObj signedObj (S.word (S.below c)) ⟶ listObj signedObj (S.word (S.above c)) :=
  (tensorListIso signedObj (S.word (S.below c))).inv ≫
    eqToHom (congrArg tensorList (S.map_word _)) ≫
    S.morph c ≫
    eqToHom (congrArg tensorList (S.map_word _).symm) ≫
    (tensorListIso signedObj (S.word (S.above c))).hom

/-- A rectangle between ribbons that pass it. -/
def slabHom (c : S.Coupon) (lefts rights : List S.Ribbon) :
    listObj signedObj (S.word lefts ++ (S.word (S.below c) ++ S.word rights)) ⟶
      listObj signedObj (S.word lefts ++ (S.word (S.above c) ++ S.word rights)) :=
  listWhiskerLeft signedObj (S.word lefts)
    ((appIso signedObj (S.word (S.below c)) (S.word rights)).hom ≫
      S.couponHom c ▷ listObj signedObj (S.word rights) ≫
        (appIso signedObj (S.word (S.above c)) (S.word rights)).inv)

variable {S}

section lanes

variable {a b : ℝ} {c : S.Coupon} {lefts rights : List S.Ribbon}
  (H : S.IsCouponSlab a b c lefts rights) (h : S.IsWindow a b)

include H in
omit [RightRigidCategory C] in
theorem IsCouponSlab.mem_span {r : S.Ribbon}
    (hr : r ∈ lefts ++ S.below c ++ rights ++ S.above c) :
    S.start r < b ∧ a < S.finish r := by
  have hab : a < b := H.coupon_mem.1.trans ((S.bot_lt_top c).trans H.coupon_mem.2)
  simp only [List.mem_append] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · obtain ⟨t1, t2⟩ := H.through r (List.mem_append_left _ hr)
    exact ⟨t1.trans hab, hab.trans t2⟩
  · exact S.below_mem H.coupon_mem hr
  · obtain ⟨t1, t2⟩ := H.through r (List.mem_append_right _ hr)
    exact ⟨t1.trans hab, hab.trans t2⟩
  · exact S.above_mem H.coupon_mem hr

/-- The height in the cube of a point of a ribbon of the diagram of a window. -/
theorem ribbonHeight_diagram (r : S.SpanRibbon a b) (s : ℝ) :
    ribbonHeight (S.diagram h) (S.ribbonNo a b r) s = (S.timeHeight a b r s - a) / (b - a) := by
  simp [ribbonHeight, diagram, cubePoint]

include H in
/-- The diagram of such a window is upright. -/
theorem IsCouponSlab.isUpright : IsUprightDiagram (S.diagram h) where
  annular _ := rfl
  ends r e k top hm := by
    obtain ⟨_, -, he⟩ := List.mem_map.1 hm
    exact (Prod.mk.inj he).2.symm
  inPlane r s hs := by
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective r
    have m := S.timeHeight_mem h.lt r hs
    have hd := H.planar r.1 (S.timeHeight a b r s)
      ⟨(le_max_left _ _).trans m.1, m.2.trans (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans m.1, m.2.trans (min_le_right _ _)⟩
    exact ⟨by simp [diagram, cubePoint, hd], by simp [diagram]⟩
  upright k := by
    have hbt := S.bot_lt_top ((S.couponNo a b).symm k).1
    refine ⟨S.left ((S.couponNo a b).symm k).1, S.right ((S.couponNo a b).symm k).1,
      (S.bot ((S.couponNo a b).symm k).1 - a) / (b - a),
      (S.top ((S.couponNo a b).symm k).1 - a) / (b - a), S.left_lt_right _,
      (div_lt_div_iff_of_pos_right (sub_pos.2 h.lt)).2 (by linarith), fun q _ => ?_⟩
    simp only [diagram, cubeSquare]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ring
  legs_ne k := by
    obtain ⟨⟨k', hk'⟩, rfl⟩ := (S.couponNo a b).surjective k
    obtain rfl := H.only k' hk'.1 hk'.2
    have key : ∀ top, cond top (S.above k') (S.below k') ≠ [] →
        (S.graph a b).legs (S.couponNo a b ⟨k', hk'⟩) top ≠ [] := fun top hne h0 => hne (by
      have h0' : S.baseRibbons ⟨k', hk'⟩ top = [] := by simpa [graph] using h0
      rw [← S.map_baseRibbons ⟨k', hk'⟩ top, h0']
      rfl)
    rcases H.legs_ne with hne | hne
    exacts [⟨false, key false hne⟩, ⟨true, key true hne⟩]

include H in
/-- The lanes of such a window. -/
theorem IsCouponSlab.exists_lanes :
    ∃ L : CouponLanes (S.diagram h), L.lefts.map (endOf (S.diagram h)) = S.word lefts ∧
      L.below.map (endOf (S.diagram h)) = S.word (S.below c) ∧
      L.rights.map (endOf (S.diagram h)) = S.word rights ∧
      L.above.map (endOf (S.diagram h)) = S.word (S.above c) ∧
      L.coupon = S.couponNo a b ⟨c, H.coupon_mem⟩ := by
  obtain ⟨ha, hb⟩ := H.coupon_mem
  have hab : 0 < b - a := sub_pos.2 h.lt
  have hbt := S.bot_lt_top c
  -- the numbers of the ribbons of the window, with an arbitrary one for the others
  have hsp := fun {r} => H.mem_span (r := r)
  let num : ∀ l : List S.Ribbon, (∀ r ∈ l, S.start r < b ∧ a < S.finish r) →
      List (Fin (Fintype.card (S.SpanRibbon a b))) := fun l hl =>
    l.pmap (fun r hr => S.ribbonNo a b ⟨r, hr⟩) hl
  have hnum : ∀ {l : List S.Ribbon} {hl} {n}, n ∈ num l hl →
      ((S.ribbonNo a b).symm n).1 ∈ l := fun {l hl n} hn => by
    obtain ⟨r, hr, rfl⟩ := List.mem_pmap.1 hn
    rwa [Equiv.symm_apply_apply]
  have hmap : ∀ (l : List S.Ribbon) (hl),
      (num l hl).map (fun n => ((S.ribbonNo a b).symm n).1) = l := fun l hl => by
    simp only [num, List.map_pmap, Equiv.symm_apply_apply]
    simp
  have hend : ∀ n, endOf (S.diagram h) n = (S.colour ((S.ribbonNo a b).symm n).1, true) := by
    intro n
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective n
    have hlt : ribbonHeight (S.diagram h) (S.ribbonNo a b r) 0 <
        ribbonHeight (S.diagram h) (S.ribbonNo a b r) 1 := by
      rw [ribbonHeight_diagram, ribbonHeight_diagram, div_lt_div_iff_of_pos_right hab]
      have := S.span_lt h.lt r.2
      simp only [timeHeight]
      linarith
    simp only [endOf, if_pos hlt]
    exact Prod.ext rfl rfl
  have hword : ∀ l hl, (num l hl).map (endOf (S.diagram h)) = S.word l := fun l hl => by
    refine (List.map_congr_left fun n _ => hend n).trans ?_
    conv_rhs => rw [← hmap l hl]
    simp only [word, List.map_map]
    rfl
  have hpts : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (S.diagram h).strand n s = (1 / 2,
      S.path ((S.ribbonNo a b).symm n).1
        (a + (b - a) * ribbonHeight (S.diagram h) n s),
      ribbonHeight (S.diagram h) n s) := by
    intro n s hs
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective n
    have m := S.timeHeight_mem h.lt r hs
    rw [ribbonHeight_diagram, mul_div_cancel₀ _ hab.ne', add_sub_cancel]
    simp only [diagram, cubePoint, Equiv.symm_apply_apply, H.planar r.1 _
      ⟨(le_max_left _ _).trans m.1, m.2.trans (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans m.1, m.2.trans (min_le_right _ _)⟩]
  have hends : ∀ n, ribbonHeight (S.diagram h) n 0 =
      (max a (S.start ((S.ribbonNo a b).symm n).1) - a) / (b - a) ∧
      ribbonHeight (S.diagram h) n 1 =
      (min b (S.finish ((S.ribbonNo a b).symm n).1) - a) / (b - a) := by
    intro n
    obtain ⟨r, rfl⟩ := (S.ribbonNo a b).surjective n
    simp [ribbonHeight_diagram, timeHeight]
  have hscale : ∀ {k : ℝ}, k ∈ Icc (0 : ℝ) 1 → a + (b - a) * k ∈ Icc a b := fun {k} hk =>
    ⟨le_add_of_nonneg_right (mul_nonneg hab.le hk.1),
      by nlinarith [hk.2, mul_le_of_le_one_right hab.le hk.2]⟩
  have hlL : ∀ r ∈ lefts, S.start r < b ∧ a < S.finish r := fun r hr => hsp (by simp [hr])
  have hlB : ∀ r ∈ S.below c, S.start r < b ∧ a < S.finish r := fun r hr => hsp (by simp [hr])
  have hlR : ∀ r ∈ rights, S.start r < b ∧ a < S.finish r := fun r hr => hsp (by simp [hr])
  have hlA : ∀ r ∈ S.above c, S.start r < b ∧ a < S.finish r := fun r hr => hsp (by simp [hr])
  have hall : ∀ n, n ∈ num lefts hlL ++ num (S.below c) hlB ++ num rights hlR ++
      num (S.above c) hlA := by
    intro n
    obtain ⟨⟨r, hr⟩, rfl⟩ := (S.ribbonNo a b).surjective n
    have hm := H.mem_all r hr.1 hr.2
    simp only [List.mem_append, num, List.mem_pmap] at hm ⊢
    rcases hm with ((hm | hm) | hm) | hm
    exacts [.inl (.inl (.inl ⟨r, hm, rfl⟩)), .inl (.inl (.inr ⟨r, hm, rfl⟩)),
      .inl (.inr ⟨r, hm, rfl⟩), .inr ⟨r, hm, rfl⟩]
  have hpair : ∀ {l : List S.Ribbon} {hl} {f : S.Ribbon → ℝ},
      l.Pairwise (fun r r' => f r < f r') →
      (num l hl).Pairwise fun n n' =>
        f ((S.ribbonNo a b).symm n).1 < f ((S.ribbonNo a b).symm n').1 := fun {l hl f} hp =>
    (List.pairwise_map (f := fun n => ((S.ribbonNo a b).symm n).1)
      (R := fun r r' => f r < f r')).1 (((hmap l hl).symm ▸ hp : ((num l hl).map fun n =>
      ((S.ribbonNo a b).symm n).1).Pairwise fun r r' => f r < f r'))
  have hpmap : ∀ {l l' : List S.Ribbon} {hl hl' hll},
      num l hl ++ num l' hl' = num (l ++ l') hll := fun {l l' hl hl' hll} => by
    simp [num, List.pmap_append]
  have hsorted : ∀ (top : Bool) (k : ℝ),
      a + (b - a) * k ∈ (if top then Icc (S.top c) b else Icc a (S.bot c)) →
      (num lefts hlL ++ (if top then num (S.above c) hlA else num (S.below c) hlB) ++
        num rights hlR).Pairwise fun n n' =>
        S.path ((S.ribbonNo a b).symm n).1 (a + (b - a) * k) <
          S.path ((S.ribbonNo a b).symm n').1 (a + (b - a) * k) := by
    intro top k hk
    have e := H.sorted h top hk
    have e' : ((num lefts hlL ++ (if top then num (S.above c) hlA else num (S.below c) hlB) ++
        num rights hlR).map fun n => ((S.ribbonNo a b).symm n).1).Pairwise fun r r' =>
        S.path r (a + (b - a) * k) < S.path r' (a + (b - a) * k) := by
      cases top <;> simpa [hmap] using e
    exact (List.pairwise_map (f := fun n => ((S.ribbonNo a b).symm n).1) (R := fun r r' =>
      S.path r (a + (b - a) * k) < S.path r' (a + (b - a) * k))).1 e'
  have hnodup : (num lefts hlL ++ num (S.below c) hlB ++ num rights hlR ++
      num (S.above c) hlA).Nodup := by
    refine List.Nodup.of_map (fun n => ((S.ribbonNo a b).symm n).1) ?_
    simp only [List.map_append, hmap]
    have h1 : (lefts ++ S.below c ++ rights).Nodup :=
      (H.sorted h false (k := S.bot c) (right_mem_Icc.2 ha.le)).imp fun hlt e =>
        hlt.ne (by rw [e])
    refine List.nodup_append.2 ⟨h1, S.above_nodup c, fun r hr r' hr' e => ?_⟩
    subst e
    have es := (S.start_above c r hr').1
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · linarith [(H.through r (List.mem_append_left _ hr)).1]
    · linarith [(S.finish_below c r hr).1, S.start_lt_finish r]
    · linarith [(H.through r (List.mem_append_right _ hr)).1]
  have hq : ∀ x k : ℝ, (k ≤ (x - a) / (b - a) → a + (b - a) * k ≤ x) ∧
        ((x - a) / (b - a) ≤ k → x ≤ a + (b - a) * k) := fun x k =>
    ⟨fun hle => by
      have := (le_div_iff₀ hab).1 hle
      linarith [mul_comm k (b - a)],
    fun hle => by
      have := (div_le_iff₀ hab).1 hle
      linarith [mul_comm k (b - a)]⟩
  have hcb : (S.bot c - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩
  have hct : (S.top c - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩
  have hsb : ∀ x, a + (b - a) * ((x - a) / (b - a)) = x := fun x => by
    rw [mul_div_cancel₀ _ hab.ne']
    ring
  have hlegs : ∀ top (ls : List S.Ribbon) (hls),
      ls = cond top (S.above c) (S.below c) →
      (S.graph a b).legs (S.couponNo a b ⟨c, H.coupon_mem⟩) top =
        (num ls hls).map fun n => (n, !top) := by
    rintro top ls hls rfl
    show (S.baseRibbons _ top).map (fun r => (S.ribbonNo a b r, !top)) = _
    rw [Equiv.symm_apply_apply]
    apply (List.map_injective_iff (f := fun z : Fin (Fintype.card (S.SpanRibbon a b)) × Bool =>
      ((((S.ribbonNo a b).symm z.1).1 : S.Ribbon), z.2))).2 fun z z' e => Prod.ext
        ((S.ribbonNo a b).symm.injective (Subtype.ext (congrArg (fun p : S.Ribbon × Bool => p.1) e)))
        (congrArg (fun p : S.Ribbon × Bool => p.2) e)
    simp only [List.map_map]
    conv_lhs => rw [show ((fun z : Fin _ × Bool => (((S.ribbonNo a b).symm z.1).1, z.2)) ∘
      fun r => (S.ribbonNo a b r, !top)) = (fun r => (r, !top)) ∘ fun r : S.SpanRibbon a b => r.1
        from funext fun r => by simp, ← List.map_map, S.map_baseRibbons]
    rw [show ((fun z : Fin _ × Bool => (((S.ribbonNo a b).symm z.1).1, z.2)) ∘
      fun n : Fin (Fintype.card (S.SpanRibbon a b)) => (n, !top)) = (fun r => (r, !top)) ∘ fun n =>
        ((S.ribbonNo a b).symm n).1 from rfl, ← List.map_map, hmap]
  refine ⟨{
    coupon := S.couponNo a b ⟨c, H.coupon_mem⟩
    left := S.left c
    right := S.right c
    bot := (S.bot c - a) / (b - a)
    top := (S.top c - a) / (b - a)
    pos := fun n k => S.path ((S.ribbonNo a b).symm n).1 (a + (b - a) * k)
    lefts := num lefts hlL
    rights := num rights hlR
    below := num (S.below c) hlB
    above := num (S.above c) hlA
    unique := fun k => by
      obtain ⟨⟨k', hk'⟩, rfl⟩ := (S.couponNo a b).surjective k
      obtain rfl := H.only k' hk'.1 hk'.2
      rfl
    left_lt_right := S.left_lt_right c
    bot_lt_top := (div_lt_div_iff_of_pos_right hab).2 (by linarith)
    left_pos := S.left_pos c
    right_lt_one := S.right_lt_one c
    bot_pos := div_pos (by linarith) hab
    top_lt_one := (div_lt_one hab).2 (by linarith)
    plaque_eq := fun q _ => by
      simp only [diagram, cubeSquare, Equiv.symm_apply_apply]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ring
    continuous_pos := fun n => (S.contDiff_path _).continuous.comp (by fun_prop)
    strand_eq := hpts
    nodup := hnodup
    mem_all := hall
    legs_false := hlegs false _ hlB rfl
    legs_true := hlegs true _ hlA rfl
    through_ends := fun n hn => Or.inl (by
      obtain ⟨t1, t2⟩ := H.through _ (show ((S.ribbonNo a b).symm n).1 ∈ lefts ++ rights by
        rcases List.mem_append.1 hn with hn | hn
        exacts [List.mem_append_left _ (hnum hn), List.mem_append_right _ (hnum hn)])
      obtain ⟨e0, e1⟩ := hends n
      rw [max_eq_left t1.le] at e0
      rw [min_eq_left t2.le] at e1
      exact ⟨by simpa using e0, by simpa [hab.ne'] using e1⟩)
    below_ends := fun n hn => by
      obtain ⟨t1, t2⟩ := (H.leg_ends h).1 _ (hnum hn)
      obtain ⟨e0, e1⟩ := hends n
      rw [max_eq_left t1.le] at e0
      rw [t2, min_eq_right (hbt.trans hb).le] at e1
      exact ⟨by simpa using e0, e1⟩
    above_ends := fun n hn => by
      obtain ⟨t1, t2⟩ := (H.leg_ends h).2 _ (hnum hn)
      obtain ⟨e0, e1⟩ := hends n
      rw [t1, max_eq_right (ha.trans hbt).le] at e0
      rw [min_eq_left t2.le] at e1
      exact ⟨e0, by simpa [hab.ne'] using e1⟩
    low_order := fun k hk => by
      have hk' : k ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hcb.2 hk
      exact hsorted false k ⟨(hscale hk').1, (hq (S.bot c) k).1 hk.2⟩
    high_order := fun k hk => by
      have hk' : k ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hct.1 hk
      exact hsorted true k ⟨(hq (S.top c) k).2 hk.1, (hscale hk').2⟩
    mid_left := fun n hn k hk => (H.mid
      ⟨(hq (S.bot c) k).2 hk.1,
        (hq (S.top c) k).1 hk.2⟩).1 _ (hnum hn)
    mid_right := fun n hn k hk => (H.mid
      ⟨(hq (S.bot c) k).2 hk.1,
        (hq (S.top c) k).1 hk.2⟩).2 _ (hnum hn)
    through_order := fun k hk => by
      have key : ∀ l : List S.Ribbon, (∀ r ∈ l, r ∈ lefts ++ rights) →
          l.Pairwise (fun r r' => S.path r (S.bot c) < S.path r' (S.bot c)) → ∀ hl,
          (num l hl).Pairwise fun n n' => S.path ((S.ribbonNo a b).symm n).1 (a + (b - a) * k) <
            S.path ((S.ribbonNo a b).symm n').1 (a + (b - a) * k) := fun l hl hp hl' =>
        hpair (hp.imp_of_mem fun hr hr' hlt => H.path_lt le_rfl le_rfl
          (Icc_subset_Icc (H.through _ (hl _ hr)).1.le (H.through _ (hl _ hr)).2.le)
          (Icc_subset_Icc (H.through _ (hl _ hr')).1.le (H.through _ (hl _ hr')).2.le)
          ⟨ha.le, (hbt.trans hb).le⟩ hlt (hscale hk))
      exact ⟨key _ (fun r => List.mem_append_left _) H.left_sorted _,
        key _ (fun r => List.mem_append_right _) H.right_sorted _⟩
    below_mem := fun n hn => by
      rw [hsb]
      exact (S.finish_below c _ (hnum hn)).2.2.2
    above_mem := fun n hn => by
      rw [hsb]
      exact (S.start_above c _ (hnum hn)).2.2.2
    }, hword _ _, hword _ _, hword _ _, hword _ _, rfl⟩

end lanes

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The value of a window with one rectangle.** -/
theorem IsCouponSlab.readsAs {a b : ℝ} {c : S.Coupon} {lefts rights : List S.Ribbon}
    (H : S.IsCouponSlab a b c lefts rights) (h : S.IsWindow a b) :
    S.ReadsAs hθ a b (S.slabHom c lefts rights) := by
  obtain ⟨L, eL, eB, eR, eA, ec⟩ := H.exists_lanes h
  have hD := H.isUpright h
  have hmono : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (deriv ((S.diagram h).strand n) s).2.2 ≠ 0 := by
    intro n s _
    show (deriv (fun s => S.cubePoint a b ((S.ribbonNo a b).symm n).1
      (S.timeHeight a b ((S.ribbonNo a b).symm n).1 s)) s).2.2 ≠ 0
    rw [S.deriv_strand]
    exact mul_ne_zero (sub_ne_zero.2 (S.span_lt h.lt ((S.ribbonNo a b).symm n).2).ne')
      (inv_ne_zero (sub_ne_zero.2 h.lt.ne'))
  have hX := S.isCentred_row a h.low
  have hY := S.isCentred_row b h.high
  obtain ⟨wX, wY⟩ := L.colWord_face_split hD hX hY
  refine ⟨h, wX.trans (by rw [eL, eB, eR]), wY.trans (by rw [eL, eA, eR]), ?_⟩
  have ep : ∀ {wb wb' : List (C × Bool)}, wb = wb' →
      tensorList (wb.map signedObj) = tensorList (wb'.map signedObj) := fun e => by rw [e]
  have eg : ∀ l : List S.Ribbon, tensorList ((S.word l).map signedObj) =
      tensorList (l.map S.colour) := fun l =>
    congrArg tensorList (List.map_map.trans (List.map_congr_left fun _ _ => rfl))
  set g : tensorList ((L.below.map (endOf (S.diagram h))).map signedObj) ⟶
      tensorList ((L.above.map (endOf (S.diagram h))).map signedObj) :=
    eqToHom ((ep eB).trans (eg _)) ≫ S.morph c ≫ eqToHom ((ep eA).trans (eg _)).symm with hgdef
  have hg : Arrow.mk g = Arrow.mk ((S.diagram h).colouring.coupon L.coupon) := by
    have key : ∀ (k : S.SpanCoupon a b), k.1 = c → ∀ {P Q : C}
        (p : P = tensorList ((S.below k.1).map S.colour))
        (q : tensorList ((S.above k.1).map S.colour) = Q) {P' Q' : C}
        (p' : P' = tensorList ((S.below c).map S.colour))
        (q' : tensorList ((S.above c).map S.colour) = Q'),
        Arrow.mk (eqToHom p' ≫ S.morph c ≫ eqToHom q') =
          Arrow.mk (eqToHom p ≫ S.morph k.1 ≫ eqToHom q) := by
      rintro ⟨k, hk⟩ rfl P Q rfl rfl P' Q' rfl rfl
      simp
    rw [ec]
    exact key _ (by rw [Equiv.symm_apply_apply]) _ _ _ _
  rw [L.planarValue_eq hθ hD hX hY hmono g hg]
  have key : ∀ {lw bw rw' aw : List (C × Bool)} (el : lw = S.word lefts)
      (eb : bw = S.word (S.below c)) (er : rw' = S.word rights) (ea : aw = S.word (S.above c))
      (x : (S.row a h.low).colWord = lw ++ (bw ++ rw'))
      (y : (S.row b h.high).colWord = lw ++ (aw ++ rw'))
      (x' : (S.row a h.low).colWord = S.word lefts ++ (S.word (S.below c) ++ S.word rights))
      (y' : (S.row b h.high).colWord = S.word lefts ++ (S.word (S.above c) ++ S.word rights))
      (p : tensorList (bw.map signedObj) = tensorList ((S.below c).map S.colour))
      (q : tensorList ((S.above c).map S.colour) = tensorList (aw.map signedObj)),
      (castIso signedObj x).hom ≫ listWhiskerLeft signedObj lw
          ((appIso signedObj bw rw').hom ≫ ((tensorListIso signedObj bw).inv ≫
            (eqToHom p ≫ S.morph c ≫ eqToHom q) ≫ (tensorListIso signedObj aw).hom) ▷
              listObj signedObj rw' ≫ (appIso signedObj aw rw').inv) ≫
          (castIso signedObj y).inv =
        (castIso signedObj x').hom ≫ S.slabHom c lefts rights ≫ (castIso signedObj y').inv := by
    rintro lw bw rw' aw rfl rfl rfl rfl x y x' y' p q
    simp only [slabHom, couponHom, Category.assoc]
  exact key eL eB eR eA _ _ _ _ _ _

end DefectTQFT.FRS.GraphSketch

end
