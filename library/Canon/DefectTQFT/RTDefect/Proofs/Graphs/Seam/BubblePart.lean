/-
The bubble of a seam as a part drawn on a world sheet.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamFigure
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart

/-!
# The bubble of a seam on a world sheet

Straight contents with chosen rising lines are a part of the plane: a line at the place `p` is
drawn over the first coordinate `p`, the levels along the second, and the chosen lines are left
out, their starts being the slots.  The bubble of a seam so drawn through a map is a part of a
world sheet with two slots, connected and inside the image of the square.

## Main definitions

* `FieldTheoryResults.RTDefect.straightPart`: straight contents as a part of the plane.
* `FieldTheoryResults.RTDefect.bubblePart`: the bubble on a world sheet.

## Main results

* `FieldTheoryResults.RTDefect.isPreconnected_image_bubblePart`: it is connected.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB DefectTQFT.FRS
open DefectTQFT.FrobeniusNetwork
open DefectTQFT.Net (Plane)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

/-- The square of the plane in which contents are drawn. -/
def contentBox : Set Plane :=
  {z | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1}

section Straight

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} (T : StraightData A)

/-- The corner of a rectangle in the plane. -/
def rectCorner (c : T.Coupon) : Plane :=
  !₂[(T.rect c).1.1, (T.rect c).2.1]

/-- Its side along the bases. -/
def rectBase (c : T.Coupon) : Plane :=
  !₂[(T.rect c).1.2 - (T.rect c).1.1, 0]

/-- Its side from bottom to top. -/
def rectHeight (c : T.Coupon) : Plane :=
  !₂[0, (T.rect c).2.2 - (T.rect c).2.1]

/-- The line of a ribbon in the plane. -/
def straightLine (r : T.Ribbon) (s : ℝ) : Plane :=
  !₂[T.place r, (T.levels r).1 + s * ((T.levels r).2 - (T.levels r).1)]

/-- The points of a rectangle in the plane. -/
theorem affineSquare_rectCorner (c : T.Coupon) (q : ℝ × ℝ) :
    affineSquare (rectCorner T c) (rectBase T c) (rectHeight T c) q =
      !₂[(T.rect c).1.1 + q.1 * ((T.rect c).1.2 - (T.rect c).1.1),
        (T.rect c).2.1 + q.2 * ((T.rect c).2.2 - (T.rect c).2.1)] := by
  ext i
  fin_cases i <;> simp [affineSquare, rectCorner, rectBase, rectHeight]

/-- They lie between the sides and between the levels of the bases. -/
theorem rect_point_mem (c : T.Coupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (T.rect c).1.1 + q.1 * ((T.rect c).1.2 - (T.rect c).1.1) ∈
        Icc (T.rect c).1.1 (T.rect c).1.2 ∧
      (T.rect c).2.1 + q.2 * ((T.rect c).2.2 - (T.rect c).2.1) ∈
        Icc (T.rect c).2.1 (T.rect c).2.2 := by
  obtain ⟨-, h, -, h'⟩ := T.rect_mem c
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

/-- The velocity of the line of a ribbon. -/
theorem hasDerivAt_straightLine (r : T.Ribbon) (s : ℝ) :
    HasDerivAt (straightLine T r) !₂[0, (T.levels r).2 - (T.levels r).1] s := by
  set d := (T.levels r).2 - (T.levels r).1
  have e : straightLine T r =
      fun t => (!₂[T.place r, (T.levels r).1] : Plane) + t • !₂[0, d] := by
    funext t
    ext i
    fin_cases i <;> simp [straightLine, d]
  rw [e]
  exact (((hasDerivAt_id' s).smul_const _).const_add _).congr_deriv (one_smul _ _)

/-- A point of the line of a ribbon is at one of its levels. -/
theorem straightLine_level_mem (r : T.Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (T.levels r).1 + s * ((T.levels r).2 - (T.levels r).1) ∈
      Icc (T.levels r).1 (T.levels r).2 := by
  have := T.levels_lt r
  constructor <;> nlinarith [hs.1, hs.2]

variable {n : ℕ} (σ : Fin n → T.Ribbon)

/-- The ribbons which are not left out. -/
abbrev InnerRibbon : Type :=
  {r : T.Ribbon // r ∉ range σ}

open Classical in
/-- A ribbon as a leg: inner, or the slot of a ribbon left out. -/
def slotLeg (r : T.Ribbon) : InnerRibbon T σ ⊕ Fin n :=
  if h : r ∈ range σ then Sum.inr h.choose else Sum.inl ⟨r, h⟩

/-- The ribbon of a leg. -/
theorem elim_slotLeg (r : T.Ribbon) : Sum.elim Subtype.val σ (slotLeg T σ r) = r := by
  rw [slotLeg]
  split_ifs with h
  · exact h.choose_spec
  · rfl

/-- An inner ribbon is its own leg. -/
theorem slotLeg_inner (r : InnerRibbon T σ) : slotLeg T σ r.1 = Sum.inl r := by
  rw [slotLeg, dif_neg r.2]

/-- A ribbon left out is a slot. -/
theorem slotLeg_slot (hσ : Injective σ) (j : Fin n) : slotLeg T σ (σ j) = Sum.inr j := by
  rw [slotLeg, dif_pos (mem_range_self j)]
  exact congrArg Sum.inr (hσ (mem_range_self j).choose_spec)

/-- A leg in a list of legs comes from its ribbon. -/
theorem mem_map_slotLeg_iff (hσ : Injective σ) {l : List T.Ribbon}
    {x : InnerRibbon T σ ⊕ Fin n} :
    x ∈ l.map (slotLeg T σ) ↔ Sum.elim Subtype.val σ x ∈ l := by
  refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, ?_⟩⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    rwa [elim_slotLeg]
  · rcases x with r | j
    · exact slotLeg_inner T σ r
    · exact slotLeg_slot T σ hσ j

/-- The legs at a base. -/
def straightLegs (c : T.Coupon) (top : Bool) : List (InnerRibbon T σ ⊕ Fin n) :=
  (cond top (T.above c) (T.below c)).map (slotLeg T σ)

/-- Their colours are all those of the contents. -/
theorem map_colour_straightLegs (c : T.Coupon) (top : Bool) :
    (straightLegs T σ c top).map (Sum.elim (fun _ => A) fun _ => A) =
      (cond top (T.above c) (T.below c)).map fun _ => A := by
  rw [straightLegs, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  show Sum.elim (fun _ => A) (fun _ => A) (slotLeg T σ r) = A
  rcases slotLeg T σ r with i | j <;> rfl

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [FrobeniusObj A]
  {X : WorldSheet k A} {U : Set Plane} {pt : Fin n → Plane}

/-- **Straight contents as a part of the plane**, the lines of chosen ribbons left out and their
starts being the slots. -/
def straightPart (kind : T.Coupon → CouponKind X) (hσ : Injective σ)
    (hup : ∀ j, ∃ c, σ j ∈ T.above c) (hfree : ∀ j c, σ j ∉ T.below c)
    (hpt : ∀ j, pt j = !₂[T.place (σ j), (T.levels (σ j)).1])
    (hrect : ∀ c, 0 ≤ (T.rect c).2.1 ∧ (T.rect c).2.2 ≤ 1)
    (hline : ∀ r : InnerRibbon T σ, 0 ≤ (T.levels r.1).1 ∧ (T.levels r.1).2 ≤ 1)
    (hU : contentBox ⊆ U) :
    PlanePart X U 1 n pt (fun _ => !₂[0, 1]) (fun _ => true) (fun _ => A) where
  Coupon := T.Coupon
  Inner := InnerRibbon T σ
  fintypeInner := Fintype.ofFinite _
  colour _ := A
  kind := kind
  corner := rectCorner T
  base := rectBase T
  height := rectHeight T
  core r := straightLine T r.1
  legs := straightLegs T σ
  morph c := Arrow.mk (T.morph c)
  morph_left c := congrArg _ (map_colour_straightLegs T σ c false).symm
  morph_right c := congrArg _ (map_colour_straightLegs T σ c true).symm
  positive c := by
    obtain ⟨-, h, -, h'⟩ := T.rect_mem c
    simp only [area, rectBase, rectHeight]
    simpa using mul_pos (sub_pos.2 h) (sub_pos.2 h')
  square_mem c q hq := by
    rw [affineSquare_rectCorner]
    obtain ⟨h1, h2⟩ := rect_point_mem T c hq
    obtain ⟨h0, -, h3, -⟩ := T.rect_mem c
    refine hU ⟨?_, ?_⟩
    · simpa using And.intro (h0.le.trans h1.1) (h1.2.trans h3.le)
    · simpa using And.intro ((hrect c).1.trans h2.1) (h2.2.trans (hrect c).2)
  square_disjoint c c' hne := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    rw [affineSquare_rectCorner, affineSquare_rectCorner] at e
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    simp at e0 e1
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := rect_point_mem T c hq
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := rect_point_mem T c' hq'
    rcases T.rect_disjoint c c' hne with h | h | h | h <;> linarith
  core_smooth r := by
    have e : straightLine T r.1 = fun s => (!₂[T.place r.1, (T.levels r.1).1] : Plane) +
        s • !₂[0, (T.levels r.1).2 - (T.levels r.1).1] := by
      funext t
      ext i
      fin_cases i <;> simp [straightLine]
    rw [e]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  core_mem r s hs := by
    obtain ⟨h1, h2⟩ := straightLine_level_mem T r.1 hs
    refine hU ⟨?_, ?_⟩
    · simpa [straightLine] using Ioo_subset_Icc_self (T.place_mem r.1)
    · simpa [straightLine] using And.intro ((hline r).1.trans h1) (h2.trans (hline r).2)
  core_regular r s hs := by
    rw [(hasDerivAt_straightLine T r.1 s).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)]
    intro h
    have := congrArg (fun z : Plane => z 1) h
    simp at this
    linarith [T.levels_lt r.1]
  core_injective r r' s _ s' _ e := by
    have e0 := congrArg (fun z : Plane => z 0) e
    simp [straightLine] at e0
    obtain rfl : r = r' := Subtype.ext (T.place_injective e0)
    have e1 := congrArg (fun z : Plane => z 1) e
    simp [straightLine] at e1
    rcases e1 with h | h
    · exact ⟨rfl, h⟩
    · linarith [T.levels_lt r.1]
  core_square r c s hs q hq e := by
    rw [affineSquare_rectCorner] at e
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    simp [straightLine] at e0 e1
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := rect_point_mem T c hq
    obtain ⟨l1, l2⟩ := straightLine_level_mem T r.1 hs
    have hd := sub_pos.2 (T.levels_lt r.1)
    have hb := sub_pos.2 (T.rect_mem c).2.2.2
    rcases T.apart r.1 c with hm | hm | hm | hm | hm | hm
    · have h := (T.below_end c r.1 hm).1
      refine ⟨false, (mem_map_slotLeg_iff T σ hσ).2 hm, ?_, ?_⟩
      · show s = 1
        exact mul_right_cancel₀ hd.ne' (by linarith : s * _ = 1 * _)
      · show q.2 = 0
        exact mul_right_cancel₀ hb.ne' (by linarith : q.2 * _ = 0 * _)
    · have h := (T.above_end c r.1 hm).1
      refine ⟨true, (mem_map_slotLeg_iff T σ hσ).2 hm, ?_, ?_⟩
      · show s = 0
        exact mul_right_cancel₀ hd.ne' (by linarith : s * _ = 0 * _)
      · show q.2 = 1
        exact mul_right_cancel₀ hb.ne' (by linarith : q.2 * _ = 1 * _)
    all_goals exfalso; linarith
  pt_mem j := by
    obtain ⟨c, hc⟩ := hup j
    obtain ⟨h1, -⟩ := T.above_end c _ hc
    rw [hpt]
    refine hU ⟨?_, ?_⟩
    · simpa using Ioo_subset_Icc_self (T.place_mem (σ j))
    · have := (T.rect_mem c).2.2.2
      simpa [h1] using And.intro (by linarith [(hrect c).1] : (0 : ℝ) ≤ _) (hrect c).2
  core_pt r j s _ e := by
    rw [hpt] at e
    have e0 := congrArg (fun z : Plane => z 0) e
    simp [straightLine] at e0
    exact r.2 ⟨j, (T.place_injective e0).symm⟩
  legs_nodup c top := by
    refine List.Nodup.map (LeftInverse.injective (elim_slotLeg T σ)) ?_
    cases top
    exacts [T.sketch.below_nodup c, T.sketch.above_nodup c]
  legs_unique c c' top x hx hx' := by
    rw [straightLegs, mem_map_slotLeg_iff T σ hσ] at hx hx'
    cases top
    exacts [T.sketch.below_unique hx hx', T.sketch.above_unique hx hx']
  legs_out c top j h := by
    rw [straightLegs, mem_map_slotLeg_iff T σ hσ] at h
    cases top
    · exact absurd h (hfree j c)
    · rfl
  slot_leg j := by
    obtain ⟨c, hc⟩ := hup j
    exact ⟨c, (mem_map_slotLeg_iff T σ hσ).2 hc⟩
  legs_attached c top := by
    have hw := sub_pos.2 (T.rect_mem c).2.1
    have hb := sub_pos.2 (T.rect_mem c).2.2.2
    have hspec : ∀ r ∈ cond top (T.above c) (T.below c),
        (cond top (T.levels r).1 (T.levels r).2) = cond top (T.rect c).2.2 (T.rect c).2.1 ∧
          T.place r ∈ Ioo (T.rect c).1.1 (T.rect c).1.2 := by
      cases top
      exacts [fun r hr => T.below_end c r hr, fun r hr => T.above_end c r hr]
    refine ⟨(cond top (T.above c) (T.below c)).map fun r =>
      (T.place r - (T.rect c).1.1) / ((T.rect c).1.2 - (T.rect c).1.1), ?_, fun x hx => ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      cases top
      exacts [(T.below_sorted c).imp fun h => div_lt_div_of_pos_right (sub_lt_sub_right h _) hw,
        (T.above_sorted c).imp fun h => div_lt_div_of_pos_right (sub_lt_sub_right h _) hw]
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, h1, h2⟩ := hspec r hr
      exact ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩
    · rw [straightLegs, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same]
      intro r hr
      have hl := (hspec r hr).1
      have hpnt : affineSquare (rectCorner T c) (rectBase T c) (rectHeight T c)
          ((T.place r - (T.rect c).1.1) / ((T.rect c).1.2 - (T.rect c).1.1), level top) =
            !₂[T.place r, cond top (T.rect c).2.2 (T.rect c).2.1] := by
        rw [affineSquare_rectCorner]
        dsimp only
        rw [div_mul_cancel₀ _ hw.ne']
        cases top <;> simp [level]
      have hr' := elim_slotLeg T σ r
      revert hr'
      rcases slotLeg T σ r with i | j
      · rintro (rfl : i.1 = r)
        simp only [Sum.elim_inl]
        refine ⟨?_, 0, ((T.levels i.1).2 - (T.levels i.1).1) / ((T.rect c).2.2 - (T.rect c).2.1),
          div_pos (sub_pos.2 (T.levels_lt i.1)) hb, ?_⟩
        · rw [hpnt, ← hl]
          cases top <;> simp [straightLine, level]
        · rw [(hasDerivAt_straightLine T i.1 _).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc zero_lt_one _ (by cases top <;> simp [level]))]
          ext l
          cases top <;> fin_cases l <;>
            simp [outward, rectBase, rectHeight, div_mul_cancel₀ _ hb.ne']
      · rintro (rfl : σ j = r)
        simp only [Sum.elim_inr]
        cases top
        · exact absurd hr (hfree j c)
        refine ⟨by rw [hpnt, hpt]; simpa using hl, 0, ((T.rect c).2.2 - (T.rect c).2.1)⁻¹,
          inv_pos.2 hb, ?_⟩
        ext l
        fin_cases l <;> simp [outward, rectBase, rectHeight, inv_mul_cancel₀ hb.ne']

end Straight

section Bubble

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

/-- The kind of a rectangle of the bubble. -/
def bubbleKind (Y : WorldSheet k A) : BubbleCoupon → CouponKind Y
  | .fanLeft => .vertex
  | .fanRight => .vertex
  | .inner => .edge
  | .outer => .edge

/-- The two lines which leave a bubble. -/
def bubbleLegs : Fin 2 → BubbleRibbon :=
  ![.left, .right]

/-- The starts of the lines which leave a bubble. -/
def bubbleSlot : Fin 2 → Plane :=
  ![!₂[1 / 3, 3 / 20], !₂[2 / 3, 2 / 5]]

/-- The two lines are distinct. -/
theorem bubbleLegs_injective : Injective bubbleLegs := fun i j h => by
  fin_cases i <;> fin_cases j <;> first | rfl | simp [bubbleLegs] at h

variable (Y) in
/-- The bubble as a part of the plane. -/
def bubblePlanePart {U : Set Plane} (hU : contentBox ⊆ U) :
    PlanePart Y U 1 2 bubbleSlot (fun _ => !₂[0, 1]) (fun _ => true) (fun _ => A) :=
  straightPart (bubbleContent A) bubbleLegs (bubbleKind Y) bubbleLegs_injective
    (fun j => by
      fin_cases j
      · exact ⟨BubbleCoupon.fanLeft, by simp [bubbleLegs]⟩
      · exact ⟨BubbleCoupon.fanRight, by simp [bubbleLegs]⟩)
    (fun j c => by fin_cases j <;> cases c <;> simp [bubbleLegs])
    (fun j => by fin_cases j <;> simp [bubbleLegs, bubbleSlot])
    (fun c => by cases c <;> norm_num)
    (fun r => by
      obtain ⟨r, hr⟩ := r
      cases r
      all_goals first
        | exact absurd ⟨0, rfl⟩ hr
        | exact absurd ⟨1, rfl⟩ hr
        | norm_num)
    hU

variable {Φ : Plane → Y.carrier} {U : Set Plane} (h : IsDrawingMap Φ U) (hU : contentBox ⊆ U)
  (hpos : ∀ z ∈ U, ∀ a b : Plane, 0 < area a b →
    IsPositivePair Y.orientation (Φ z) (drawDeriv Φ U z a) (drawDeriv Φ U z b))
  (hint : MapsTo Φ contentBox ((𝓡∂ 2).interior Y.carrier))

/-- **The bubble of a seam drawn on a world sheet.** -/
def bubblePart : LocalPart Y 2 (fun j => Φ (bubbleSlot j))
    (fun j => drawDeriv Φ U (bubbleSlot j) !₂[0, 1]) (fun _ => true) (fun _ => A) :=
  (bubblePlanePart Y hU).toLocalPart h (fun z hz a b hab => hpos z hz a b (by simpa using hab))
    fun c _ hq => hint ((bubblePlanePart Y (subset_refl contentBox)).square_mem c hq)

/-- The legs are those of the rectangles. -/
theorem mem_bubblePart_legs (c : BubbleCoupon) (top : Bool)
    (x : InnerRibbon (bubbleContent A) bubbleLegs ⊕ Fin 2) :
    x ∈ (bubblePart h hU hpos hint).legs c top ↔
      Sum.elim Subtype.val bubbleLegs x ∈
        cond top ((bubbleContent A).above c) ((bubbleContent A).below c) :=
  mem_map_slotLeg_iff (bubbleContent A) bubbleLegs bubbleLegs_injective

/-- **The coupons leg by leg**: at a vertex three lines start, in an edge two end. -/
theorem bubblePart_legs_cases (c : BubbleCoupon) :
    ((bubblePart h hU hpos hint).kind c = .vertex ∧
        (bubblePart h hU hpos hint).legs c false = [] ∧
        ((bubblePart h hU hpos hint).legs c true).length = 3 ∧
        (bubblePart h hU hpos hint).morph c = Arrow.mk (vertexMorphism A)) ∨
      ((bubblePart h hU hpos hint).kind c = .edge ∧
        ((bubblePart h hU hpos hint).legs c false).length = 2 ∧
        (bubblePart h hU hpos hint).legs c true = [] ∧
        (bubblePart h hU hpos hint).morph c = Arrow.mk (edgeMorphism A)) := by
  cases c
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

/-- An inner ribbon runs from a vertex to an edge. -/
theorem bubblePart_inner_legs (r : InnerRibbon (bubbleContent A) bubbleLegs) :
    (∃ c, (bubblePart h hU hpos hint).kind c = .vertex ∧
        Sum.inl r ∈ (bubblePart h hU hpos hint).legs c true) ∧
      ∃ c, (bubblePart h hU hpos hint).kind c = .edge ∧
        Sum.inl r ∈ (bubblePart h hU hpos hint).legs c false := by
  have key : ∀ r' : BubbleRibbon, r' ∉ range bubbleLegs →
      (∃ c, bubbleKind Y c = .vertex ∧ r' ∈ (bubbleContent A).above c) ∧
        ∃ c, bubbleKind Y c = .edge ∧ r' ∈ (bubbleContent A).below c := by
    intro r' hr
    cases r'
    · exact absurd ⟨0, rfl⟩ hr
    · exact ⟨⟨.fanLeft, rfl, by simp⟩, .outer, rfl, by simp⟩
    · exact ⟨⟨.fanLeft, rfl, by simp⟩, .inner, rfl, by simp⟩
    · exact ⟨⟨.fanRight, rfl, by simp⟩, .inner, rfl, by simp⟩
    · exact ⟨⟨.fanRight, rfl, by simp⟩, .outer, rfl, by simp⟩
    · exact absurd ⟨1, rfl⟩ hr
  obtain ⟨⟨c, hc, hr⟩, c', hc', hr'⟩ := key r.1 r.2
  exact ⟨⟨c, hc, (mem_bubblePart_legs h hU hpos hint c true _).2 hr⟩,
    c', hc', (mem_bubblePart_legs h hU hpos hint c' false _).2 hr'⟩

variable [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- **The part is connected.** -/
theorem isPreconnected_image_bubblePart :
    IsPreconnected (bubblePart h hU hpos hint).image := by
  set L := bubblePart h hU hpos hint
  have hsq : ∀ c, IsPreconnected (L.plaque c '' unitSquare) := fun c =>
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ (L.plaque_smooth c).continuousOn
  have hcr : ∀ r, IsPreconnected (L.core r '' Icc 0 1) := fun r =>
    isPreconnected_Icc.image _ (L.core_smooth r).continuousOn
  have hmeet : ∀ r c top, Sum.inl r ∈ L.legs c top →
      (L.plaque c '' unitSquare ∩ L.core r '' Icc 0 1).Nonempty := fun r c top hr => by
    obtain ⟨xs, -, hxs, hf⟩ := L.legs_attached c top
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hr
    have hi' : i < xs.length := hf.length_eq ▸ hi
    have hat := (List.forall₂_iff_get.1 hf).2 i hi hi'
    simp only [List.get_eq_getElem, hget, Sum.elim_inl] at hat
    exact ⟨_, ⟨_, ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem hi')),
      by cases top <;> simp [level]⟩, rfl⟩, level (!top), by cases top <;> simp [level],
      congrArg Prod.fst hat.1⟩
  let ol : InnerRibbon (bubbleContent A) bubbleLegs :=
    ⟨.outerLeft, by rintro ⟨j, hj⟩; fin_cases j <;> simp [bubbleLegs] at hj⟩
  let il : InnerRibbon (bubbleContent A) bubbleLegs :=
    ⟨.innerLeft, by rintro ⟨j, hj⟩; fin_cases j <;> simp [bubbleLegs] at hj⟩
  let ir : InnerRibbon (bubbleContent A) bubbleLegs :=
    ⟨.innerRight, by rintro ⟨j, hj⟩; fin_cases j <;> simp [bubbleLegs] at hj⟩
  let or' : InnerRibbon (bubbleContent A) bubbleLegs :=
    ⟨.outerRight, by rintro ⟨j, hj⟩; fin_cases j <;> simp [bubbleLegs] at hj⟩
  have leg : ∀ (r : InnerRibbon (bubbleContent A) bubbleLegs) (c : BubbleCoupon) (top : Bool),
      r.1 ∈ cond top ((bubbleContent A).above c) ((bubbleContent A).below c) →
        (L.plaque c '' unitSquare ∩ L.core r '' Icc 0 1).Nonempty := fun r c top hr =>
    hmeet r c top ((mem_bubblePart_legs h hU hpos hint c top _).2 hr)
  have h1 := (hsq BubbleCoupon.fanLeft).union' (leg il .fanLeft true (by simp [il])) (hcr il)
  have h2 := h1.union' ((leg il .inner false (by simp [il])).mono fun x hx =>
    ⟨Or.inr hx.2, hx.1⟩) (hsq BubbleCoupon.inner)
  have h3 := h2.union' ((leg ir .inner false (by simp [ir])).mono fun x hx =>
    ⟨Or.inr hx.1, hx.2⟩) (hcr ir)
  have h4 := h3.union' ((leg ir .fanRight true (by simp [ir])).mono fun x hx =>
    ⟨Or.inr hx.2, hx.1⟩) (hsq BubbleCoupon.fanRight)
  have h5 := h4.union' ((leg ol .fanLeft true (by simp [ol])).mono fun x hx =>
    ⟨Or.inl (Or.inl (Or.inl (Or.inl hx.1))), hx.2⟩) (hcr ol)
  have h6 := h5.union' ((leg ol .outer false (by simp [ol])).mono fun x hx =>
    ⟨Or.inr hx.2, hx.1⟩) (hsq BubbleCoupon.outer)
  have h7 := h6.union' ((leg or' .outer false (by simp [or'])).mono fun x hx =>
    ⟨Or.inr hx.1, hx.2⟩) (hcr or')
  convert h7 using 1
  ext x
  constructor
  · rintro (hx | hx) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    · cases i
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
      · exact Or.inl (Or.inr hi)
    · obtain ⟨r, hr⟩ := i
      cases r
      · exact absurd ⟨0, rfl⟩ hr
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))
      · exact Or.inr hi
      · exact absurd ⟨1, rfl⟩ hr
  · rintro (((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx)
    exacts [Or.inl (mem_iUnion.2 ⟨.fanLeft, hx⟩), Or.inr (mem_iUnion.2 ⟨il, hx⟩),
      Or.inl (mem_iUnion.2 ⟨.inner, hx⟩), Or.inr (mem_iUnion.2 ⟨ir, hx⟩),
      Or.inl (mem_iUnion.2 ⟨.fanRight, hx⟩), Or.inr (mem_iUnion.2 ⟨ol, hx⟩),
      Or.inl (mem_iUnion.2 ⟨.outer, hx⟩), Or.inr (mem_iUnion.2 ⟨or', hx⟩)]

end Bubble

end FieldTheoryResults.RTDefect

end
