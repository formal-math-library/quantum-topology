/-
The drawing of the ribbons of a gluing cobordism.
-/
import Canon.Lemmas.CGP.CylinderCobordism
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.PositiveLoop
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Arch
import Canon.Lemmas.RibbonGraph.Juxtaposition

/-!
# The drawing of the ribbons of a gluing cobordism

Vertical strands over the marked points off the centres and, for each pair of caps, two strands
along an arch over the column of its lower centre which end at a coupon on the rising leg.

## Main definitions

* `DefectTQFT.FRS.CapLayout`: columns and scales of the framings for the pairs.
* `DefectTQFT.FRS.CapLayout.diagram`: the drawing.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Function
open CGP (tube tubeCentre tubeWidth)
open DGGPR.Spanning (arcEnd endHeight)
open scoped ContDiff Topology Manifold

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {n : ℕ}

/-- The data of a drawing of the pairs: the column of each lower centre, the lengths of the
framings of the centres and the width of the coupons. -/
structure CapLayout (P : ArcPairs S) (D : MarkTubes S n) where
  /-- The column of the lower centre of a pair. -/
  col : Fin P.num → Fin n
  mark_col : ∀ j, (D.mark (col j)).pt = P.cap j false (pole false)
  /-- The length of the framing of a centre, against the image of `(0, 1, 0)`. -/
  scale : Fin P.num → Bool → ℝ
  scale_pos : ∀ j b, 0 < scale j b
  /-- The width of the coupons. -/
  width : ℝ
  width_pos : 0 < width
  width_lt_one : width < 1

namespace CapLayout

variable {P : ArcPairs S} {D : MarkTubes S n} (L : CapLayout P D)

theorem pole_mem_hemisphere (b : Bool) : pole b ∈ hemisphere b := by
  cases b <;> simp [hemisphere, roundSphere, pole]

theorem injective_col : Function.Injective L.col := fun j k h =>
  (P.cap_injective j k false false _ _ (pole_mem_hemisphere false) (pole_mem_hemisphere false)
    (by rw [← L.mark_col, ← L.mark_col, h])).1

theorem mark_col_mem_centres (j : Fin P.num) : (D.mark (L.col j)).pt ∈ P.centres :=
  ⟨(j, false), (L.mark_col j).symm⟩

/-- The marked points off the centres, and the two ribbons of each pair. -/
abbrev Ribbon (_L : CapLayout P D) : Type :=
  {i : Fin n // (D.mark i).pt ∉ P.centres} ⊕ (Fin P.num × Bool)

/-- The numbering of the ribbons. -/
def number : L.Ribbon ≃ Fin (Nat.card L.Ribbon) :=
  Finite.equivFin _

/-- The length of the framing along an arch. -/
def scaleAt (j : Fin P.num) (s : ℝ) : ℝ :=
  L.scale j false + (L.scale j true - L.scale j false) * smoothStep (1 / 3) (2 / 3) s

/-- The parameter of the arch along a ribbon of a pair. -/
def param (b : Bool) (s : ℝ) : ℝ :=
  if b then couponBase true + (1 - couponBase true) * s else couponBase false * s

/-- The rate of the parameter of the arch along a ribbon of a pair. -/
def rate (b : Bool) : ℝ :=
  if b then 1 - couponBase true else couponBase false

/-- The curve of a ribbon. -/
def curve : L.Ribbon → ℝ → ℝ × ℝ × ℝ
  | Sum.inl i, s => ((tubeCentre n i.1).1, (tubeCentre n i.1).2, s)
  | Sum.inr (j, b), s => archPoint n (L.col j) (param b s, 0, 0)

/-- The framing of a ribbon. -/
def normal : L.Ribbon → ℝ → ℝ × ℝ × ℝ
  | Sum.inl i, _ => ((D.frame i.1).1, (D.frame i.1).2, 0)
  | Sum.inr (j, b), s => -L.scaleAt j (param b s) • archNormal n (param b s)

/-- The direction of a ribbon. -/
def direction : L.Ribbon → Bool
  | Sum.inl i => (D.mark i.1).positive
  | Sum.inr (_, b) => b

/-- The colour of a ribbon. -/
def colour : L.Ribbon → C
  | Sum.inl i => (D.mark i.1).colour
  | Sum.inr (j, b) => P.colour j b

/-- The coupon of a pair. -/
def square (j : Fin P.num) (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  archPoint n (L.col j)
    (couponBase false + (couponBase true - couponBase false) * x.2, L.width * (x.1 - 1 / 2), 0)

theorem scaleAt_pos (j : Fin P.num) (s : ℝ) : 0 < L.scaleAt j s := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) s
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) s
  simp only [scaleAt]
  rcases h1.eq_or_lt with e | e
  · rw [e]
    linarith [L.scale_pos j true]
  · nlinarith [mul_pos (sub_pos.2 e) (L.scale_pos j false),
      mul_nonneg h0 (L.scale_pos j true).le]

theorem rate_pos (b : Bool) : 0 < rate b := by
  obtain ⟨h1, h2, h3⟩ := couponBase_bounds
  cases b <;> simp [rate] <;> linarith

theorem hasDerivAt_param (b : Bool) (s : ℝ) : HasDerivAt (param b) (rate b) s := by
  cases b <;> simp only [rate, if_true, Bool.false_eq_true, if_false]
  · show HasDerivAt (fun t => couponBase false * t) (couponBase false) s
    simpa using (hasDerivAt_id s).const_mul (couponBase false)
  · show HasDerivAt (fun t => couponBase true + (1 - couponBase true) * t) (1 - couponBase true) s
    simpa using ((hasDerivAt_id s).const_mul (1 - couponBase true)).const_add (couponBase true)

theorem contDiff_param (b : Bool) : ContDiff ℝ ∞ (param b) := by
  cases b
  · exact contDiff_const.mul contDiff_id
  · exact contDiff_const.add (contDiff_const.mul contDiff_id)

theorem param_level_base (b : Bool) : param b (level (!b)) = couponBase b := by
  cases b <;> simp [param, level]

theorem param_mem {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    param b s ∈ Icc (0 : ℝ) 1 ∧
      (b = false → param b s ≤ couponBase false) ∧ (b = true → couponBase true ≤ param b s) := by
  obtain ⟨h1, h2, h3⟩ := couponBase_bounds
  cases b
  · have : param false s ≤ couponBase false := by
      simpa [param] using mul_le_of_le_one_right h1.le hs.2
    exact ⟨⟨by simpa [param] using mul_nonneg h1.le hs.1, by linarith⟩, fun _ => this, by simp⟩
  · have h0 := mul_le_of_le_one_right (show 0 ≤ 1 - couponBase true by linarith) hs.2
    have h4 := mul_nonneg (show 0 ≤ 1 - couponBase true by linarith) hs.1
    refine ⟨?_, by simp, fun _ => ?_⟩ <;> simp [param]
    · constructor <;> linarith
    · linarith

theorem param_injective (b : Bool) : Function.Injective (param b) := by
  have := rate_pos b
  cases b <;> simp [rate] at this <;> intro x y h <;> simp [param] at h
  · exact h.resolve_right this.ne'
  · rcases h with h | h
    · exact h
    · linarith

theorem square_eq (j : Fin P.num) {x : ℝ × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1) :
    L.square j x = ((tubeCentre n (L.col j)).1 + tubeWidth n * (L.width * (x.1 - 1 / 2)),
      (tubeCentre n (L.col j)).2 + tubeWidth n * (0 - 1 / 4),
      couponBase false + (couponBase true - couponBase false) * x.2) := by
  obtain ⟨h1, h2, h3⟩ := couponBase_bounds
  have := mul_le_of_le_one_right (show 0 ≤ couponBase true - couponBase false by linarith) hx.2
  exact archPoint_of_lt n _ (by linarith) _ _

theorem hasFDerivAt_square (j : Fin P.num) {x : ℝ × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (L.square j)
      ((tubeWidth n • L.width • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.prod (0 : ℝ × ℝ →L[ℝ] ℝ)
          ((couponBase true - couponBase false) • ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
  have h := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const (1 / 2)).const_mul
    L.width).const_mul (tubeWidth n) |>.const_add (tubeCentre n (L.col j)).1).prodMk
    ((hasFDerivAt_const ((tubeCentre n (L.col j)).2 + tubeWidth n * (0 - 1 / 4)) x).prodMk
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul
        (couponBase true - couponBase false)).const_add (couponBase false)))
  refine h.congr_of_eventuallyEq ?_
  have hlt : couponBase false + (couponBase true - couponBase false) * x.2 < 1 / 3 := by
    obtain ⟨h1, h2, h3⟩ := couponBase_bounds
    linarith [mul_le_of_le_one_right (show 0 ≤ couponBase true - couponBase false by linarith) hx.2]
  filter_upwards [(isOpen_lt (continuous_const.add (continuous_const.mul continuous_snd))
    continuous_const).mem_nhds hlt] with y hy
  exact archPoint_of_lt n _ hy _ _

theorem mem_tube_arch {j : Fin P.num} {p : ℝ} :
    ((archPoint n (L.col j) (p, 0, 0)).1, (archPoint n (L.col j) (p, 0, 0)).2.1) ∈
      tube n (L.col j) := by
  have hw := CGP.tubeWidth_pos n
  simp only [archPoint, DGGPR.Spanning.arcPoint_line, tubeMap, Prod.snd_add, Prod.fst_add,
    add_zero, DGGPR.Spanning.centreArc_fst, sub_self, mul_zero]
  refine ⟨by simpa using hw, ?_⟩
  simp only [DGGPR.Spanning.centreArc, arc, add_sub_cancel_left]
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) p
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) p
  rw [abs_mul, abs_of_pos hw]
  refine mul_lt_of_lt_one_right hw ?_
  rw [abs_lt]
  constructor <;> linarith

theorem mem_tube_square {j : Fin P.num} {x : ℝ × ℝ} (hx : x ∈ unitSquare) :
    ((L.square j x).1, (L.square j x).2.1) ∈ tube n (L.col j) := by
  have hw := CGP.tubeWidth_pos n
  rw [L.square_eq j hx.2]
  refine CGP.add_mem_tube (L.col j) ?_ ?_
  · rw [abs_mul, abs_of_pos hw, abs_mul, abs_of_pos L.width_pos]
    refine mul_lt_of_lt_one_right hw ?_
    have : |x.1 - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    nlinarith [L.width_pos, L.width_lt_one, abs_nonneg (x.1 - 1 / 2)]
  · rw [abs_mul, abs_of_pos hw]
    exact mul_lt_of_lt_one_right hw (by norm_num)

theorem inl_or_inr_of_mem_tube {k : L.Ribbon} {s : ℝ} {i : Fin n}
    (h : ((L.curve k s).1, (L.curve k s).2.1) ∈ tube n i) :
    (∃ hi, k = Sum.inl ⟨i, hi⟩) ∨ ∃ j b, k = Sum.inr (j, b) ∧ i = L.col j := by
  rcases k with i' | ⟨j, b⟩
  · obtain rfl := CGP.eq_of_mem_tube h (CGP.tubeCentre_mem_tube n i'.1)
    exact Or.inl ⟨i'.2, rfl⟩
  · exact Or.inr ⟨j, b, rfl, CGP.eq_of_mem_tube h L.mem_tube_arch⟩

/-- The point of a face under or over a ribbon that ends there. -/
def endPoint (k : L.Ribbon) (top : Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  match k with
  | Sum.inl i => D.endPoint i.1
  | Sum.inr (j, b) => if top then D.endPoint (L.col j) else
      (((tubeCentre n (L.col j)).1, (tubeCentre n (L.col j)).2 +
        tubeWidth n * (endHeight b - 1 / 2)),
        (0, outward b * (L.scale j b * tubeWidth n)), P.colour j b, false)

theorem endPoint_mem_tube (k : L.Ribbon) (top : Bool) :
    (L.endPoint k top).1 ∈
      tube n (match k with | Sum.inl i => i.1 | Sum.inr (j, _) => L.col j) := by
  rcases k with i | ⟨j, b⟩
  · exact CGP.tubeCentre_mem_tube n i.1
  · cases top
    · have hw := CGP.tubeWidth_pos n
      have := CGP.add_mem_tube (L.col j) (a := 0) (b := tubeWidth n * (endHeight b - 1 / 2))
        (by simpa using hw) (by
          rw [abs_mul, abs_of_pos hw]
          refine mul_lt_of_lt_one_right hw ?_
          cases b <;> norm_num [endHeight])
      simpa [endPoint] using this
    · exact CGP.tubeCentre_mem_tube n _

theorem eq_of_endPoint_eq {k l : L.Ribbon} (h : (L.endPoint k false).1 = (L.endPoint l false).1) :
    k = l := by
  have hm := CGP.eq_of_mem_tube (L.endPoint_mem_tube k false)
    (h ▸ L.endPoint_mem_tube l false)
  rcases k with i | ⟨j, b⟩ <;> rcases l with i' | ⟨j', b'⟩ <;> simp only at hm
  · rw [Subtype.ext hm]
  · exact absurd (hm ▸ L.mark_col_mem_centres j') i.2
  · exact absurd (hm ▸ L.mark_col_mem_centres j) i'.2
  · obtain rfl := L.injective_col hm
    have hw := (CGP.tubeWidth_pos n).ne'
    cases b <;> cases b' <;> simp_all [endPoint, endHeight]
    all_goals norm_num at h

theorem openSquare_of_tube {q : ℝ × ℝ} {i : Fin n} (hq : q ∈ tube n i) : q ∈ openSquare := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 := abs_lt.1 hq.1
  have h2 := abs_lt.1 hq.2
  have hw : tubeWidth n ≤ 1 / 2 ∧ tubeWidth n * (n + 1) = 1 / 2 := by
    refine ⟨?_, ?_⟩ <;> simp only [CGP.tubeWidth]
    · rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    · field_simp
  have e1 : (tubeCentre n i).1 * (n + 1) = (i : ℕ) + 1 := by
    simp only [tubeCentre]
    field_simp
  have e2 : (tubeCentre n i).2 = 1 / 2 := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · by_contra hc
    nlinarith [not_lt.1 hc]
  · by_contra hc
    nlinarith [not_lt.1 hc]
  · linarith
  · linarith

/-- The points under the ribbons. -/
def bottom : Boundary C where
  pts := range fun k => L.endPoint k false
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨k, rfl⟩
    exact openSquare_of_tube (L.endPoint_mem_tube k false)
  framing_ne_zero := by
    rintro _ ⟨i | ⟨j, b⟩, rfl⟩
    · exact D.frame_ne_zero i.1
    · intro h
      have h' := congrArg Prod.snd h
      simp [endPoint, (L.scale_pos j b).ne', (CGP.tubeWidth_pos n).ne'] at h'
      cases b <;> simp [outward] at h'
  position_injective := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h
    rw [L.eq_of_endPoint_eq h]

/-- The points over the ribbons. -/
def top (_L : CapLayout P D) : Boundary C where
  pts := range fun i : {i : Fin n // (D.mark i).pt ∉ P.centres} => D.endPoint i.1
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact CGP.tubeCentre_mem_openSquare n i.1
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    exact D.frame_ne_zero i.1
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ h
    rw [Subtype.ext (CGP.eq_of_mem_tube (CGP.tubeCentre_mem_tube n i.1)
      (show tubeCentre n i.1 ∈ tube n i'.1 from
        (show tubeCentre n i.1 = tubeCentre n i'.1 from h) ▸ CGP.tubeCentre_mem_tube n i'.1))]

/-- The ribbon graph of the drawing. -/
abbrev ribbonGraph : RibbonGraphB where
  ribbons := Nat.card L.Ribbon
  coupons := P.num
  dir r := L.direction (L.number.symm r)
  annular _ := false
  legs c top := [(L.number (Sum.inr (c, top)), !top)]
  legs_nodup _ _ := List.nodup_singleton _
  legs_disjoint c top c' top' h := by
    intro x hx hx'
    rw [List.mem_singleton] at hx hx'
    subst hx
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq] at hx'
    exact h (Prod.ext hx'.1.1 hx'.1.2)
  annular_not_leg _ _ _ _ h := by simp at h

theorem baseColour_eq (c : Fin P.num) :
    L.ribbonGraph.baseColour (L.colour ∘ L.number.symm) c false = (P.colour c false)ᘁ ∧
      L.ribbonGraph.baseColour (L.colour ∘ L.number.symm) c true = P.colour c true := by
  constructor <;>
    simp [RibbonGraphB.baseColour, RibbonGraphB.tensorList, RibbonGraphB.legColour,
      RibbonGraphB.upward, direction]
  · exact congrArg (fun X : C => (Xᘁ : C)) (congrArg L.colour (L.number.symm_apply_apply _))
  · rfl

/-- The colours of the drawing. -/
def colouring : L.ribbonGraph.Colouring C where
  ribbon := L.colour ∘ L.number.symm
  coupon c := eqToHom (L.baseColour_eq c).1 ≫ P.coupon c ≫ eqToHom (L.baseColour_eq c).2.symm

theorem arrow_coupon (c : Fin P.num) :
    Arrow.mk (L.colouring.coupon c) = Arrow.mk (P.coupon c) :=
  arrow_mk_eqToHom_comp _ _ _

theorem isFree_iff (k : L.Ribbon) (e : Bool) :
    L.ribbonGraph.IsFree (L.number k, e) ↔ ∀ j b, k = Sum.inr (j, b) → e = b := by
  simp only [RibbonGraphB.IsFree, List.mem_singleton, Prod.mk.injEq, true_and,
    EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h j b hk => by
    by_contra hne
    exact h j b ⟨hk, Bool.eq_not.2 hne⟩, fun h j b hk => by simp [h j b hk.1] at hk⟩

/-- The end of an arch ribbon on the bottom face. -/
theorem curve_near_end (j : Fin P.num) (b : Bool) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level b),
      L.curve (Sum.inr (j, b)) s = ((L.endPoint (Sum.inr (j, b)) false).1.1,
        (L.endPoint (Sum.inr (j, b)) false).1.2, if b then 1 - param b s else param b s) ∧
      L.normal (Sum.inr (j, b)) s = ((L.endPoint (Sum.inr (j, b)) false).2.1.1,
        (L.endPoint (Sum.inr (j, b)) false).2.1.2, 0) := by
  have hc : ContinuousAt (param b) (level b) := (contDiff_param b).continuous.continuousAt
  have hS : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level b),
      (if b then 1 - param b s else param b s) < 1 / 4 := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact hc.eventually (Iio_mem_nhds (by simp [param, level]))
    · simp only [if_true]
      refine (continuousAt_const.sub hc).eventually (Iio_mem_nhds ?_)
      simp [param, level]
  filter_upwards [hS] with s hs
  have hw : (if b then 1 - param b s else param b s) < 1 / 3 := by linarith
  have harc : arcEnd false b (if b then 1 - param b s else param b s) 0 0 = (param b s, 0, 0) := by
    cases b <;> simp [arcEnd]
  refine ⟨?_, ?_⟩
  · show archPoint n (L.col j) (param b s, 0, 0) = _
    rw [← harc, archPoint_arcEnd n _ b hw]
    simp [endPoint]
  · have hd : deriv (DGGPR.Spanning.centreArc false) (param b s) = (0, 0, -outward b) := by
      rw [(hasDerivAt_arc false 0 _ (param b s)).deriv]
      cases b
      · have h3 : param false s < 1 / 3 := by simpa using hw
        rw [deriv_smoothStep_of_lt (a := 1 / 3) (b := 2 / 3) (by norm_num) h3,
          deriv_arcHeight_of_lt h3]
        simp [outward]
      · have h3 : 2 / 3 < param true s := by simp at hw; linarith
        rw [deriv_smoothStep_of_gt (a := 1 / 3) (b := 2 / 3) (by norm_num) h3,
          deriv_arcHeight_of_gt h3]
        simp [outward]
    have hsc : L.scaleAt j (param b s) = L.scale j b := by
      cases b
      · simp only [Bool.false_eq_true, if_false] at hw
        rw [scaleAt, smoothStep_of_le (by norm_num) hw.le, mul_zero, add_zero]
      · simp only [if_true] at hw
        rw [scaleAt, smoothStep_of_ge (by norm_num) (by linarith), mul_one, add_sub_cancel]
    simp only [normal, archNormal, hd, hsc, endPoint, Bool.false_eq_true, if_false]
    cases b <;> simp [outward]

theorem curve_level_false (j : Fin P.num) (b : Bool) :
    L.curve (Sum.inr (j, b)) (level b) = ((L.endPoint (Sum.inr (j, b)) false).1.1,
      (L.endPoint (Sum.inr (j, b)) false).1.2, 0) := by
  have h := ((L.curve_near_end j b).self_of_nhdsWithin (level_mem_Icc b)).1
  rw [h]
  cases b <;> simp [param, level]

/-- The ribbons meet nowhere. -/
theorem curve_injective {k l : L.Ribbon} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : L.curve k s = L.curve l t) : k = l ∧ s = t := by
  rcases k with i | ⟨j, b⟩
  · rcases L.inl_or_inr_of_mem_tube (k := l) (s := t) (i := i.1)
      (h ▸ CGP.tubeCentre_mem_tube n i.1) with
      ⟨_, rfl⟩ | ⟨j, _, _, e⟩
    · exact ⟨rfl, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h⟩
    · exact absurd (e ▸ L.mark_col_mem_centres j) i.2
  · rcases L.inl_or_inr_of_mem_tube (k := l) (s := t) (i := L.col j)
      (h ▸ L.mem_tube_arch) with ⟨hi, -⟩ | ⟨j', b', rfl, e⟩
    · exact absurd (L.mark_col_mem_centres j) hi
    obtain rfl := L.injective_col e
    have hp := archPoint_injOn n (L.col j) (param_mem hs).1 (param_mem ht).1 h
    obtain ⟨-, a0, a1⟩ := param_mem (b := b) hs
    obtain ⟨-, c0, c1⟩ := param_mem (b := b') ht
    have := couponBase_bounds.2.1
    cases b <;> cases b'
    · exact ⟨rfl, param_injective _ hp⟩
    · linarith [a0 rfl, c1 rfl]
    · linarith [a1 rfl, c0 rfl]
    · exact ⟨rfl, param_injective _ hp⟩

theorem curve_square {k : L.Ribbon} {c : Fin P.num} {s : ℝ} {x : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ unitSquare) (h : L.curve k s = L.square c x) :
    ∃ b, k = Sum.inr (c, b) ∧ s = level (!b) ∧ x.2 = level b := by
  rcases L.inl_or_inr_of_mem_tube (i := L.col c) (h ▸ L.mem_tube_square hx) with
    ⟨hi, -⟩ | ⟨j, b, rfl, e⟩
  · exact absurd (L.mark_col_mem_centres c) hi
  obtain rfl := L.injective_col e
  obtain ⟨h1, h2, h3⟩ := couponBase_bounds
  obtain ⟨hp, a0, a1⟩ := param_mem (b := b) hs
  set v := couponBase false + (couponBase true - couponBase false) * x.2
  have h4 := mul_le_of_le_one_right (show 0 ≤ couponBase true - couponBase false by linarith) hx.2.2
  have h5 := mul_nonneg (show 0 ≤ couponBase true - couponBase false by linarith) hx.2.1
  have hv : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsq : L.square c x = ((tubeCentre n (L.col c)).1 + tubeWidth n * (L.width * (x.1 - 1 / 2)),
      (tubeCentre n (L.col c)).2 + tubeWidth n * (0 - 1 / 4), v) := L.square_eq c hx.2
  have hx1 : (archPoint n (L.col c) (param b s, 0, 0)).1 = (tubeCentre n (L.col c)).1 := by
    simp [archPoint, tubeMap, DGGPR.Spanning.arcPoint]
  have hzero : L.width * (x.1 - 1 / 2) = 0 := by
    have e := congrArg Prod.fst (h.trans hsq)
    simp only [curve] at e
    rw [hx1] at e
    have := (CGP.tubeWidth_pos n).ne'
    simpa [this] using e
  have hpv : param b s = v := by
    refine archPoint_injOn n (L.col c) hp hv (h.trans ?_)
    show archPoint n (L.col c) (v, L.width * (x.1 - 1 / 2), 0) = _
    rw [hzero]
  refine ⟨b, rfl, param_injective b (?_ : param b s = param b (level (!b))), ?_⟩
  · rw [param_level_base]
    cases b
    · linarith [a0 rfl]
    · linarith [a1 rfl]
  · have hne : couponBase true - couponBase false ≠ 0 := by linarith
    refine mul_left_cancel₀ hne ?_
    cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true, mul_zero, mul_one]
    · linarith [a0 rfl]
    · linarith [a1 rfl]

/-- **The drawing.** -/
def diagram : Diagram L.bottom L.top where
  graph := L.ribbonGraph
  colouring := L.colouring
  strand r := L.curve (L.number.symm r)
  framing r := L.normal (L.number.symm r)
  plaque := L.square
  boundary_covered := by
    intro top a ha
    cases top
    · obtain ⟨i | ⟨j, b⟩, rfl⟩ := ha
      · exact ⟨(L.number (Sum.inl i), false), (L.isFree_iff _ _).2 (by simp),
          by simp [curve, level, endPoint, MarkTubes.endPoint]⟩
      · exact ⟨(L.number (Sum.inr (j, b)), b),
          (L.isFree_iff _ _).2 (by rintro _ _ ⟨⟩; rfl),
          by simpa [level] using L.curve_level_false j b⟩
    · obtain ⟨i, rfl⟩ := ha
      exact ⟨(L.number (Sum.inl i), true), (L.isFree_iff _ _).2 (by simp),
        by simp [curve, level, MarkTubes.endPoint]⟩
  plaque_upward c x hx := by
    rw [(L.hasFDerivAt_square c hx.2).fderiv]
    simp
    linarith [couponBase_bounds.2.1]
  strand_contDiff r := by
    rcases L.number.symm r with i | ⟨j, b⟩
    · exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    · exact (contDiff_archPoint n _).comp
        ((contDiff_param b).prodMk (contDiff_const.prodMk contDiff_const))
  framing_contDiff r := by
    rcases L.number.symm r with i | ⟨j, b⟩
    · exact contDiff_const
    · exact (((contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))).comp
        (contDiff_param b)).neg).smul ((contDiff_archNormal n).comp (contDiff_param b))
  plaque_contDiff c :=
    (contDiff_archPoint n _).comp ((contDiff_const.add (contDiff_const.mul contDiff_snd)).prodMk
      ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk contDiff_const))
  framing_independent r s _ := by
    rcases L.number.symm r with i | ⟨j, b⟩
    · have hd : HasDerivAt (L.curve (Sum.inl i)) (0, 0, 1) s :=
        (hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk (hasDerivAt_id s))
      rw [hd.deriv, LinearIndependent.pair_iff]
      intro a b h
      simp [normal, Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h3, ?_⟩
      by_contra hb
      exact D.frame_ne_zero i.1
        (Prod.ext (h1.resolve_left hb) (h2.resolve_left hb))
    · have hd : HasDerivAt (L.curve (Sum.inr (j, b)))
          (rate b • deriv (fun t => archPoint n (L.col j) (t, 0, 0)) (param b s)) s :=
        HasDerivAt.scomp (g₁ := fun t => archPoint n (L.col j) (t, 0, 0)) s
          ((((contDiff_archPoint n (L.col j)).comp
            (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), (0 : ℝ)))))).differentiable
              (by simp) (param b s)).hasDerivAt) (hasDerivAt_param b s)
      rw [hd.deriv]
      exact linearIndependent_arch n (L.col j) _ (rate_pos b).ne'
        (neg_ne_zero.2 (L.scaleAt_pos j _).ne')
  plaque_immersion c x hx := by
    rw [(L.hasFDerivAt_square c hx.2).fderiv]
    intro y z e
    simp [L.width_pos.ne', (CGP.tubeWidth_pos n).ne',
      sub_ne_zero.2 couponBase_bounds.2.1.ne'] at e
    exact Prod.ext e.1 e.2
  annular_periodic _ h := by simp at h
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨h1, h2⟩ := L.curve_injective hs hs' h
    exact ⟨L.number.symm.injective h1, Or.inl h2⟩
  plaque_injective c c' x x' hx hx' h := by
    obtain rfl := L.injective_col
      (CGP.eq_of_mem_tube (L.mem_tube_square hx) (h ▸ L.mem_tube_square hx'))
    rw [L.square_eq c hx.2, L.square_eq c hx'.2] at h
    simp [L.width_pos.ne', (CGP.tubeWidth_pos n).ne',
      sub_ne_zero.2 couponBase_bounds.2.1.ne'] at h
    exact ⟨rfl, Prod.ext h.1 h.2⟩
  strand_plaque r c s x hs hx h := by
    obtain ⟨b, hk, h1, h2⟩ := L.curve_square hs hx h
    exact ⟨!b, b, by simp [← hk], h1, h2⟩
  legs_attached c top := by
    refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
      by simp; norm_num, List.Forall₂.cons ?_ .nil⟩
    simp only [Equiv.symm_apply_apply]
    obtain ⟨h1, h2, h3⟩ := couponBase_bounds
    have hp : param top (level (!top)) = couponBase top := param_level_base top
    have hlt : couponBase top < 1 / 3 := by cases top <;> linarith
    have hq := L.hasFDerivAt_square c (x := ((1 / 2 : ℝ), level top))
      (level_mem_Icc top)
    have hcurve : L.curve (Sum.inr (c, top)) =ᶠ[𝓝 (level (!top))] fun s =>
        ((tubeCentre n (L.col c)).1 + tubeWidth n * 0,
          (tubeCentre n (L.col c)).2 + tubeWidth n * (0 - 1 / 4), param top s) := by
      filter_upwards [(contDiff_param top).continuous.continuousAt.eventually
        (Iio_mem_nhds (show param top (level (!top)) < 1 / 3 by rwa [hp]))] with s hs
      exact archPoint_of_lt n _ hs _ _
    have hd : deriv (L.curve (Sum.inr (c, top))) (level (!top)) = (0, 0, rate top) := by
      rw [hcurve.deriv_eq]
      exact ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_param top _))).deriv
    refine ⟨?_, ⟨0, rate top / (couponBase true - couponBase false),
      div_pos (rate_pos top) (by linarith), ?_⟩, ?_⟩
    · rw [hcurve.self_of_nhds, L.square_eq c (x := ((1 / 2 : ℝ), level top)) (level_mem_Icc top)]
      simp only [hp]
      cases top <;> simp [level]
    · rw [hd, hq.fderiv]
      have hne : couponBase true - couponBase false ≠ 0 := by linarith
      cases top <;> simp [outward, div_mul_cancel₀ _ hne]
    · rw [hq.fderiv]
      have hn : L.normal (Sum.inr (c, top)) (level (!top)) =
          (0, -(L.scaleAt c (couponBase top) * tubeWidth n), 0) := by
        show -L.scaleAt c (param top (level (!top))) • archNormal n (param top (level (!top))) = _
        rw [hp, archNormal, (hasDerivAt_arc false 0 _ (couponBase top)).deriv,
          deriv_smoothStep_of_lt (a := 1 / 3) (b := 2 / 3) (by norm_num) hlt,
          deriv_arcHeight_of_lt hlt]
        simp [outward]
      rw [hn]
      simp [det3]
      have := L.scaleAt_pos c (couponBase top)
      have := CGP.tubeWidth_pos n
      have := L.width_pos
      have : 0 < couponBase true - couponBase false := by linarith
      positivity
  strand_mem_openCube r s hs hfree := by
    obtain ⟨k, rfl⟩ := L.number.surjective r
    simp only [Equiv.symm_apply_apply]
    rcases k with i | ⟨j, b⟩
    · have h0 : s ≠ 0 := by simpa [level] using hfree false ((L.isFree_iff _ _).2 (by simp))
      have h1 : s ≠ 1 := by simpa [level] using hfree true ((L.isFree_iff _ _).2 (by simp))
      exact ⟨CGP.tubeCentre_mem_openSquare n i.1, lt_of_le_of_ne hs.1 h0.symm,
        lt_of_le_of_ne hs.2 h1⟩
    · have hne : s ≠ level b := hfree b ((L.isFree_iff _ _).2 (by rintro _ _ ⟨⟩; rfl))
      obtain ⟨hp, a0, a1⟩ := param_mem (b := b) hs
      obtain ⟨h1, h2, h3⟩ := couponBase_bounds
      have hlvl : param b (level b) = level b := by cases b <;> simp [param, level]
      have hp' : param b s ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hp.1 fun e => ?_, lt_of_le_of_ne hp.2 fun e => ?_⟩
        · cases b
          · exact hne (param_injective _ (e.symm.trans (by simp [param, level])))
          · linarith [a1 rfl]
        · cases b
          · linarith [a0 rfl]
          · exact hne (param_injective _ (e.trans (by simp [param, level])))
      refine ⟨openSquare_of_tube L.mem_tube_arch, ?_⟩
      simp only [curve, archPoint, DGGPR.Spanning.arcPoint_line, tubeMap, Prod.snd_add, add_zero,
        DGGPR.Spanning.centreArc, arc]
      have := arcHeight_pos hp'
      have := arcHeight_le_half (param b s)
      simp [level, outward]
      constructor <;> linarith
  plaque_mem_openCube c x hx := by
    refine ⟨openSquare_of_tube (L.mem_tube_square hx), ?_⟩
    obtain ⟨h1, h2, h3⟩ := couponBase_bounds
    have := mul_nonneg (show 0 ≤ couponBase true - couponBase false by linarith) hx.2.1
    have := mul_le_of_le_one_right (show 0 ≤ couponBase true - couponBase false by linarith) hx.2.2
    rw [L.square_eq c hx.2]
    constructor <;> show _ < _ <;> linarith
  free_end := by
    rintro ⟨r, e⟩ hb
    obtain ⟨k, rfl⟩ := L.number.surjective r
    have hfree := (L.isFree_iff k e).1 hb
    rcases k with i | ⟨j, b⟩
    · cases e
      · refine ⟨false, _, ⟨Sum.inl i, rfl⟩,
          by simp [colouring, colour, endPoint, MarkTubes.endPoint],
          by simp [RibbonGraphB.upward, direction, endPoint, MarkTubes.endPoint], ?_, ?_,
          Eventually.of_forall fun s => ?_⟩
        · simp [curve, level, endPoint, MarkTubes.endPoint]
        · simp [normal, endPoint, MarkTubes.endPoint]
        · simp [curve, normal, endPoint, MarkTubes.endPoint]
      · refine ⟨true, _, ⟨i, rfl⟩, by simp [colouring, colour, MarkTubes.endPoint],
          by simp [RibbonGraphB.upward, direction, MarkTubes.endPoint], ?_, ?_,
          Eventually.of_forall fun s => ?_⟩
        · simp [curve, level, MarkTubes.endPoint]
        · simp [normal, MarkTubes.endPoint]
        · simp [curve, normal, MarkTubes.endPoint]
    · obtain rfl : e = b := hfree j b rfl
      obtain ⟨hc, hn⟩ := (L.curve_near_end j e).self_of_nhdsWithin (level_mem_Icc e)
      refine ⟨false, _, ⟨Sum.inr (j, e), rfl⟩, by simp [colouring, colour, endPoint],
        by simp [RibbonGraphB.upward, direction, endPoint], ?_, ?_, ?_⟩
      · simpa [level] using L.curve_level_false j e
      · simpa using hn
      · filter_upwards [L.curve_near_end j e] with s hs
        simp only [Equiv.symm_apply_apply]
        exact ⟨by rw [hs.1], by rw [hs.1], hs.2.trans hn.symm⟩

end CapLayout

end DefectTQFT.FRS

end
