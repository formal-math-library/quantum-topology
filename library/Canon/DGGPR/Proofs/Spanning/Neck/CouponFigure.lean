/-
The coupon with radial legs on a row of points, drawn in the cube and read in space.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.RowSphere
import Canon.DGGPR.Proofs.Spanning.Neck.SphereCut
import Canon.RibbonGraph.InManifold

/-!
# Coupons with radial legs

A row of coloured signed points is joined by straight vertical ribbons with the blackboard framing
to one coupon, above it (`out = false`) or below it (`out = true`).  The drawing is carried into
space by a cone over the plane `y = -1`, apex at the centre: the ribbons become the rays through
the points `(legPlace n j - 1 / 2, -1, 0)`, framed normally to the plane `z = 0`, and the coupon
lies in that plane in the unit ball.  These are the figures shown by the two balls of a cut
identity cylinder.

## Main definitions

* `DGGPR.Spanning.rowObj`: the object of a row.
* `DGGPR.Spanning.legDrawing`: the drawing in the cube.
* `DGGPR.Spanning.spaceCone`: the cone.
* `DGGPR.Spanning.capFigure`, `DGGPR.Spanning.cupFigure`: the figures of a coupon from, and to,
  the row, in the ball of radius four.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u}

/-- The half margin of the coupon. -/
def couponMargin (n : ℕ) : ℝ := 1 / (2 * (n + 1))

theorem couponMargin_pos (n : ℕ) : 0 < couponMargin n := by unfold couponMargin; positivity

theorem couponMargin_le (n : ℕ) : couponMargin n ≤ 1 / 2 := by
  unfold couponMargin
  rw [div_le_div_iff_of_pos_left one_pos (by positivity) two_pos]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem legPlace_mem_coupon (n : ℕ) (j : Fin n) :
    legPlace n j ∈ Ioo (couponMargin n) (1 - couponMargin n) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h' : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have e : couponMargin n = 1 / 2 / (n + 1) := by rw [div_div]; rfl
  constructor
  · rw [e, legPlace]
    exact div_lt_div_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]) hn
  · rw [e, legPlace, lt_sub_iff_add_lt, ← add_div, div_lt_one hn]
    linarith

/-- The points of a row on a face of the square, framed towards the front. -/
def rowBoundary (row : List (C × Bool)) : Boundary C where
  pts := range fun j : Fin row.length =>
    ((legPlace row.length j, 1 / 2), ((0, -1) : ℝ × ℝ), (row.get j).1, (row.get j).2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨j, rfl⟩
    exact ⟨legPlace_mem_Ioo _ j, by norm_num, by norm_num⟩
  framing_ne_zero := by
    rintro _ ⟨j, rfl⟩ h
    exact neg_ne_zero.2 (one_ne_zero (α := ℝ)) (congrArg Prod.snd h)
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [(strictMono_legPlace _).injective (congrArg Prod.fst h)]

/-- The row on the face `out`, nothing on the other face. -/
def faceBoundary (row : List (C × Bool)) (out top : Bool) : Boundary C :=
  if top = out then rowBoundary row else ⟨∅, finite_empty, fun _ h => h.elim, fun _ h => h.elim,
    fun _ h => h.elim⟩

/-- One coupon with a ribbon for every end of the row, attached by its base `!out`. -/
@[reducible] def legGraph (row : List (C × Bool)) (out : Bool) : RibbonGraphB where
  ribbons := row.length
  coupons := 1
  dir j := (row.get j).2
  annular _ := false
  legs _ top := if top = out then List.ofFn fun j => (j, !out) else []
  legs_nodup c top := by
    split_ifs
    · exact List.nodup_ofFn.2 fun i j h => congrArg Prod.fst h
    · exact List.nodup_nil
  legs_disjoint c top c' top' h := by
    by_cases h₁ : top = out
    · have h₂ : top' ≠ out := fun h₂ => h (Prod.ext (Subsingleton.elim _ _) (h₁.trans h₂.symm))
      simp [h₂]
    · simp [h₁]
  annular_not_leg _ _ _ _ h := by simp at h

/-- The height along a ribbon: from the coupon to the face `out`, upwards. -/
def legHeight (out : Bool) (s : ℝ) : ℝ :=
  if out then 1 / 4 + 3 / 4 * s else 3 / 4 * s

/-- The height of the base `q` of the coupon, a square between `1/8` and `1/4` (`out = true`) or
between `3/4` and `7/8`. -/
def couponHeight (out : Bool) (q : ℝ) : ℝ :=
  if out then 1 / 8 + q / 8 else 3 / 4 + q / 8

theorem legHeight_free (out : Bool) : legHeight out (level out) = level out := by
  cases out <;> norm_num [legHeight, level]

theorem legHeight_attached (out : Bool) :
    legHeight out (level !out) = couponHeight out (level out) := by
  cases out <;> norm_num [legHeight, couponHeight, level]

theorem legHeight_injective (out : Bool) : Function.Injective (legHeight out) := fun s s' h => by
  cases out <;> simpa [legHeight] using h

theorem hasDerivAt_legHeight (out : Bool) (s : ℝ) :
    HasDerivAt (legHeight out) (3 / 4) s := by
  have h : HasDerivAt (fun t : ℝ => 3 / 4 * t) (3 / 4) s := by
    simpa using (hasDerivAt_id s).const_mul (3 / 4 : ℝ)
  cases out
  · exact h
  · exact h.const_add (1 / 4)

/-- The ribbon of the end `j`. -/
def legStrand (row : List (C × Bool)) (out : Bool) (j : Fin row.length) (s : ℝ) : ℝ × ℝ × ℝ :=
  (legPlace row.length j, 1 / 2, legHeight out s)

theorem deriv_legStrand (row : List (C × Bool)) (out : Bool) (j : Fin row.length) (s : ℝ) :
    deriv (legStrand row out j) s = (0, 0, 3 / 4) :=
  ((hasDerivAt_const s _).prodMk
    ((hasDerivAt_const s _).prodMk (hasDerivAt_legHeight out s))).deriv

/-- The square of the coupon. -/
def couponSquare (n : ℕ) (out : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (couponMargin n + q.1 * (1 - 2 * couponMargin n), 1 / 2, couponHeight out q.2)

theorem hasFDerivAt_couponSquare (n : ℕ) (out : Bool) (q : ℝ × ℝ) :
    HasFDerivAt (couponSquare n out)
      (((1 - 2 * couponMargin n) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((1 / 8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => couponMargin n + q.1 * (1 - 2 * couponMargin n))
      ((1 - 2 * couponMargin n) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.mul_const _).const_add _
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => couponHeight out q.2)
      ((1 / 8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul_const (1 / 8 : ℝ)
    cases out
    · simpa [couponHeight, div_eq_mul_inv] using h.const_add (3 / 4 : ℝ)
    · simpa [couponHeight, div_eq_mul_inv] using h.const_add (1 / 8 : ℝ)
  exact h1.prodMk ((hasFDerivAt_const _ _).prodMk h2)

theorem fderiv_couponSquare (n : ℕ) (out : Bool) (q v : ℝ × ℝ) :
    fderiv ℝ (couponSquare n out) q v =
      ((1 - 2 * couponMargin n) * v.1, 0, 1 / 8 * v.2) := by
  rw [(hasFDerivAt_couponSquare n out q).fderiv]
  simp

/-- The coupon of a non-empty row has a positive width. -/
theorem couponWidth_pos {n : ℕ} (hn : 0 < n) : 0 < 1 - 2 * couponMargin n := by
  have h := (legPlace_mem_coupon n ⟨0, hn⟩)
  linarith [h.1, h.2]

theorem couponSquare_mem_openCube (n : ℕ) (out : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    couponSquare n out q ∈ openCube := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have hm := couponMargin_pos n
  have hm' := couponMargin_le n
  refine ⟨⟨⟨?_, ?_⟩, by norm_num [couponSquare], by norm_num [couponSquare]⟩, ?_, ?_⟩
  · simp only [couponSquare]; nlinarith
  · simp only [couponSquare]; nlinarith
  · cases out <;> simp [couponSquare, couponHeight] <;> linarith
  · cases out <;> simp [couponSquare, couponHeight] <;> linarith

/-- The object of an end: its colour, or the dual when it points down. -/
def endColour [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (a : C × Bool) : C :=
  if a.2 then a.1 else (a.1)ᘁ

/-- The object of a row. -/
def rowObj [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (row : List (C × Bool)) : C :=
  tensorList (row.map endColour)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {out : Bool}

/-- The base `out` of the coupon carries the row. -/
theorem baseColour_legGraph (row : List (C × Bool)) (out top : Bool)
    (c : Fin (legGraph row out).coupons) :
    (legGraph row out).baseColour (fun j => (row.get j).1) c top =
      if top = out then rowObj row else 𝟙_ C := by
  unfold baseColour rowObj
  by_cases h : top = out
  · subst h
    rw [if_pos rfl]
    refine congrArg tensorList ?_
    simp only [if_true, List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get row, List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    cases top <;> cases h : (row.get j).2 <;> simp [legColour, upward, endColour]
  · simp [legGraph, h]; rfl

/-- The colouring with the coupon `φ`. -/
def legColouring (row : List (C × Bool)) (out : Bool)
    (φ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C)) :
    (legGraph row out).Colouring C where
  ribbon j := (row.get j).1
  coupon c := eqToHom (baseColour_legGraph row out false c) ≫ φ ≫
    eqToHom (baseColour_legGraph row out true c).symm

theorem arrow_legColouring
    (φ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C))
    (c : Fin (legGraph row out).coupons) :
    Arrow.mk ((legColouring row out φ).coupon c) = Arrow.mk φ :=
  Arrow.ext (baseColour_legGraph row out false c) (baseColour_legGraph row out true c) (by
    simp [legColouring])

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem isFree_legGraph_iff (b : Fin (legGraph row out).ribbons × Bool) :
    (legGraph row out).IsFree b ↔ b.2 = out := by
  constructor
  · intro h
    by_contra hb
    refine h.2 (0 : Fin 1) out ?_
    have hb' : b.2 = !out := Bool.eq_not_of_ne hb
    simp only [if_true]
    exact List.mem_ofFn.2 ⟨b.1, Prod.ext rfl hb'.symm⟩
  · intro h
    refine ⟨rfl, fun c top hb => ?_⟩
    change b ∈ (if top = out then List.ofFn fun j => (j, !out) else []) at hb
    split_ifs at hb
    · obtain ⟨j, hj⟩ := List.mem_ofFn.1 hb
      have : (!out) = out := (congrArg Prod.snd hj).trans h
      cases out <;> simp at this
    · simp at hb

/-- **The drawing of a coupon with vertical legs on a row.** -/
def legDrawing (row : List (C × Bool)) (hrow : row ≠ []) (out : Bool)
    (φ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C)) :
    Diagram (faceBoundary row out false) (faceBoundary row out true) where
  graph := legGraph row out
  colouring := legColouring row out φ
  strand j := legStrand row out j
  framing _ _ := (0, -1, 0)
  plaque _ := couponSquare row.length out
  boundary_covered top a ha := by
    have ha' : a ∈ (faceBoundary row out top).pts := by cases top <;> exact ha
    unfold faceBoundary at ha'
    split_ifs at ha' with h
    · obtain ⟨j, rfl⟩ := ha'
      exact ⟨(j, out), (isFree_legGraph_iff _).2 rfl,
        by simp [legStrand, legHeight_free, h]⟩
    · exact ha'.elim
  plaque_upward c q _ := by rw [fderiv_couponSquare]; norm_num
  strand_contDiff j := by
    show ContDiff ℝ _ fun s => (legPlace row.length j, (1 / 2 : ℝ), legHeight out s)
    cases out <;> simp [legHeight] <;> fun_prop
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := by
    show ContDiff ℝ _ fun q : ℝ × ℝ => (couponMargin row.length +
      q.1 * (1 - 2 * couponMargin row.length), (1 / 2 : ℝ), couponHeight out q.2)
    cases out <;> simp [couponHeight] <;> fun_prop
  framing_independent j s _ := by
    show LinearIndependent ℝ ![deriv (legStrand row out j) s, ((0, -1, 0) : ℝ × ℝ × ℝ)]
    rw [deriv_legStrand, LinearIndependent.pair_iff]
    intro a b h
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simp at h1 h2
    exact ⟨h2, h1⟩
  plaque_immersion c q _ v w h := by
    rw [fderiv_couponSquare, fderiv_couponSquare] at h
    have hw := (couponWidth_pos (List.length_pos_iff.2 hrow)).ne'
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, hw, or_false, true_and] at h
    exact Prod.ext h.1 (by simpa using h.2)
  annular_periodic j h := by simp at h
  strand_injective i j s t _ _ h := by
    simp only [legStrand, Prod.mk.injEq, true_and] at h
    exact ⟨(strictMono_legPlace _).injective h.1, Or.inl (legHeight_injective out h.2)⟩
  plaque_injective c c' q q' _ _ h := by
    refine ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    have hw := (couponWidth_pos (List.length_pos_iff.2 hrow)).ne'
    simp only [couponSquare, Prod.mk.injEq, add_right_inj, true_and] at h
    refine Prod.ext (mul_right_cancel₀ hw h.1) ?_
    cases out <;> simpa [couponHeight] using h.2
  strand_plaque j c s q hs hq h := by
    simp only [legStrand, couponSquare, Prod.mk.injEq, true_and] at h
    refine ⟨!out, out, ?_, ?_, ?_⟩
    · simp only [if_true]
      exact List.mem_ofFn.2 ⟨j, rfl⟩
    all_goals
      obtain ⟨-, hh⟩ := h
      cases out <;> simp [legHeight, couponHeight, level] at hh ⊢ <;>
        linarith [hs.1, hs.2, hq.2.1, hq.2.2]
  legs_attached c top := by
    by_cases h : top = out
    · subst h
      refine ⟨List.ofFn fun j : Fin row.length =>
        (legPlace row.length j - couponMargin row.length) / (1 - 2 * couponMargin row.length),
        List.sortedLT_ofFn_iff.2 fun i j hij => ?_, fun x hx => ?_, ?_⟩
      · exact div_lt_div_of_pos_right (by linarith [strictMono_legPlace row.length hij])
          (couponWidth_pos (List.length_pos_iff.2 hrow))
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        have hj := legPlace_mem_coupon row.length j
        have hw := couponWidth_pos (List.length_pos_iff.2 hrow)
        exact ⟨div_pos (by linarith [hj.1]) hw, (div_lt_one hw).2 (by linarith [hj.2])⟩
      · simp only [if_true]
        refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩
        have hw := couponWidth_pos (List.length_pos_iff.2 hrow)
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        refine ⟨?_, ⟨0, 6, by norm_num, ?_⟩, ?_⟩
        · simp only [legStrand, couponSquare, legHeight_attached]
          rw [div_mul_cancel₀ _ hw.ne', add_sub_cancel]
        · rw [deriv_legStrand, fderiv_couponSquare, fderiv_couponSquare]
          cases top <;> ext <;> simp [outward] <;> norm_num
        · rw [fderiv_couponSquare, fderiv_couponSquare]
          simp [det3]
          linarith
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, by simp [h]⟩
  strand_mem_openCube j s hs h := by
    refine ⟨⟨legPlace_mem_Ioo _ j, by norm_num [legStrand], by norm_num [legStrand]⟩, ?_⟩
    have hne : s ≠ level out := h out ((isFree_legGraph_iff _).2 rfl)
    cases out <;> simp only [legStrand, legHeight, level, Bool.false_eq_true, if_false,
      if_true] at hne ⊢
    · exact ⟨mul_pos (by norm_num) (lt_of_le_of_ne hs.1 (Ne.symm hne)), by linarith [hs.2]⟩
    · exact ⟨by linarith [hs.1], by linarith [lt_of_le_of_ne hs.2 hne]⟩
  plaque_mem_openCube c q hq := couponSquare_mem_openCube _ _ hq
  free_end b hb := by
    have hb' := (isFree_legGraph_iff b).1 hb
    refine ⟨out, ((legPlace row.length b.1, 1 / 2), ((0, -1) : ℝ × ℝ), (row.get b.1).1,
      (row.get b.1).2), ?_, rfl, ?_, ?_, rfl, ?_⟩
    · cases out <;> exact ⟨b.1, rfl⟩
    · cases out <;> simp [upward, legGraph, hb']
    · simp [legStrand, hb', legHeight_free]
    · exact Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩

/-- The distance from the centre of the cone: `1` at the face `out`, `0` at the other. -/
def coneTime (out : Bool) (t : ℝ) : ℝ := if out then t else 1 - t

/-- The radius in space at the distance `t` from the apex: it carries `[0, 1)` onto the half
line, and the squash `p ↦ p / √(1 + |p|²)` carries it back. -/
def coneRadius (t : ℝ) : ℝ := t / √(1 - t ^ 2)

/-- The cone over the plane `y = -1` that carries the drawing into space, its apex at the centre,
keeping orientation. -/
def spaceCone (out : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (coneRadius (coneTime out p.2.2) /
      √(1 + (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2)) •
    (p.1 - 1 / 2, -1, outward out * (p.2.1 - 1 / 2))

/-- The figure in the ball of radius four of a coupon with radial legs. -/
def legFigure (row : List (C × Bool)) (hrow : row ≠ []) (out : Bool)
    (φ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C)) :
    Figure C :=
  Figure.map (spaceCone out)
    ({z ∈ (legDrawing row hrow out φ).figure.1 |
        z.1 ∈ openCube ∧ spaceCone out z.1 ∈ spaceBall 4},
      (legDrawing row hrow out φ).figure.2)

/-- The figure of a coupon `f` from the row, shown by the ball at the incoming end. -/
def capFigure (row : List (C × Bool)) (hrow : row ≠ []) (f : rowObj row ⟶ 𝟙_ C) : Figure C :=
  legFigure row hrow false f

/-- The figure of a coupon `g` to the row, shown by the ball at the outgoing end. -/
def cupFigure (row : List (C × Bool)) (hrow : row ≠ []) (g : 𝟙_ C ⟶ rowObj row) : Figure C :=
  legFigure row hrow true g

end DGGPR.Spanning

end
