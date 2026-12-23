/-
The graph of a local modification, drawn in the cube, and the function that vanishes on its
bigon.
-/
import Canon.Lemmas.CGP.Modification.Shape
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# The graph of a local modification in the cube

The graph `Γ` of a local modification along an edge coloured `P` is the coupon coloured by
`g : V ⊗ W → P` on top of the coupon coloured by `f : P → V ⊗ W`.  Drawn in the cube by
`RibbonDiagramB.figure`, its ribbons are: the two ends coloured `P`, on the axis of the cube
below the first coupon and above the second, and between the coupons a ribbon coloured `V` on the
curve `y = 1 / 2 - w(t)` and a ribbon coloured `W` on the curve `y = 1 / 2 + w(t)`, all
directed upwards.  The zero set of `CGP.bigonFunction` lies in `Γ`.

## Main definitions and results

* `RibbonDiagramB.bigon f g`: the expression `Γ`.
* `CGP.mem_figure_bigon`: the ribbons of `Γ`.
* `CGP.mem_figure_bigon_of_bigonFunction_eq_zero`: the zeros of `CGP.bigonFunction` are points
  of `Γ`.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph `Γ` of a local modification: the coupon coloured by `f : P → V ⊗ W` below the
coupon coloured by `g : V ⊗ W → P`, joined by a ribbon coloured `V` and a ribbon coloured `W`,
with all ends directed upwards. -/
def RibbonDiagramB.bigon {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P) :
    RibbonDiagramB C (FreeMonoidalCategory.of (P, true)) (FreeMonoidalCategory.of (P, true)) :=
  (RibbonDiagramB.coupon (FreeMonoidalCategory.of (P, true))
      ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true))) f).comp
    (RibbonDiagramB.coupon _ (FreeMonoidalCategory.of (P, true)) g)

namespace CGP

open RibbonDiagramB

/-! ### The legs of the two coupons -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The centre of the half `y < 1 / 2` of the square has the second coordinate `1 / 4`. -/
theorem lHalf_one_app : ((Block.lHalf.comp Block.one).app (1 / 2, 1 / 2)).2 = 1 / 4 := by
  simp [Block.comp, Block.app, Block.lHalf, Block.one, Block.rect, Block.lin]
  norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The centre of the half `y > 1 / 2` of the square has the second coordinate `3 / 4`. -/
theorem rHalf_one_app : ((Block.rHalf.comp Block.one).app (1 / 2, 1 / 2)).2 = 3 / 4 := by
  simp [Block.comp, Block.app, Block.rHalf, Block.one, Block.rect, Block.lin]
  norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The centre of the square has the second coordinate `1 / 2`. -/
theorem one_app : (Block.one.app (1 / 2, 1 / 2)).2 = 1 / 2 := by
  simp [Block.app, Block.one]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The derivative of the sideways progress of a leg above a coupon is minus that of the smooth
step. -/
theorem deriv_legStep_true (s : ℝ) :
    deriv (legStep true) s = -deriv (smoothStep (1 / 3) (2 / 3)) s := by
  have h : legStep true = fun s => 1 - smoothStep (1 / 3) (2 / 3) s := rfl
  rw [h, deriv_const_sub]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The derivative of the sideways progress of a leg below a coupon is that of the smooth step. -/
theorem deriv_legStep_false (s : ℝ) :
    deriv (legStep false) s = deriv (smoothStep (1 / 3) (2 / 3)) s :=
  rfl

variable {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

/-- The ribbons of the coupon from the row `P` to the row `V W`: the leg coloured `P` below it
and the legs coloured `V` and `W` above it. -/
theorem figure_coupon_one_two_fst :
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of (P, true))
      ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true))) f).figure.1 =
    (legFigure false Block.one (P, true)).1 ∪
      ((legFigure true (Block.lHalf.comp Block.one) (V, true)).1 ∪
        (legFigure true (Block.rHalf.comp Block.one) (W, true)).1) := by
  simp only [RibbonDiagramB.figure, places, ends, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
  show _ ∪ _ ∪ ∅ = _
  rw [union_empty]
  rfl

/-- The ribbons of the coupon from the row `V W` to the row `P`: the legs coloured `V` and `W`
below it and the leg coloured `P` above it. -/
theorem figure_coupon_two_one_fst :
    (RibbonDiagramB.coupon
      ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true)))
      (FreeMonoidalCategory.of (P, true)) g).figure.1 =
    ((legFigure false (Block.lHalf.comp Block.one) (V, true)).1 ∪
      (legFigure false (Block.rHalf.comp Block.one) (W, true)).1) ∪
        (legFigure true Block.one (P, true)).1 := by
  simp only [RibbonDiagramB.figure, places, ends, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
  show _ ∪ _ ∪ ∅ = _
  rw [union_empty]
  rfl

/-- The square of a coupon is a coloured square of its figure. -/
theorem square_mem_figure_coupon (X Y : FreeMonoidalCategory (C × Bool))
    (h : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    (unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ h ≫ (rowIso Y).inv)) ∈
      (RibbonDiagramB.coupon X Y h).figure.2 :=
  Or.inr rfl

/-- The ribbons of `Γ`: those of its lower coupon, retracted to the lower half of the cube, and
those of its upper coupon, retracted to the upper half. -/
theorem figure_bigon_fst :
    (RibbonDiagramB.bigon f g).figure.1 =
      (fun z => (squeeze false z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) ''
          ((legFigure false Block.one (P, true)).1 ∪
            ((legFigure true (Block.lHalf.comp Block.one) (V, true)).1 ∪
              (legFigure true (Block.rHalf.comp Block.one) (W, true)).1)) ∪
        (fun z => (squeeze true z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) ''
          (((legFigure false (Block.lHalf.comp Block.one) (V, true)).1 ∪
            (legFigure false (Block.rHalf.comp Block.one) (W, true)).1) ∪
              (legFigure true Block.one (P, true)).1) := by
  show (Figure.map (squeeze false) _).1 ∪ (Figure.map (squeeze true) _).1 = _
  rw [Figure.map_squeeze, Figure.map_squeeze, figure_coupon_one_two_fst,
    figure_coupon_two_one_fst]

/-- The square of the lower coupon of `Γ`. -/
theorem lowerSquare_mem_figure_bigon :
    (squeeze false ∘ unitSquare.domRestrict square,
      Arrow.mk ((rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
        (rowIso ((FreeMonoidalCategory.of (V, true)).tensor
          (FreeMonoidalCategory.of (W, true)))).inv)) ∈
      (RibbonDiagramB.bigon f g).figure.2 :=
  Or.inl ⟨_, square_mem_figure_coupon (FreeMonoidalCategory.of (P, true))
    ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true))) f, rfl⟩

/-- The square of the upper coupon of `Γ`. -/
theorem upperSquare_mem_figure_bigon :
    (squeeze true ∘ unitSquare.domRestrict square,
      Arrow.mk ((rowIso ((FreeMonoidalCategory.of (V, true)).tensor
        (FreeMonoidalCategory.of (W, true)))).hom ≫ g ≫
          (rowIso (FreeMonoidalCategory.of (P, true))).inv)) ∈
      (RibbonDiagramB.bigon f g).figure.2 :=
  Or.inr ⟨_, square_mem_figure_coupon ((FreeMonoidalCategory.of (V, true)).tensor
    (FreeMonoidalCategory.of (W, true))) (FreeMonoidalCategory.of (P, true)) g, rfl⟩

/-- **The ribbons of `Γ`.**  A coloured point of the figure of `Γ` is a point of the axis of
the cube coloured `P`, below the first coupon or above the second; or a point of the curve
`y = 1 / 2 - w(t)` coloured `V`, with a tangent vector in the direction of the curve, upwards;
or a point of the curve `y = 1 / 2 + w(t)` coloured `W`, likewise. -/
theorem mem_figure_bigon {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (RibbonDiagramB.bigon f g).figure.1) :
    (z.2.2.2 = P ∧ ∃ t : ℝ, (t ≤ 1 / 6 ∨ 5 / 6 ≤ t) ∧ z.1 = (1 / 2, 1 / 2, t)) ∨
    (z.2.2.2 = V ∧ ∃ t ∈ Icc (1 / 3 : ℝ) (2 / 3), z.1 = (1 / 2, 1 / 2 - bigonWidth t, t) ∧
      ∃ s : ℝ, 0 < s ∧ z.2.1 = s • ((0 : ℝ), -bigonSlope t, (1 : ℝ))) ∨
    (z.2.2.2 = W ∧ ∃ t ∈ Icc (1 / 3 : ℝ) (2 / 3), z.1 = (1 / 2, 1 / 2 + bigonWidth t, t) ∧
      ∃ s : ℝ, 0 < s ∧ z.2.1 = s • ((0 : ℝ), bigonSlope t, (1 : ℝ))) := by
  rw [figure_bigon_fst] at hz
  rcases hz with ⟨z₀, (hz₀ | hz₀ | hz₀), rfl⟩ | ⟨z₀, ((hz₀ | hz₀) | hz₀), rfl⟩
  · -- the leg coloured `P` below the lower coupon
    obtain ⟨s, hs, x, hx, b, hb, c, rfl⟩ := hz₀
    refine Or.inl ⟨rfl, s / 6, Or.inl (by linarith [hs.2]), ?_⟩
    rw [one_app, leg_apply]
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (1 : ℝ) / 2 + legStep false s * (1 / 4 - 1 / 2 / 2) = 1 / 2
      ring
    · show (0 + (0 + s / 3)) / 2 = s / 6
      ring
  · -- the leg coloured `V` above the lower coupon
    obtain ⟨s, hs, x, hx, b, hb, c, rfl⟩ := hz₀
    refine Or.inr (Or.inl ⟨rfl, 1 / 3 + s / 6, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_,
      x / 6, by positivity, ?_⟩)
    · rw [lHalf_one_app, leg_apply, bigonWidth_of_le (by linarith [hs.2])]
      simp only [squeeze, level, Bool.false_eq_true, if_false, if_true]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (1 : ℝ) / 4 + (1 - smoothStep (1 / 3) (2 / 3) s) * (1 / 4 - 1 / 4 / 2) =
          1 / 2 - (1 / 8 + smoothStep (1 / 3) (2 / 3) (6 * (1 / 3 + s / 6) - 2) / 8)
        rw [show 6 * (1 / 3 + s / 6) - 2 = s by ring]
        ring
      · show (0 + (2 / 3 + s / 3)) / 2 = 1 / 3 + s / 6
        ring
    · rw [lHalf_one_app, deriv_leg]
      dsimp only
      rw [squeezeL_apply, bigonSlope_of_le (by linarith [hs.2]),
        deriv_legStep_true, show 6 * (1 / 3 + s / 6) - 2 = s by ring]
      simp only [outward, if_true, mul_one, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq,
        true_and]
      constructor <;> ring
  · -- the leg coloured `W` above the lower coupon
    obtain ⟨s, hs, x, hx, b, hb, c, rfl⟩ := hz₀
    refine Or.inr (Or.inr ⟨rfl, 1 / 3 + s / 6, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_,
      x / 6, by positivity, ?_⟩)
    · rw [rHalf_one_app, leg_apply, bigonWidth_of_le (by linarith [hs.2])]
      simp only [squeeze, level, Bool.false_eq_true, if_false, if_true]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (3 : ℝ) / 4 + (1 - smoothStep (1 / 3) (2 / 3) s) * (1 / 4 - 3 / 4 / 2) =
          1 / 2 + (1 / 8 + smoothStep (1 / 3) (2 / 3) (6 * (1 / 3 + s / 6) - 2) / 8)
        rw [show 6 * (1 / 3 + s / 6) - 2 = s by ring]
        ring
      · show (0 + (2 / 3 + s / 3)) / 2 = 1 / 3 + s / 6
        ring
    · rw [rHalf_one_app, deriv_leg]
      dsimp only
      rw [squeezeL_apply, bigonSlope_of_le (by linarith [hs.2]),
        deriv_legStep_true, show 6 * (1 / 3 + s / 6) - 2 = s by ring]
      simp only [outward, if_true, mul_one, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq,
        true_and]
      constructor <;> ring
  · -- the leg coloured `V` below the upper coupon
    obtain ⟨s, hs, x, hx, b, hb, c, rfl⟩ := hz₀
    refine Or.inr (Or.inl ⟨rfl, 1 / 2 + s / 6, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_,
      x / 6, by positivity, ?_⟩)
    · rw [lHalf_one_app, leg_apply, bigonWidth_of_ge (by linarith [hs.1])]
      simp only [squeeze, level, Bool.false_eq_true, if_false, if_true]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (1 : ℝ) / 4 + smoothStep (1 / 3) (2 / 3) s * (1 / 4 - 1 / 4 / 2) =
          1 / 2 - (1 / 4 - smoothStep (1 / 3) (2 / 3) (6 * (1 / 2 + s / 6) - 3) / 8)
        rw [show 6 * (1 / 2 + s / 6) - 3 = s by ring]
        ring
      · show (1 + (0 + s / 3)) / 2 = 1 / 2 + s / 6
        ring
    · rw [lHalf_one_app, deriv_leg]
      dsimp only
      rw [squeezeL_apply, bigonSlope_of_ge (by linarith [hs.1]),
        deriv_legStep_false, show 6 * (1 / 2 + s / 6) - 3 = s by ring]
      simp only [outward, if_true, mul_one, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq,
        true_and]
      constructor <;> ring
  · -- the leg coloured `W` below the upper coupon
    obtain ⟨s, hs, x, hx, b, hb, c, rfl⟩ := hz₀
    refine Or.inr (Or.inr ⟨rfl, 1 / 2 + s / 6, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_,
      x / 6, by positivity, ?_⟩)
    · rw [rHalf_one_app, leg_apply, bigonWidth_of_ge (by linarith [hs.1])]
      simp only [squeeze, level, Bool.false_eq_true, if_false, if_true]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (3 : ℝ) / 4 + smoothStep (1 / 3) (2 / 3) s * (1 / 4 - 3 / 4 / 2) =
          1 / 2 + (1 / 4 - smoothStep (1 / 3) (2 / 3) (6 * (1 / 2 + s / 6) - 3) / 8)
        rw [show 6 * (1 / 2 + s / 6) - 3 = s by ring]
        ring
      · show (1 + (0 + s / 3)) / 2 = 1 / 2 + s / 6
        ring
    · rw [rHalf_one_app, deriv_leg]
      dsimp only
      rw [squeezeL_apply, bigonSlope_of_ge (by linarith [hs.1]),
        deriv_legStep_false, show 6 * (1 / 2 + s / 6) - 3 = s by ring]
      simp only [outward, if_true, mul_one, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq,
        true_and]
      constructor <;> ring
  · -- the leg coloured `P` above the upper coupon
    obtain ⟨s, hs, x, hx, b, hb, c, rfl⟩ := hz₀
    refine Or.inl ⟨rfl, 5 / 6 + s / 6, Or.inr (by linarith [hs.1]), ?_⟩
    rw [one_app, leg_apply]
    simp only [squeeze, level, if_true]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (1 : ℝ) / 2 + legStep true s * (1 / 4 - 1 / 2 / 2) = 1 / 2
      ring
    · show (1 + (2 / 3 + s / 3)) / 2 = 5 / 6 + s / 6
      ring

/-- **The zeros of the function are points of `Γ`**: points of its two middle ribbons or of the
squares of its two coupons. -/
theorem mem_figure_bigon_of_bigonFunction_eq_zero {q : ℝ × ℝ × ℝ} (hq : bigonFunction q = 0) :
    q ∈ Prod.fst '' (RibbonDiagramB.bigon f g).figure.1 ∪
      ⋃ w ∈ (RibbonDiagramB.bigon f g).figure.2, range w.1 := by
  obtain ⟨x, y, t⟩ := q
  obtain ⟨hx, hy⟩ := bigonFunction_eq_zero_iff.1 hq
  dsimp only at hx hy
  subst hx
  have hcap : bigonCap t ≤ 1 / 16 := bigonCap_le t
  have hy1 : 1 / 4 ≤ y := by nlinarith
  have hy2 : y ≤ 3 / 4 := by nlinarith
  have ht1 : 1 / 6 < t := by
    by_contra h
    have := bigonCap_neg (Or.inl (not_lt.1 h))
    nlinarith [sq_nonneg (y - 1 / 2)]
  have ht2 : t < 5 / 6 := by
    by_contra h
    have := bigonCap_neg (Or.inr (not_lt.1 h))
    nlinarith [sq_nonneg (y - 1 / 2)]
  rcases le_or_gt t (1 / 3) with h1 | h1
  · -- a point of the square of the lower coupon
    refine Or.inr (mem_iUnion₂.2 ⟨_, lowerSquare_mem_figure_bigon f g,
      ⟨(2 * y - 1 / 2, 6 * t - 1), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩, ?_⟩)
    show squeeze false (square (2 * y - 1 / 2, 6 * t - 1)) = _
    simp only [squeeze, square, level, Bool.false_eq_true, if_false]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (1 : ℝ) / 4 + (2 * y - 1 / 2) / 2 = y
      ring
    · show (0 + (1 / 3 + (6 * t - 1) / 3)) / 2 = t
      ring
  rcases lt_or_ge (2 / 3) t with h2 | h2
  · -- a point of the square of the upper coupon
    refine Or.inr (mem_iUnion₂.2 ⟨_, upperSquare_mem_figure_bigon f g,
      ⟨(2 * y - 1 / 2, 6 * t - 4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩, ?_⟩)
    show squeeze true (square (2 * y - 1 / 2, 6 * t - 4)) = _
    simp only [squeeze, square, level, if_true]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (1 : ℝ) / 4 + (2 * y - 1 / 2) / 2 = y
      ring
    · show (1 + (1 / 3 + (6 * t - 4) / 3)) / 2 = t
      ring
  -- a point of one of the two middle ribbons
  rw [bigonCap_of_mem ⟨h1.le, h2⟩] at hy
  have hw := (bigonWidth_mem t).1
  have hyw : y = 1 / 2 - bigonWidth t ∨ y = 1 / 2 + bigonWidth t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  refine Or.inl ?_
  rw [figure_bigon_fst]
  rcases le_or_gt t (1 / 2) with h3 | h3
  · -- below the middle height: a leg above the lower coupon
    have hs : 6 * t - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases hyw with rfl | rfl
    · refine ⟨_, Or.inl ⟨_, Or.inr (Or.inl ⟨6 * t - 2, hs, 1, one_pos, 1, one_pos, 0, rfl⟩), rfl⟩,
        ?_⟩
      rw [lHalf_one_app, leg_apply, bigonWidth_of_le h3]
      simp only [squeeze, level, Bool.false_eq_true, if_false, if_true]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (1 : ℝ) / 4 + (1 - smoothStep (1 / 3) (2 / 3) (6 * t - 2)) * (1 / 4 - 1 / 4 / 2) =
          1 / 2 - (1 / 8 + smoothStep (1 / 3) (2 / 3) (6 * t - 2) / 8)
        ring
      · show (0 + (2 / 3 + (6 * t - 2) / 3)) / 2 = t
        ring
    · refine ⟨_, Or.inl ⟨_, Or.inr (Or.inr ⟨6 * t - 2, hs, 1, one_pos, 1, one_pos, 0, rfl⟩), rfl⟩,
        ?_⟩
      rw [rHalf_one_app, leg_apply, bigonWidth_of_le h3]
      simp only [squeeze, level, Bool.false_eq_true, if_false, if_true]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (3 : ℝ) / 4 + (1 - smoothStep (1 / 3) (2 / 3) (6 * t - 2)) * (1 / 4 - 3 / 4 / 2) =
          1 / 2 + (1 / 8 + smoothStep (1 / 3) (2 / 3) (6 * t - 2) / 8)
        ring
      · show (0 + (2 / 3 + (6 * t - 2) / 3)) / 2 = t
        ring
  · -- above the middle height: a leg below the upper coupon
    have hs : 6 * t - 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases hyw with rfl | rfl
    · refine ⟨_, Or.inr ⟨_, Or.inl (Or.inl ⟨6 * t - 3, hs, 1, one_pos, 1, one_pos, 0, rfl⟩), rfl⟩,
        ?_⟩
      rw [lHalf_one_app, leg_apply, bigonWidth_of_ge h3.le]
      simp only [squeeze, level, Bool.false_eq_true, if_false, if_true]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (1 : ℝ) / 4 + smoothStep (1 / 3) (2 / 3) (6 * t - 3) * (1 / 4 - 1 / 4 / 2) =
          1 / 2 - (1 / 4 - smoothStep (1 / 3) (2 / 3) (6 * t - 3) / 8)
        ring
      · show (1 + (0 + (6 * t - 3) / 3)) / 2 = t
        ring
    · refine ⟨_, Or.inr ⟨_, Or.inl (Or.inr ⟨6 * t - 3, hs, 1, one_pos, 1, one_pos, 0, rfl⟩), rfl⟩,
        ?_⟩
      rw [rHalf_one_app, leg_apply, bigonWidth_of_ge h3.le]
      simp only [squeeze, level, Bool.false_eq_true, if_false, if_true]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show (3 : ℝ) / 4 + smoothStep (1 / 3) (2 / 3) (6 * t - 3) * (1 / 4 - 3 / 4 / 2) =
          1 / 2 + (1 / 4 - smoothStep (1 / 3) (2 / 3) (6 * t - 3) / 8)
        ring
      · show (1 + (0 + (6 * t - 3) / 3)) / 2 = t
        ring

end CGP
