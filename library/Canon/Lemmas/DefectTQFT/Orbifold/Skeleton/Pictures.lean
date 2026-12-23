/-
The strands of the picture of a coupon with one ribbon for each of its four lines.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Cubes
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.FigureAt

/-!
# The strands of the picture of a coupon

The picture of a coupon at the point dual to a tetrahedron, with parallel ribbons below and above,
consists of the square of the coupon and of four strands, two at each base.  The colours of the
lines are the colours of these strands and have no influence on their places.

## Main definitions

* `DefectTQFT.rowFace b j`: the lines of a row.
* `DefectTQFT.pictureStrand top j`: the strands of the picture, without colours; `strandPoints` are
  their points.
* `DefectTQFT.pictureSquare`: the square of its coupon.

## Main results

* `DefectTQFT.mem_figure_pointCoupon_iff`: the strands and their colours.
* `DefectTQFT.figure_pointCoupon_snd`: the coupon.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DefectTQFT

/-- The lines of a row from left to right, as the vertices that their triangles omit. -/
def rowFace (side j : Bool) : Fin 4 :=
  bif side then (bif j then 3 else 1) else bif j then 0 else 2

/-- The second coordinates of the two places of a row. -/
def rowPlace (j : Bool) : ℝ :=
  bif j then 3 / 4 else 1 / 4

/-- The two places of a row. -/
def rowBlock (j : Bool) : Block :=
  bif j then Block.rHalf.comp Block.one else Block.lHalf.comp Block.one

/-- A point with a tangent and a framing vector, carried along by a map of space. -/
def pushVectors (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (h w.1, fderiv ℝ h w.1 w.2.1, fderiv ℝ h w.1 w.2.2)

/-- A vertical ribbon through the cube. -/
def verticalStrand (y : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {w | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    w = ((1 / 2, y, t), (0, 0, x), (b, 0, c))}

/-- A leg of a coupon. -/
def legStrand (top j : Bool) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  let γ := RibbonDiagramB.leg top (rowPlace j)
  {w | ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    w = (γ s, x • deriv γ s, b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv γ s)}

/-- The strand at the base `top` and the place `j` of the picture of a coupon with parallel ribbons
below and above it. -/
def pictureStrand (top j : Bool) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  (pushVectors (squeeze true) ∘ pushVectors (squeeze false)) '' legStrand top j ∪
    bif top then
      (pushVectors (squeeze true) ∘ pushVectors (squeeze true)) '' verticalStrand (rowPlace j)
    else pushVectors (squeeze false) '' verticalStrand (rowPlace j)

/-- The square of the coupon in this picture. -/
def pictureSquare : ℝ × ℝ → ℝ × ℝ × ℝ :=
  squeeze true ∘ squeeze false ∘ RibbonDiagramB.square

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A row of two upward ribbons. -/
abbrev twoRow (A B : C) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (A, true)).tensor (FreeMonoidalCategory.of (B, true))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The strands of two vertical ribbons. -/
theorem mem_cylinder_twoRow (A B : C) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (RibbonDiagramB.boundary (twoRow A B)).cylinder.1 ↔
      ∃ j, (z.1, z.2.1, z.2.2.1) ∈ verticalStrand (rowPlace j) ∧ z.2.2.2 = bif j then B else A := by
  have h : ∀ j : Bool, Boundary.movePt (bif j then Block.rHalf else Block.lHalf)
      ((1 / 2, 1 / 2), (1, 0), (bif j then B else A), true) =
      ((1 / 2, rowPlace j), (1, 0), (bif j then B else A), true) := by
    intro j
    cases j <;> simp [rowPlace, Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect,
      Block.lin_rect] <;> norm_num
  have hp : (RibbonDiagramB.boundary (twoRow A B)).pts = range fun j : Bool =>
      (((1 / 2 : ℝ), rowPlace j), ((1 : ℝ), (0 : ℝ)),
        (bif j then B else A), true) := by
    ext a
    constructor
    · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
      · exact ⟨false, (h false).symm⟩
      · exact ⟨true, (h true).symm⟩
    · rintro ⟨j, rfl⟩
      cases j
      · exact Or.inl ⟨_, rfl, h false⟩
      · exact Or.inr ⟨_, rfl, h true⟩
  obtain ⟨p, τ, n, V⟩ := z
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, e⟩
    rw [hp] at ha
    obtain ⟨j, rfl⟩ := ha
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨j, ⟨t, ht, x, hx, y, hy, w, by simp [outward]⟩, rfl⟩
  · rintro ⟨j, ⟨t, ht, x, hx, y, hy, w, e⟩, rfl⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨(((1 / 2 : ℝ), rowPlace j), ((1 : ℝ), (0 : ℝ)),
      (bif j then B else A), true), by rw [hp]; exact ⟨j, rfl⟩, t, ht, x, hx, y, hy, w,
        by simp [outward]⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The strand of a vertical ribbon. -/
theorem mem_cylinder_of (V : C) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))).cylinder.1 ↔
      (z.1, z.2.1, z.2.2.1) ∈ verticalStrand (1 / 2) ∧ z.2.2.2 = V := by
  obtain ⟨p, τ, n, V'⟩ := z
  constructor
  · rintro ⟨_, rfl, t, ht, x, hx, y, hy, w, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨⟨t, ht, x, hx, y, hy, w, by simp [outward]⟩, rfl⟩
  · rintro ⟨⟨t, ht, x, hx, y, hy, w, e⟩, rfl⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨_, rfl, t, ht, x, hx, y, hy, w, by simp [outward]⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs of a coupon with two ribbons at a base. -/
theorem mem_legs_twoRow (top : Bool) (A B : C)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (⨆ w ∈ (RibbonDiagramB.places (twoRow A B)).zip (RibbonDiagramB.ends (twoRow A B)),
        RibbonDiagramB.legFigure top w.1 w.2).1 ↔
      ∃ j, (z.1, z.2.1, z.2.2.1) ∈ legStrand top j ∧ z.2.2.2 = bif j then B else A := by
  have h : ∀ j : Bool, ((rowBlock j).app (1 / 2, 1 / 2)).2 = rowPlace j := by
    intro j
    cases j <;> simp [rowPlace, rowBlock, Block.one, Block.comp, Block.lHalf, Block.rHalf,
      Block.app_rect, Block.lin_rect, Block.app_snd] <;> norm_num
  obtain ⟨p, τ, n, V⟩ := z
  have key : ∀ j : Bool, (p, τ, n, V) ∈ (RibbonDiagramB.legFigure top (rowBlock j)
      ((bif j then B else A), true)).1 ↔ (p, τ, n) ∈ legStrand top j ∧ V = bif j then B else A := by
    intro j
    simp only [RibbonDiagramB.legFigure, h, mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, x, hx, b, hb, c, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨⟨s, hs, x, hx, b, hb, c, by simp [outward]⟩, rfl⟩
    · rintro ⟨⟨s, hs, x, hx, b, hb, c, e⟩, rfl⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨s, hs, x, hx, b, hb, c, by simp [outward]⟩
  have hl : (RibbonDiagramB.places (twoRow A B)).zip (RibbonDiagramB.ends (twoRow A B)) =
      [(rowBlock false, (A, true)), (rowBlock true, (B, true))] := rfl
  rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left,
    Prod.fst_sup, sup_eq_union, mem_union]
  rw [Bool.exists_bool]
  exact or_congr (key false) (key true)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The strands of the image of a figure. -/
theorem mem_map_fst_iff (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure C)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (F.map h).1 ↔ ∃ w, (w.1, w.2.1, w.2.2, z.2.2.2) ∈ F.1 ∧
      pushVectors h w = (z.1, z.2.1, z.2.2.1) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(w.1, w.2.1, w.2.2.1), hw, rfl⟩
  · rintro ⟨w, hw, e⟩
    exact ⟨_, hw, by obtain ⟨p, τ, n, V⟩ := z; simp only [pushVectors, Prod.mk.injEq] at e ⊢; exact
      ⟨e.1, e.2.1, e.2.2, trivial⟩⟩

/-- The strands of the picture of a coupon with two ribbons at each base. -/
theorem mem_figure_coupon_iff {A B A' B' : C} (f : A ⊗ B ⟶ A' ⊗ B')
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ ((RibbonDiagramB.id (twoRow A B)).comp ((RibbonDiagramB.coupon (twoRow A B) (twoRow A' B')
        f).comp (RibbonDiagramB.id (twoRow A' B')))).figure.1 ↔
      ∃ top j, (z.1, z.2.1, z.2.2.1) ∈ pictureStrand top j ∧
        z.2.2.2 = bif top then (bif j then B' else A') else bif j then B else A := by
  simp only [RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union, mem_map_fst_iff,
    mem_cylinder_twoRow, mem_legs_twoRow]
  constructor
  · rintro (⟨w, ⟨j, hw, hV⟩, e⟩ | ⟨w, ⟨w₁, ((⟨j, hw, hV⟩ | ⟨j, hw, hV⟩) | h), e₁⟩ |
      ⟨w₁, ⟨j, hw, hV⟩, e₁⟩, e⟩)
    · exact ⟨false, j, Or.inr ⟨w, hw, e⟩, hV⟩
    · exact ⟨false, j, Or.inl ⟨w₁, hw, (congrArg _ e₁).trans e⟩, hV⟩
    · exact ⟨true, j, Or.inl ⟨w₁, hw, (congrArg _ e₁).trans e⟩, hV⟩
    · exact h.elim
    · exact ⟨true, j, Or.inr ⟨w₁, hw, (congrArg _ e₁).trans e⟩, hV⟩
  · rintro ⟨_ | _, j, ⟨w, hw, e⟩ | ⟨w, hw, e⟩, hV⟩
    · exact Or.inr ⟨_, Or.inl ⟨w, Or.inl (Or.inl ⟨j, hw, hV⟩), rfl⟩, e⟩
    · exact Or.inl ⟨w, ⟨j, hw, hV⟩, e⟩
    · exact Or.inr ⟨_, Or.inl ⟨w, Or.inl (Or.inr ⟨j, hw, hV⟩), rfl⟩, e⟩
    · exact Or.inr ⟨_, Or.inr ⟨w, ⟨j, hw, hV⟩, rfl⟩, e⟩

/-- The coupon of this picture. -/
theorem figure_coupon_snd {A B A' B' : C} (f : A ⊗ B ⟶ A' ⊗ B') :
    ((RibbonDiagramB.id (twoRow A B)).comp ((RibbonDiagramB.coupon (twoRow A B) (twoRow A' B')
        f).comp (RibbonDiagramB.id (twoRow A' B')))).figure.2 =
      {(unitSquare.domRestrict pictureSquare, Arrow.mk f)} := by
  have e (A B : C) : RibbonDiagramB.rowIso (twoRow A B) = Iso.refl (A ⊗ B) := by
    ext
    show 𝟙 (A ⊗ B) ≫ (𝟙 A ⊗ₘ 𝟙 B) = 𝟙 (A ⊗ B)
    simp
  have hl (top : Bool) (l : List (Block × C × Bool)) :
      (⨆ w ∈ l, RibbonDiagramB.legFigure top w.1 w.2).2 = ∅ := by
    simp [Prod.snd_iSup, RibbonDiagramB.legFigure]
  have h : (RibbonDiagramB.coupon (twoRow A B) (twoRow A' B') f).figure.2 =
      {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)} := by
    refine (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (hl false _) (hl true _)) rfl).trans ?_
    rw [union_self, empty_union, e, e]
    exact congrArg (fun g => {(_, Arrow.mk g)}) ((Category.id_comp _).trans (Category.comp_id f))
  refine (congrArg₂ (· ∪ ·) (image_empty _) (congrArg (image _) (congrArg₂ (· ∪ ·)
    ((congrArg (image _) h).trans image_singleton) (image_empty _)))).trans ?_
  rw [empty_union, union_empty, image_singleton]
  rfl

/-- **The strands of the picture of a coupon**: two at each base, with the colours of the lines. -/
theorem mem_figure_pointCoupon_iff (N : Fin 4 → C) :
    ∀ {side : Bool} (f : lineProduct N (!side) ⟶ lineProduct N side)
      (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      z ∈ ((RibbonDiagramB.id _).comp ((pointCoupon N f).comp (RibbonDiagramB.id _))).figure.1 ↔
        ∃ top j, (z.1, z.2.1, z.2.2.1) ∈ pictureStrand top j ∧
          z.2.2.2 = N (rowFace (top == side) j)
  | true, f, z => (mem_figure_coupon_iff f z).trans <| exists_congr fun top =>
      exists_congr fun j => and_congr Iff.rfl (by cases top <;> cases j <;> rfl)
  | false, f, z => (mem_figure_coupon_iff f z).trans <| exists_congr fun top =>
      exists_congr fun j => and_congr Iff.rfl (by cases top <;> cases j <;> rfl)

/-- **The coupon of this picture.** -/
theorem figure_pointCoupon_snd (N : Fin 4 → C) :
    ∀ {side : Bool} (f : lineProduct N (!side) ⟶ lineProduct N side),
      ((RibbonDiagramB.id _).comp ((pointCoupon N f).comp (RibbonDiagramB.id _))).figure.2 =
        {(unitSquare.domRestrict pictureSquare, Arrow.mk f)}
  | true, f => figure_coupon_snd f
  | false, f => figure_coupon_snd f

/-- The points of a strand of this picture. -/
def strandPoints (top j : Bool) : Set (ℝ × ℝ × ℝ) :=
  (fun s => squeeze true (squeeze false (RibbonDiagramB.leg top (rowPlace j) s))) '' Icc 0 1 ∪
    (fun t => bif top then squeeze true (squeeze true (1 / 2, rowPlace j, t))
      else squeeze false (1 / 2, rowPlace j, t)) '' Icc 0 1

/-- The points of a vertical ribbon. -/
theorem fst_image_verticalStrand (y : ℝ) :
    Prod.fst '' verticalStrand y = (fun t => ((1 / 2 : ℝ), y, t)) '' Icc (0 : ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, b, hb, c, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The points of a strand of the picture. -/
theorem fst_image_pictureStrand (top j : Bool) :
    Prod.fst '' pictureStrand top j = strandPoints top j := by
  have hl : Prod.fst '' legStrand top j = RibbonDiagramB.leg top (rowPlace j) '' Icc 0 1 := by
    ext p
    constructor
    · rintro ⟨_, ⟨s, hs, x, hx, b, hb, c, rfl⟩, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  have hv := fst_image_verticalStrand (rowPlace j)
  have hp (h h' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
      Prod.fst '' ((pushVectors h ∘ pushVectors h') '' A) = (h ∘ h') '' (Prod.fst '' A) := by
    simp only [image_image]
    rfl
  have hp' (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
      Prod.fst '' (pushVectors h '' A) = h '' (Prod.fst '' A) := by
    simp only [image_image]
    rfl
  rw [pictureStrand, image_union, hp, hl, strandPoints, image_image]
  cases top
  · exact congrArg₂ _ rfl ((hp' _ _).trans ((congrArg _ hv).trans (image_image _ _ _)))
  · exact congrArg₂ _ rfl ((hp _ _ _).trans ((congrArg _ hv).trans (image_image _ _ _)))

/-- A strand is compact. -/
theorem isCompact_strandPoints (top j : Bool) : IsCompact (strandPoints top j) := by
  have hs (b : Bool) : Continuous (squeeze b) := (contDiff_squeeze b).continuous
  refine (isCompact_Icc.image ((hs _).comp ((hs _).comp
    (RibbonDiagramB.contDiff_leg _ _).continuous))).union (isCompact_Icc.image ?_)
  cases top
  · exact (hs _).comp (by fun_prop)
  · exact (hs _).comp ((hs _).comp (by fun_prop))

/-- A strand is connected: its leg and its vertical ribbon meet. -/
theorem isPreconnected_strandPoints (top j : Bool) :
    _root_.IsPreconnected (strandPoints top j) := by
  have hs (b : Bool) : Continuous (squeeze b) := (contDiff_squeeze b).continuous
  refine IsPreconnected.union (squeeze true (squeeze false
      (RibbonDiagramB.leg top (rowPlace j) (level top)))) ⟨level top, ?_, rfl⟩ ⟨level !top, ?_, ?_⟩
    (isPreconnected_Icc.image _ ((hs _).comp ((hs _).comp
      (RibbonDiagramB.contDiff_leg _ _).continuous)).continuousOn)
    (isPreconnected_Icc.image _ (Continuous.continuousOn ?_))
  · cases top <;> simp [level]
  · cases top <;> simp [level]
  · rw [RibbonDiagramB.leg_apply,
      RibbonDiagramB.legStep_of_free top (by cases top <;> norm_num [level])]
    cases top <;> norm_num [squeeze, level]
  · cases top
    · exact (hs _).comp (by fun_prop)
    · exact (hs _).comp ((hs _).comp (by fun_prop))

/-- A strand ends at its place on a base of the square. -/
theorem pictureSquare_mem_strandPoints (top j : Bool) :
    pictureSquare (rowPlace j, level top) ∈ strandPoints top j := by
  refine Or.inl ⟨level !top, by cases top <;> simp [level],
    congrArg (squeeze true ∘ squeeze false) ?_⟩
  rw [RibbonDiagramB.leg_apply,
    RibbonDiagramB.legStep_of_attached top (by cases top <;> norm_num [level])]
  cases top <;> simp only [level, RibbonDiagramB.square, Bool.not_true, Bool.not_false, if_true,
    Bool.false_eq_true, if_false] <;> norm_num <;> ring

/-- The square lies in the cube. -/
theorem pictureSquare_mem_Icc {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    pictureSquare q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine squeeze_mem_cube _ (squeeze_mem_cube _ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩) <;>
    norm_num [RibbonDiagramB.square] <;> linarith

/-- The strands lie in the cube. -/
theorem strandPoints_subset (top j : Bool) : strandPoints top j ⊆ Icc 0 1 := by
  have hy : rowPlace j ∈ Ioo (0 : ℝ) 1 := by cases j <;> norm_num [rowPlace]
  rintro _ (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
  · have h := RibbonDiagramB.leg_snd_mem hy top s
    refine squeeze_mem_cube _ (squeeze_mem_cube _ ⟨⟨?_, h.1.le, ?_⟩, ?_, h.2.le, ?_⟩)
    all_goals
      obtain ⟨h0, h1⟩ := hs
      rw [RibbonDiagramB.leg_apply]
      cases top <;> norm_num <;> linarith
  · have h : ((1 / 2 : ℝ), rowPlace j, t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      ⟨⟨by norm_num, hy.1.le, ht.1⟩, by norm_num, hy.2.le, ht.2⟩
    cases top
    · exact squeeze_mem_cube _ h
    · exact squeeze_mem_cube _ (squeeze_mem_cube _ h)

end DefectTQFT

end
