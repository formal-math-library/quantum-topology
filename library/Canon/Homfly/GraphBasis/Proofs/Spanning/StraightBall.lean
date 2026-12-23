/-
Figures of a column that are straight at both ends, and squares that cut their straight ends.
-/
import Canon.DGGPR.Proofs.Local.BentColumn
import Canon.Homfly.GraphBasis.Proofs.Spanning.Cuts
import Canon.Homfly.GraphBasis.Proofs.Spanning.DrawnSubstitution

/-!
# Straight balls

A straight ball is a figure of the column that consists of straight lines over one row up to a
height and over a second row from a height on, and stays over the open square between.  Where a
diagram shows a straight ball in a box, the lines are cut by small squares at both faces.

## Main definitions

* `SkeinStructure.GraphBasis.IsStraightBall`: straight balls.
* `SkeinStructure.GraphBasis.faceRow`, `SkeinStructure.GraphBasis.cutOrigin`: the rows of the two
  faces and the small boxes about their points.

## Main results

* `SkeinStructure.GraphBasis.IsStraightBall.exists_cut`: the cuts.
-/

open CategoryTheory MonoidalCategory DGGPR.Spanning RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The middle of the cube between the heights `δ` and `1 - δ`, over the open square. -/
def middleBox (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ Ioo δ (1 - δ)}

/-- The middle of the cube is open. -/
theorem isOpen_middleBox (δ : ℝ) : IsOpen (middleBox δ) :=
  ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
    (isOpen_Ioo.preimage continuous_snd.snd)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines over one point. -/
theorem mem_rowLines_of {c : C} {S : Set ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ rowLines (.of (c, true)) (fun a _ => a) S ↔ ∃ t ∈ S, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      z = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, k), c) := by
  rw [mem_rowLines_straight]
  simp [RibbonDiagramB.boundary, RibbonDiagramB.point, outward]

/-- The row of the face `top`. -/
def faceRow (X Y : FreeMonoidalCategory (C × Bool)) (top : Bool) :
    FreeMonoidalCategory (C × Bool) :=
  if top then Y else X

/-- The figure `Γ` of the column is the lines over `X` up to the height `δ` and those over `Y`
from the height `1 - δ` on, and lies over the open square between. -/
structure IsStraightBall (X Y : FreeMonoidalCategory (C × Bool)) (δ : ℝ) (Γ : Figure C) : Prop where
  /-- The lines have positive length in the cube. -/
  pos : 0 < δ
  /-- There is room between. -/
  lt : δ < 1 / 2
  /-- The lines below. -/
  bottom : ∀ z, z ∈ Γ.1 ∧ z.1.2.2 ≤ δ ↔ z ∈ rowLines X (fun a _ => a) (Ioc (-1) δ)
  /-- The lines above. -/
  top : ∀ z, z ∈ Γ.1 ∧ 1 - δ ≤ z.1.2.2 ↔ z ∈ rowLines Y (fun a _ => a) (Ico (1 - δ) 2)
  /-- The ribbons between are over the open square. -/
  middle : ∀ z ∈ Γ.1, z.1.2.2 ∈ Ioo δ (1 - δ) → z.1 ∈ middleBox δ
  /-- The coupons are between. -/
  coupons : ∀ w ∈ Γ.2, ∀ q, w.1 q ∈ middleBox δ

namespace IsStraightBall

variable {X Y : FreeMonoidalCategory (C × Bool)} {δ : ℝ} {Γ : Figure C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of a straight ball is on a line of an end or in the middle. -/
theorem cases (hΓ : IsStraightBall X Y δ Γ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ Γ.1) :
    z.1 ∈ middleBox δ ∨ ∃ top, ∃ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
      ∃ t ∈ (if top then Ico (1 - δ) 2 else Ioc (-1) δ : Set ℝ),
        z.1 = (1 / 2, a.1.2, t) := by
  rcases le_or_gt z.1.2.2 δ with h | h
  · obtain ⟨a, ha, t, ht, -, -, -, -, -, rfl⟩ := (hΓ.bottom z).1 ⟨hz, h⟩
    exact Or.inr ⟨false, a, ha, t, ht, rfl⟩
  rcases le_or_gt (1 - δ) z.1.2.2 with h' | h'
  · obtain ⟨a, ha, t, ht, -, -, -, -, -, rfl⟩ := (hΓ.top z).1 ⟨hz, h'⟩
    exact Or.inr ⟨true, a, ha, t, ht, rfl⟩
  · exact Or.inl (hΓ.middle z hz ⟨h, h'⟩)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A straight ball lies in the slab of the column over the open square. -/
theorem mem_slab (hΓ : IsStraightBall X Y δ Γ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ Γ.1) :
    (z.1.1, z.1.2.1) ∈ openSquare ∧ z.1 ∈ columnSlab := by
  have hsub : ∀ {p : ℝ × ℝ × ℝ}, (p.1, p.2.1) ∈ openSquare → p.2.2 ∈ Ioo (-1 : ℝ) 2 →
      (p.1, p.2.1) ∈ openSquare ∧ p ∈ columnSlab :=
    fun h1 h2 => ⟨h1, ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩, h2⟩
  rcases hΓ.cases hz with h | ⟨top, a, ha, t, ht, e⟩
  · exact hsub h.1 ⟨by linarith [h.2.1, hΓ.pos], by linarith [h.2.2, hΓ.pos]⟩
  · obtain ⟨-, -, hy⟩ := RibbonDiagramB.boundary_point_shape ha
    rw [e]
    refine hsub ⟨⟨by norm_num, by norm_num⟩, hy⟩ ?_
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at ht <;>
      constructor <;> linarith [ht.1, ht.2, hΓ.pos, hΓ.lt]

end IsStraightBall

/-- The corner of the small box of size `h` over the point `a` that starts at the height `τ`. -/
def cutOrigin (o : ℝ × ℝ × ℝ) (ε h τ : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : ℝ × ℝ × ℝ :=
  boxMap o ε (1 / 2 - h / 2, a.1.2 - h / 2, τ)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The small box inside the large one. -/
theorem boxMap_cutOrigin (o : ℝ × ℝ × ℝ) (ε h τ : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (p : ℝ × ℝ × ℝ) : boxMap (cutOrigin o ε h τ a) (ε * h) p =
      boxMap o ε (1 / 2 - h / 2 + h * p.1, a.1.2 - h / 2 + h * p.2.1, τ + h * p.2.2) := by
  simp only [cutOrigin, boxMap, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

variable {A B : Boundary C} {X Y : FreeMonoidalCategory (C × Bool)} {δ : ℝ} {Γ rest : Figure C}
  {D : Diagram A B} {o : ℝ × ℝ × ℝ} {ε : ℝ}

/-- A point of a diagram in the box of a straight ball that it shows is a point of the ball. -/
theorem mem_map_of_mem_figure (hε : 0 < ε) (hcube : ∀ p ∈ column, boxMap o ε p ∈ openCube)
    (hfig : innerFigure D.figure = rest ⊔ Γ.map (boxMap o ε))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ boxMap o ε '' columnSlab)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ columnSlab) (hzp : z.1 = boxMap o ε p) :
    ∃ z' ∈ Γ.1, z'.1 = p ∧ z = (boxMap o ε p, ε • z'.2.1, ε • z'.2.2.1, z'.2.2.2) := by
  have hmem : z ∈ (innerFigure D.figure).1 :=
    ⟨hz, hzp ▸ hcube p (columnSlab_subset_column hp)⟩
  rw [hfig] at hmem
  rcases hmem with hmem | ⟨z', hz', rfl⟩
  · exact absurd ⟨p, hp, hzp.symm⟩ (hrest z hmem)
  · obtain rfl := boxMap_injective hε.ne' hzp
    exact ⟨z', hz', rfl, by simp [fderiv_boxMap]⟩

/-- **The straight ends cut by small squares.** -/
theorem IsStraightBall.exists_cut (hΓ : IsStraightBall X Y δ Γ) (hε : 0 < ε)
    (hcube : ∀ p ∈ column, boxMap o ε p ∈ openCube)
    (hfig : innerFigure D.figure = rest ⊔ Γ.map (boxMap o ε))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ boxMap o ε '' columnSlab)
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ boxMap o ε '' column)
    {h : ℝ} (h0 : 0 < h) (hh : 2 * h < δ)
    (hsmall : ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
      (h / 2 < a.1.2 ∧ a.1.2 < 1 - h / 2) ∧
        ∀ b ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts, a ≠ b → h < |a.1.2 - b.1.2|)
    (τ : Bool → ℝ) (hτ₀ : τ false ∈ Icc (-h) 0) (hτ₁ : τ true ∈ Icc (1 - h) 1) :
    ∃ (D₁ : Diagram A B) (f : Bool → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool → Arrow C),
      D₁.figure.1 = {z ∈ D.figure.1 |
        ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
          z.1 ∉ cutSegment (cutOrigin o ε h (τ top) a) (ε * h)} ∧
      D₁.figure.2 = D.figure.2 ∪ {w | ∃ top, ∃ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
        w = (unitSquare.domRestrict (cutSquare (cutOrigin o ε h (τ top) a) (ε * h)), f top a)} := by
  classical
  have hδ := hΓ.pos
  have hδ' := hΓ.lt
  let I : Set (Bool × (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
    {i | i.2 ∈ (RibbonDiagramB.boundary (faceRow X Y i.1)).pts}
  have : Finite I := by
    refine Set.Finite.to_subtype (((Set.toFinite (univ : Set Bool)).prod
      ((RibbonDiagramB.boundary X).finite.union (RibbonDiagramB.boundary Y).finite)).subset ?_)
    rintro ⟨top, a⟩ ha
    refine ⟨mem_univ _, ?_⟩
    cases top
    exacts [Or.inl ha, Or.inr ha]
  have hbox : ∀ (top : Bool) a, a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts →
      ∀ p ∈ boxColumn,
        (1 / 2 - h / 2 + h * p.1, a.1.2 - h / 2 + h * p.2.1, τ top + h * p.2.2) ∈ columnSlab ∧
        |a.1.2 - h / 2 + h * p.2.1 - a.1.2| ≤ h / 2 ∧
        if top then 1 - δ < τ top + h * p.2.2 else τ top + h * p.2.2 < δ := by
    intro top a ha p hp
    obtain ⟨⟨h1, h2⟩, -⟩ := hsmall top a ha
    obtain ⟨⟨⟨p1, p1'⟩, p2, p2'⟩, p3, p3'⟩ := hp
    have q1 : h * p.1 ∈ Icc 0 h := ⟨mul_nonneg h0.le p1, mul_le_of_le_one_right h0.le p1'⟩
    have q2 : h * p.2.1 ∈ Icc 0 h := ⟨mul_nonneg h0.le p2, mul_le_of_le_one_right h0.le p2'⟩
    have q3 : h * p.2.2 ∈ Icc (-h / 2) (3 * h / 2) :=
      ⟨by nlinarith, by nlinarith⟩
    have hy : |a.1.2 - h / 2 + h * p.2.1 - a.1.2| ≤ h / 2 :=
      abs_le.2 ⟨by linarith [q2.1], by linarith [q2.2]⟩
    have hb : (if top then 1 - δ < τ top + h * p.2.2 else τ top + h * p.2.2 < δ) ∧
        τ top + h * p.2.2 ∈ Ioo (-1 : ℝ) 2 := by
      cases top <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        refine ⟨?_, ?_, ?_⟩ <;>
          linarith [q3.1, q3.2, hτ₀.1, hτ₀.2, hτ₁.1, hτ₁.2]
    exact ⟨⟨⟨⟨by linarith [q1.1], by linarith [q1.2]⟩,
      by linarith [q2.1], by linarith [q2.2]⟩, hb.2⟩, hy, hb.1⟩
  have hrow : ∀ i : I, D.HasRow (cutOrigin o ε h (τ i.1.1) i.1.2) (ε * h) (1 / 2)
      (RibbonDiagramB.point (i.1.2.2.2.1, i.1.2.2.2.2)) ∅ := by
    rintro ⟨⟨top, a⟩, ha⟩
    obtain ⟨a1, a2, -⟩ := RibbonDiagramB.boundary_point_shape ha
    have hpt : ∀ t, linePt (cutOrigin o ε h (τ top) a) (ε * h)
        (((1 / 2, 1 / 2), (1, 0), a.2.2.1, a.2.2.2) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) t =
          boxMap o ε (1 / 2, a.1.2, τ top + h * t) := fun t => by
      rw [linePt, boxMap_cutOrigin]
      congr 1
      simp only [Prod.ext_iff]
      refine ⟨?_, ?_, trivial⟩ <;> ring
    refine
      { ε_pos := mul_pos hε h0
        w_pos := by norm_num
        middle := fun b hb => by obtain rfl := hb; exact ⟨rfl, rfl⟩
        margin := fun b hb => by obtain rfl := hb; norm_num
        apart := fun b hb b' hb' hne => absurd (hb.trans hb'.symm) hne
        subset := empty_subset _
        mem_openCube := fun p hp => by
          rw [boxMap_cutOrigin]
          exact hcube _ (columnSlab_subset_column (hbox top a ha p hp).1)
        squares := fun b hb => hb.elim
        coupons := fun x hx q hq => ?_
        ribbons := fun z => ⟨?_, ?_⟩ }
    · obtain ⟨p, hp, e⟩ := hq
      rw [boxMap_cutOrigin] at e
      obtain ⟨hcol, -, hband⟩ := hbox top a ha p hp
      have hxG : x ∈ (innerFigure D.figure).2 := hx
      rw [hfig] at hxG
      rcases hxG with hxG | ⟨w, hw, rfl⟩
      · exact absurd ⟨_, columnSlab_subset_column hcol, e⟩ (hrest' x hxG q)
      · have hm := hΓ.coupons w hw q
        rw [← boxMap_injective hε.ne' e] at hm
        cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hband <;>
          exact absurd hm.2 fun hm => by linarith [hm.1, hm.2]
    · rintro ⟨hz, p, hp, e⟩
      rw [boxMap_cutOrigin] at e
      obtain ⟨hcol, hnear, hband⟩ := hbox top a ha p hp
      obtain ⟨z', hz', hz'1, rfl⟩ := mem_map_of_mem_figure hε hcube hfig hrest hz hcol e.symm
      have hline : z' ∈ rowLines (faceRow X Y top) (fun a _ => a)
          (if top then Ico (1 - δ) 2 else Ioc (-1) δ) := by
        cases top <;> simp only [faceRow, Bool.false_eq_true, if_false, if_true] at hband ⊢
        exacts [(hΓ.bottom z').1 ⟨hz', by rw [hz'1]; exact hband.le⟩,
          (hΓ.top z').1 ⟨hz', by rw [hz'1]; exact hband.le⟩]
      obtain ⟨b, hb, t, -, x, hx, y, hy, k, rfl⟩ := hline
      obtain rfl : b = a := by
        by_contra hne
        have hfar := ((hsmall top a ha).2 b hb (Ne.symm hne)).trans_eq (abs_sub_comm _ _)
        simp only [Prod.mk.injEq] at hz'1
        rw [← hz'1.2.1] at hnear
        linarith
      simp only [Prod.mk.injEq] at hz'1
      obtain ⟨e1, e2, e3⟩ := hz'1
      refine ⟨((1 / 2, 1 / 2), (1, 0), b.2.2.1, b.2.2.2), rfl, p.2.2, hp.2, fun h' => h'.elim,
        ε * x, mul_pos hε hx, ε * y, mul_pos hε hy, ε * k, ?_⟩
      rw [hpt]
      simp only [Prod.ext_iff, deriv_const', Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul, boxMap]
      refine ⟨⟨?_, ?_, trivial⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, trivial⟩ <;>
        first | ring1 | linear_combination -ε * e1 | linear_combination -ε * e2
    · rintro ⟨b, rfl, t, ht, -, x, hx, y, hy, k, rfl⟩
      refine ⟨?_, Diagram.HasRow.linePt_mem (P := RibbonDiagramB.point (a.2.2.1, a.2.2.2)) rfl ht⟩
      have hmem : (a.1.1, a.1.2, t) ∈ boxColumn :=
        ⟨⟨⟨by rw [a1]; norm_num, by rw [a1]; norm_num⟩,
          Ioo_subset_Icc_self (RibbonDiagramB.boundary_point_shape ha).2.2⟩, ht⟩
      obtain ⟨hcol, -, hband⟩ := hbox top a ha _ hmem
      set z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
        ((1 / 2, a.1.2, τ top + h * t), (x / ε * outward a.2.2.2) • ((0, 0, 1) : ℝ × ℝ × ℝ),
          (y / ε) • ((1, 0, 0) : ℝ × ℝ × ℝ) + (k / ε) • ((0, 0, 1) : ℝ × ℝ × ℝ), a.2.2.1) with hz'
      have hline : ∀ S : Set ℝ, τ top + h * t ∈ S →
          z' ∈ rowLines (faceRow X Y top) (fun a _ => a) S := fun S hS =>
        ⟨a, ha, _, hS, x / ε, div_pos hx hε, y / ε, div_pos hy hε, k / ε, by simp [hz']⟩
      have hz'G : z' ∈ Γ.1 := by
        cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hband
        · exact ((hΓ.bottom z').2 (hline _ ⟨hcol.2.1, hband.le⟩)).1
        · exact ((hΓ.top z').2 (hline _ ⟨hband.le, hcol.2.2⟩)).1
      have hin : (fun z => (boxMap o ε z.1, fderiv ℝ (boxMap o ε) z.1 z.2.1,
          fderiv ℝ (boxMap o ε) z.1 z.2.2.1, z.2.2.2)) z' ∈ (innerFigure D.figure).1 := by
        rw [hfig]
        exact Or.inr (mem_image_of_mem _ hz'G)
      convert hin.1 using 1
      rw [hpt]
      simp only [hz', fderiv_boxMap, Prod.ext_iff, smul_apply,
        ContinuousLinearMap.id_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
      simp only [true_and, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  obtain ⟨D₁, f, h1, h2⟩ := exists_cut_squares D
    (fun i : I => cutOrigin o ε h (τ i.1.1) i.1.2) (fun _ => ε * h)
    (fun i => (i.1.2.2.2.1, i.1.2.2.2.2)) hrow (by
      rintro ⟨⟨top, a⟩, ha⟩ ⟨⟨top', b⟩, hb⟩ hne
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      simp only [boxMap_cutOrigin] at e
      obtain ⟨-, hnear, hband⟩ := hbox top a ha p hp
      obtain ⟨-, hnear', hband'⟩ := hbox top' b hb q hq
      have e' := boxMap_injective hε.ne' e
      simp only [Prod.mk.injEq] at e'
      rw [e'.2.2] at hband'
      obtain rfl : top = top' := by
        cases top <;> cases top' <;>
          simp only [Bool.false_eq_true, if_false, if_true] at hband hband' ⊢ <;>
          exact absurd hband' (by linarith)
      have hab : a ≠ b := fun e => hne (by subst e; rfl)
      have hfar := (hsmall top a ha).2 b hb hab
      rw [e'.2.1] at hnear'
      rw [abs_le] at hnear hnear'
      rcases le_or_gt (a.1.2 - b.1.2) 0 with h' | h'
      · rw [abs_of_nonpos h'] at hfar; linarith
      · rw [abs_of_pos h'] at hfar; linarith)
  refine ⟨D₁, fun top a => if hi : (top, a) ∈ I then f ⟨(top, a), hi⟩ else Arrow.mk (𝟙 a.2.2.1),
    h1.trans (Set.ext fun z => ?_), h2.trans (congrArg _ (Set.ext fun w => ?_))⟩
  · exact and_congr_right fun _ =>
      ⟨fun hz top a ha => hz ⟨(top, a), ha⟩, fun hz i => hz i.1.1 i.1.2 i.2⟩
  · constructor
    · rintro ⟨⟨⟨top, a⟩, ha⟩, rfl⟩
      exact ⟨top, a, ha, by simp [show (top, a) ∈ I from ha]⟩
    · rintro ⟨top, a, ha, rfl⟩
      exact ⟨⟨(top, a), ha⟩, by simp [show (top, a) ∈ I from ha]⟩

end SkeinStructure.GraphBasis

end
