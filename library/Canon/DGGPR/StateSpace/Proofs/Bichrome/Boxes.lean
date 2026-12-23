import Canon.Lemmas.DGGPR.CubeFamily
import Canon.Lemmas.DGGPR.InCube
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# A graph in a box of an expression

When one part of an expression in elementary graphs lies between straight ribbons, the figure of the
expression is the figure of this part in a column, which an affine map carries into the cube, and a
figure outside the column, which does not depend on the part.

## Main definitions

* `DGGPR.boxPlace`: the affine maps.
* `DGGPR.IsBox`: an expression with a variable part between straight ribbons.

## Main results

* `DGGPR.isBox_id`, `DGGPR.IsBox.comp_left`, `DGGPR.IsBox.comp_right`, `DGGPR.IsBox.tensor_left`,
  `DGGPR.IsBox.tensor_right`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

noncomputable section

namespace DGGPR

open Spanning (columnFigure columnSlab shift)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The affine map of the cube onto the box `[0, 1] × [a, a + s] × [h, h + r]`. -/
def boxPlace (a s h r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, a + s * p.2.1, h + r * p.2.2)

variable {a s h r : ℝ}

theorem contDiff_boxPlace (a s h r : ℝ) : ContDiff ℝ ⊤ (boxPlace a s h r) := by
  unfold boxPlace
  fun_prop

theorem differentiable_boxPlace (a s h r : ℝ) : Differentiable ℝ (boxPlace a s h r) :=
  (contDiff_boxPlace a s h r).differentiable (by simp)

theorem fderiv_boxPlace (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (boxPlace a s h r) p v = (v.1, s * v.2.1, r * v.2.2) := by
  have e : HasFDerivAt (boxPlace a s h r)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((s • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (r • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
    refine (hasFDerivAt_fst).prodMk (HasFDerivAt.prodMk ?_ ?_)
    · exact ((hasFDerivAt_snd (p := p)).fst.const_mul s).const_add a
    · exact ((hasFDerivAt_snd (p := p)).snd.const_mul r).const_add h
  rw [e.fderiv]
  rfl

theorem injective_boxPlace (hs : 0 < s) (hr : 0 < r) : Function.Injective (boxPlace a s h r) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ e
  simp only [boxPlace, Prod.mk.injEq, add_right_inj, mul_right_inj' hs.ne',
    mul_right_inj' hr.ne'] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

/-- Vertical ribbons over the points of a face, at the heights `J`. -/
def rods (A : Boundary C) (J : Set ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ a ∈ A.pts, ∃ t ∈ J, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((a.1.1, a.1.2, t), (0, 0, x * outward a.2.2.2), (y * a.2.1.1, y * a.2.1.2, w), a.2.2.1)}

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem image_rods (A : Boundary C) (J : Set ℝ) (hr : 0 < r) :
    (Figure.map (boxPlace 0 1 h r) (rods A J, ∅)).1 = rods A ((fun t => h + r * t) '' J) := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨a, ha, _, ⟨t, ht, rfl⟩, r * x, mul_pos hr hx, y, hy, r * w, ?_⟩
    simp only [fderiv_boxPlace, boxPlace]
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext (by simp) rfl))
    simp [mul_assoc]
  · rintro ⟨a, ha, _, ⟨t, ht, rfl⟩, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨a, ha, t, ht, r⁻¹ * x, mul_pos (inv_pos.2 hr) hx, y, hy, r⁻¹ * w, rfl⟩, ?_⟩
    simp only [fderiv_boxPlace, boxPlace]
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext (by simp [hr.ne']) rfl))
    simp [← mul_assoc, hr.ne']

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_rods (A : Boundary C) (J : Set ℝ) (hr : 0 < r) :
    Figure.map (boxPlace 0 1 h r) (rods A J, ∅) = (rods A ((fun t => h + r * t) '' J), ∅) :=
  Prod.ext (image_rods A J hr) (image_empty _)

theorem boxPlace_comp (a s h r a' s' h' r' : ℝ) : boxPlace a s h r ∘ boxPlace a' s' h' r' =
    boxPlace (a + s * a') (s * s') (h + r * h') (r * r') := by
  funext p
  simp only [boxPlace, Function.comp_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem squeeze_eq_boxPlace (top : Bool) : squeeze top = boxPlace 0 1 (level top / 2) (1 / 2) := by
  funext p
  simp only [boxPlace, squeeze]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem tube_lHalf_eq_boxPlace : (Block.tube fun _ => Block.lHalf) = boxPlace 0 (1 / 2) 0 1 := by
  funext p
  simp only [boxPlace, Block.tube, Block.lHalf, Block.app_rect]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem tube_rHalf_eq_boxPlace :
    (Block.tube fun _ => Block.rHalf) = boxPlace (1 / 2) (1 / 2) 0 1 := by
  funext p
  simp only [boxPlace, Block.tube, Block.rHalf, Block.app_rect]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem closure_columnSlab :
    closure columnSlab = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2 := by
  have e : columnSlab = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 := by
    ext p
    simp only [columnSlab, unitSquare, mem_ofPred_eq, mem_prod]
    tauto
  rw [e, closure_prod_eq, closure_prod_eq, closure_Icc, closure_Ioo (by norm_num)]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_rods_sep {A : Boundary C} {J : Set ℝ} :
    {z ∈ rods A J | z.1 ∈ columnSlab} = rods A (J ∩ Ioo (-1) 2) := by
  ext z
  constructor
  · rintro ⟨⟨a, ha, t, ht, h⟩, hz⟩
    refine ⟨a, ha, t, ⟨ht, ?_⟩, h⟩
    obtain ⟨x, -, y, -, w, rfl⟩ := h
    exact hz.2
  · rintro ⟨a, ha, t, ht, h⟩
    refine ⟨⟨a, ha, t, ht.1, h⟩, ?_⟩
    obtain ⟨x, -, y, -, w, rfl⟩ := h
    obtain ⟨h1, h2⟩ := A.mem_openSquare a ha
    exact ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, ht.2⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem rods_union (A : Boundary C) (J J' : Set ℝ) : rods A (J ∪ J') = rods A J ∪ rods A J' := by
  ext z
  constructor
  · rintro ⟨a, ha, t, ht | ht, h⟩
    exacts [Or.inl ⟨a, ha, t, ht, h⟩, Or.inr ⟨a, ha, t, ht, h⟩]
  · rintro (⟨a, ha, t, ht, h⟩ | ⟨a, ha, t, ht, h⟩)
    exacts [⟨a, ha, t, Or.inl ht, h⟩, ⟨a, ha, t, Or.inr ht, h⟩]

/-- The figure of the column, piece by piece. -/
theorem columnFigure_eq {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y) :
    columnFigure E = (rods (RibbonDiagramB.boundary X) (Ioc (-1) 0), ∅) ⊔ E.figure ⊔
      (rods (RibbonDiagramB.boundary Y) (Ico 1 2), ∅) := by
  have hX : ((RibbonDiagramB.boundary X).cylinder.map (shift (-1))).1 =
      rods (RibbonDiagramB.boundary X) (Icc (-1) 0) := by
    have e : shift (-1) = boxPlace 0 1 (-1) 1 := by
      funext p
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [boxPlace, shift] <;> ring
    rw [e]
    refine (image_rods _ (Icc 0 1) one_pos).trans (congrArg _ ?_)
    ext t
    simp only [mem_image, mem_Icc]
    exact ⟨by rintro ⟨u, hu, rfl⟩; constructor <;> linarith [hu.1, hu.2],
      fun ht => ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩
  have hY : ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).1 =
      rods (RibbonDiagramB.boundary Y) (Icc 1 2) := by
    have e : shift 1 = boxPlace 0 1 1 1 := by
      funext p
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [boxPlace, shift] <;> ring
    rw [e]
    refine (image_rods _ (Icc 0 1) one_pos).trans (congrArg _ ?_)
    ext t
    simp only [mem_image, mem_Icc]
    exact ⟨by rintro ⟨u, hu, rfl⟩; constructor <;> linarith [hu.1, hu.2],
      fun ht => ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩
  refine Prod.ext ?_ (by simp [columnFigure])
  have hcol : ∀ z ∈ E.figure.1, z.1 ∈ columnSlab := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cube_of_mem_figure E hz
    exact ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, lt_of_lt_of_le (by norm_num) h3.1,
      lt_of_le_of_lt h3.2 (by norm_num)⟩
  have h1 := mem_rods_sep (A := RibbonDiagramB.boundary X) (J := Icc (-1) 0)
  have h2 := mem_rods_sep (A := RibbonDiagramB.boundary Y) (J := Icc 1 2)
  rw [show Icc (-1 : ℝ) 0 ∩ Ioo (-1) 2 = Ioc (-1) 0 from by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1, by linarith [h.2]⟩⟩] at h1
  rw [show Icc (1 : ℝ) 2 ∩ Ioo (-1) 2 = Ico 1 2 from by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ico]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, by linarith [h.1], h.2⟩⟩] at h2
  simp only [columnFigure, hX, hY, Prod.fst_sup, sup_eq_union, ← h1, ← h2]
  ext z
  simp only [mem_ofPred_eq, mem_union]
  have := hcol z
  tauto

/-- The expression `K b` has its variable part `b` between straight ribbons in a box. -/
structure IsBox {X Y X' Y' : FreeMonoidalCategory (C × Bool)}
    (K : RibbonDiagramB C X Y → RibbonDiagramB C X' Y') (a s h r : ℝ) (H : Figure C) : Prop where
  pos_width : 0 < s
  pos_height : 0 < r
  le_left : 0 ≤ a
  le_right : a + s ≤ 1
  le_bottom : r ≤ h
  le_top : h + 2 * r ≤ 1
  figure_eq : ∀ b, (K b).figure = H ⊔ (columnFigure b).map (boxPlace a s h r)
  fst_notMem : ∀ z ∈ H.1, z.1 ∉ boxPlace a s h r '' columnSlab
  snd_notMem : ∀ c ∈ H.2, ∀ q, c.1 q ∉ boxPlace a s h r '' closure columnSlab

/-- **A graph between straight ribbons.** -/
theorem isBox_id (X Y : FreeMonoidalCategory (C × Bool)) :
    IsBox (fun b : RibbonDiagramB C X Y => ((RibbonDiagramB.id X).comp b).comp (.id Y))
      0 1 (1 / 4) (1 / 4)
      (rods (RibbonDiagramB.boundary X) {0} ∪ rods (RibbonDiagramB.boundary Y) (Icc (3 / 4) 1),
        ∅) := by
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, le_rfl, by norm_num, fun b => ?_, ?_,
    fun c hc => hc.elim⟩
  · have hcyl : ∀ (A : Boundary C) (h r : ℝ), 0 < r → A.cylinder.map (boxPlace 0 1 h r) =
        (rods A (Icc h (h + r)), ∅) := fun A h r hr => (map_rods A _ hr).trans (by
      congr 2
      ext t
      simp only [mem_image, mem_Icc]
      exact ⟨by rintro ⟨u, hu, rfl⟩; constructor <;> nlinarith [hu.1, hu.2],
        fun ht => ⟨(t - h) / r, ⟨div_nonneg (by linarith [ht.1]) hr.le,
          (div_le_one hr).2 (by linarith [ht.2])⟩, by field_simp; ring⟩⟩)
    simp only [RibbonDiagramB.figure]
    rw [Figure.map_sup, squeeze_eq_boxPlace, squeeze_eq_boxPlace,
      Figure.map_map (differentiable_boxPlace _ _ _ _) (differentiable_boxPlace _ _ _ _),
      Figure.map_map (differentiable_boxPlace _ _ _ _) (differentiable_boxPlace _ _ _ _),
      boxPlace_comp, boxPlace_comp, columnFigure_eq, Figure.map_sup, Figure.map_sup,
      map_rods _ _ (by norm_num), map_rods _ _ (by norm_num), hcyl _ _ _ (by norm_num)]
    simp only [level, Bool.false_eq_true, if_false, if_true]
    rw [show boxPlace (0 + 1 * 0) (1 * 1) (0 / 2 + 1 / 2 * (0 / 2)) (1 / 2 * (1 / 2)) =
        boxPlace 0 1 0 (1 / 4) by norm_num, hcyl _ _ _ (by norm_num),
      show boxPlace (0 + 1 * 0) (1 * 1) (0 / 2 + 1 / 2 * (1 / 2)) (1 / 2 * (1 / 2)) =
        boxPlace 0 1 (1 / 4) (1 / 4) by norm_num,
      show Icc (0 : ℝ) (0 + 1 / 4) = {0} ∪ (fun t => 1 / 4 + 1 / 4 * t) '' Ioc (-1) 0 by
        ext t
        simp only [mem_Icc, mem_union, mem_singleton_iff, mem_image, mem_Ioc]
        refine ⟨fun ht => or_iff_not_imp_left.2 fun h =>
          ⟨4 * t - 1, ⟨?_, by linarith [ht.2]⟩, by ring⟩, ?_⟩
        · linarith [lt_of_le_of_ne ht.1 (Ne.symm h)]
        · rintro (rfl | ⟨u, hu, rfl⟩)
          · norm_num
          · constructor <;> linarith [hu.1, hu.2],
      show Icc (1 / 2 : ℝ) (1 / 2 + 1 / 2) =
          Icc (3 / 4) 1 ∪ (fun t => 1 / 4 + 1 / 4 * t) '' Ico 1 2 by
        ext t
        simp only [mem_Icc, mem_union, mem_image, mem_Ico]
        refine ⟨fun ht => or_iff_not_imp_left.2 fun h =>
          ⟨4 * t - 1, ⟨by linarith [ht.1], ?_⟩, by ring⟩, ?_⟩
        · by_contra h'
          exact h ⟨by linarith, by linarith [ht.2]⟩
        · rintro (ht | ⟨u, hu, rfl⟩)
          · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          · constructor <;> linarith [hu.1, hu.2], rods_union, rods_union]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sup, sup_eq_union]
      ext z
      simp only [mem_union]
      tauto
    · simp
  · rintro z hz ⟨p, ⟨-, hp⟩, e⟩
    have e' : 1 / 4 + 1 / 4 * p.2.2 = z.1.2.2 := congrArg (fun q => q.2.2) e
    rcases hz with ⟨a, -, t, rfl, x, -, y, -, w, rfl⟩ | ⟨a, -, t, ht, x, -, y, -, w, rfl⟩
    · simp only at e'
      linarith [hp.1]
    · simp only at e'
      linarith [hp.2, ht.1]

variable {X Y X' Y' X'' Y'' : FreeMonoidalCategory (C × Bool)}
  {K : RibbonDiagramB C X Y → RibbonDiagramB C X' Y'} {H : Figure C}

/-- The column of a box lies in the cube. -/
theorem IsBox.column_subset (hK : IsBox K a s h r H) :
    boxPlace a s h r '' columnSlab ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rintro _ ⟨p, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
  have := hK.pos_width
  have := hK.pos_height
  have := hK.le_left
  have := hK.le_right
  have := hK.le_bottom
  have := hK.le_top
  refine ⟨h1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [boxPlace]
  · have := mul_nonneg hK.pos_width.le h2.1
    linarith
  · have := mul_le_of_le_one_right hK.pos_width.le h2.2
    linarith
  · nlinarith
  · nlinarith

theorem IsBox.closure_subset (hK : IsBox K a s h r H) :
    boxPlace a s h r '' closure columnSlab ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [closure_columnSlab]
  rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩
  have := hK.pos_width
  have := hK.pos_height
  have := hK.le_left
  have := hK.le_right
  have := hK.le_bottom
  have := hK.le_top
  refine ⟨h1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [boxPlace]
  · have := mul_nonneg hK.pos_width.le h2.1
    linarith
  · have := mul_le_of_le_one_right hK.pos_width.le h2.2
    linarith
  · nlinarith [h3.1]
  · nlinarith [h3.2]

/-- A larger expression. -/
theorem IsBox.place (hK : IsBox K a s h r H)
    {K' : RibbonDiagramB C X Y → RibbonDiagramB C X'' Y''} {a' s' h' r' : ℝ} {T : Figure C}
    (hs : 0 < s') (hr : 0 < r') (ha : 0 ≤ a') (ha' : a' + s' ≤ 1) (hh : 0 ≤ h') (hh' : h' + r' ≤ 1)
    (he : ∀ b, (K' b).figure = (K b).figure.map (boxPlace a' s' h' r') ⊔ T)
    (h1 : ∀ z ∈ T.1,
      z.1 ∉ boxPlace a' s' h' r' '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (h2 : ∀ c ∈ T.2, ∀ q,
      c.1 q ∉ boxPlace a' s' h' r' '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    IsBox K' (a' + s' * a) (s' * s) (h' + r' * h) (r' * r) (H.map (boxPlace a' s' h' r') ⊔ T) := by
  have k1 := hK.pos_width
  have k2 := hK.pos_height
  have k3 := hK.le_left
  have k4 := hK.le_right
  have k5 := hK.le_bottom
  have k6 := hK.le_top
  have hi := injective_boxPlace (a := a') (h := h') hs hr
  refine ⟨mul_pos hs k1, mul_pos hr k2, by positivity, ?_, ?_, ?_, fun b => ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [he, hK.figure_eq, Figure.map_sup,
      Figure.map_map (differentiable_boxPlace _ _ _ _) (differentiable_boxPlace _ _ _ _),
      boxPlace_comp, sup_right_comm]
  · rw [← boxPlace_comp, image_comp]
    rintro z (⟨z, hz, rfl⟩ | hz)
    · rintro ⟨p, hp, e⟩
      exact hK.fst_notMem z hz (hi e ▸ hp)
    · exact fun h => h1 z hz (image_mono hK.column_subset h)
  · rw [← boxPlace_comp, image_comp]
    rintro c (⟨c, hc, rfl⟩ | hc) q
    · rintro ⟨p, hp, e⟩
      exact hK.snd_notMem c hc q (hi e ▸ hp)
    · exact fun h => h2 c hc q (image_mono hK.closure_subset h)

/-- A box in the lower part of a composite. -/
theorem IsBox.comp_left (hK : IsBox K a s h r H) (E : RibbonDiagramB C Y' Y'') :
    IsBox (fun b => (K b).comp E) (0 + 1 * a) (1 * s) (0 + 1 / 2 * h) (1 / 2 * r)
      (H.map (boxPlace 0 1 0 (1 / 2)) ⊔ E.figure.map (squeeze true)) := by
  have e : squeeze false = boxPlace 0 1 0 (1 / 2) := by
    rw [squeeze_eq_boxPlace]
    norm_num [level]
  refine hK.place one_pos (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (fun b => by rw [← e]; rfl) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    have e' : 0 + 1 / 2 * p.2.2 = (level true + z.1.2.2) / 2 := congrArg (fun q => q.2.2) e
    simp only [level, if_true] at e'
    linarith [hp.2.2.2, (mem_cube_of_mem_figure E hz).2.1]
  · rintro _ ⟨c, hc, rfl⟩ q ⟨p, hp, e⟩
    have e' : 0 + 1 / 2 * p.2.2 = (level true + (c.1 q).2.2) / 2 := congrArg (fun q => q.2.2) e
    simp only [level, if_true] at e'
    linarith [hp.2.2.2, (RibbonDiagramB.mem_openCube_of_mem_figure_snd E hc q).2.1]

/-- A box in the upper part of a composite. -/
theorem IsBox.comp_right (hK : IsBox K a s h r H) (E : RibbonDiagramB C X'' X') :
    IsBox (fun b => E.comp (K b)) (0 + 1 * a) (1 * s) (1 / 2 + 1 / 2 * h) (1 / 2 * r)
      (H.map (boxPlace 0 1 (1 / 2) (1 / 2)) ⊔ E.figure.map (squeeze false)) := by
  have e : squeeze true = boxPlace 0 1 (1 / 2) (1 / 2) := by
    rw [squeeze_eq_boxPlace]
    norm_num [level]
  refine hK.place one_pos (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun b => by rw [← e, sup_comm]; rfl) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    have e' : 1 / 2 + 1 / 2 * p.2.2 = (level false + z.1.2.2) / 2 := congrArg (fun q => q.2.2) e
    simp only [level, Bool.false_eq_true, if_false] at e'
    linarith [hp.2.2.1, (mem_cube_of_mem_figure E hz).2.2]
  · rintro _ ⟨c, hc, rfl⟩ q ⟨p, hp, e⟩
    have e' : 1 / 2 + 1 / 2 * p.2.2 = (level false + (c.1 q).2.2) / 2 := congrArg (fun q => q.2.2) e
    simp only [level, Bool.false_eq_true, if_false] at e'
    linarith [hp.2.2.1, (RibbonDiagramB.mem_openCube_of_mem_figure_snd E hc q).2.2]

/-- A box in the first part of a juxtaposition. -/
theorem IsBox.tensor_left (hK : IsBox K a s h r H) (E : RibbonDiagramB C X'' Y'') :
    IsBox (fun b => (K b).tensor E) (0 + 1 / 2 * a) (1 / 2 * s) (0 + 1 * h) (1 * r)
      (H.map (boxPlace 0 (1 / 2) 0 1) ⊔ E.figure.map (boxPlace (1 / 2) (1 / 2) 0 1)) := by
  refine hK.place (by norm_num) one_pos le_rfl (by norm_num) le_rfl (by norm_num)
    (fun b => by rw [← tube_lHalf_eq_boxPlace, ← tube_rHalf_eq_boxPlace]; rfl) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    have e' : 0 + 1 / 2 * p.2.1 = 1 / 2 + 1 / 2 * z.1.2.1 := congrArg (fun q => q.2.1) e
    linarith [hp.2.1.2, (mem_cube_of_mem_figure E hz).1.2.1]
  · rintro _ ⟨c, hc, rfl⟩ q ⟨p, hp, e⟩
    have e' : 0 + 1 / 2 * p.2.1 = 1 / 2 + 1 / 2 * (c.1 q).2.1 := congrArg (fun q => q.2.1) e
    linarith [hp.2.1.2, (RibbonDiagramB.mem_openCube_of_mem_figure_snd E hc q).1.2.1]

/-- A box in the second part of a juxtaposition. -/
theorem IsBox.tensor_right (hK : IsBox K a s h r H) (E : RibbonDiagramB C X'' Y'') :
    IsBox (fun b => E.tensor (K b)) (1 / 2 + 1 / 2 * a) (1 / 2 * s) (0 + 1 * h) (1 * r)
      (H.map (boxPlace (1 / 2) (1 / 2) 0 1) ⊔ E.figure.map (boxPlace 0 (1 / 2) 0 1)) := by
  refine hK.place (by norm_num) one_pos (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun b => by rw [← tube_lHalf_eq_boxPlace, ← tube_rHalf_eq_boxPlace, sup_comm]; rfl) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    have e' : 1 / 2 + 1 / 2 * p.2.1 = 0 + 1 / 2 * z.1.2.1 := congrArg (fun q => q.2.1) e
    linarith [hp.2.1.1, (mem_cube_of_mem_figure E hz).1.2.2]
  · rintro _ ⟨c, hc, rfl⟩ q ⟨p, hp, e⟩
    have e' : 1 / 2 + 1 / 2 * p.2.1 = 0 + 1 / 2 * (c.1 q).2.1 := congrArg (fun q => q.2.1) e
    linarith [hp.2.1.1, (RibbonDiagramB.mem_openCube_of_mem_figure_snd E hc q).1.2.2]

end DGGPR

end
