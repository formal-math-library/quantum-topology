import Canon.DGGPR.StateSpace.Proofs.Bichrome.GuideCap
import Canon.Lemmas.RibbonDiagram.SplitFigure

/-!
# The expression of a cap of two strands

A cap on two strands with room on their left is an expression: the strands slide to the right, and
there is a cap on them.  The arch of a site, read in the column about two strands, is carried onto
two long strands with this cap.

## Main definitions

* `FieldTheoryResults.DGGPR.guideCap`: the expression.
* `FieldTheoryResults.DGGPR.longGuide`: two long strands with a cap.

## Main results

* `FieldTheoryResults.DGGPR.figure_guideCap`: its figure.
* `FieldTheoryResults.DGGPR.exists_guideCarry`: the motion.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
open DGGPR DGGPR.Finger DGGPR.Spanning

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- The places of the sliding strands. -/
def guideCurve (h r a u : ℝ) : ℝ :=
  a + slideShare h r u * (3 / 8 - a / 3)

theorem contDiff_guideCurve {h r : ℝ} (a : ℝ) : ContDiff ℝ ∞ (guideCurve h r a) :=
  contDiff_const.add (contDiff_slideShare.mul contDiff_const)

variable {C : Type u}

/-- Curves that agree near the heights of a set have the same ribbons there. -/
theorem rowLines_congr {X : FreeMonoidalCategory (C × Bool)} {γ γ' : ℝ → ℝ → ℝ} {S : Set ℝ}
    (h : ∀ a ∈ (RibbonDiagramB.boundary X).pts, ∀ u ∈ S, γ a.1.2 =ᶠ[𝓝 u] γ' a.1.2) :
    rowLines X γ S = rowLines X γ' S := by
  refine Set.ext fun z => exists_congr fun a => and_congr_right fun ha => exists_congr fun u =>
    and_congr_right fun hu => ?_
  rw [(h a ha u hu).deriv_eq, (h a ha u hu).self_of_nhds]

theorem rowLines_union (X : FreeMonoidalCategory (C × Bool)) (γ : ℝ → ℝ → ℝ) (S S' : Set ℝ) :
    rowLines X γ (S ∪ S') = rowLines X γ S ∪ rowLines X γ S' := by
  ext z
  constructor
  · rintro ⟨a, ha, u, hu | hu, h⟩
    exacts [Or.inl ⟨a, ha, u, hu, h⟩, Or.inr ⟨a, ha, u, hu, h⟩]
  · rintro (⟨a, ha, u, hu, h⟩ | ⟨a, ha, u, hu, h⟩)
    exacts [⟨a, ha, u, Or.inl hu, h⟩, ⟨a, ha, u, Or.inr hu, h⟩]

variable [Category.{v} C]

/-- **The slide carries short strands to sliding strands** with a cap on the right. -/
theorem map_slide_shortGuide {h r : ℝ} (hr : 0 < r) (A : C)
    {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : Differentiable ℝ H)
    (hHs : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) → p.2.1 ∈ Icc (9 / 25 : ℝ) (77 / 100) →
      H p = (p.1, p.2.1 + slideShare h r p.2.2 * (3 / 8 - p.2.1 / 3), p.2.2)) :
    (shortGuide A h r).map H =
      (rowLines (archRow A) (guideCurve h r) (Ioc (-18) (h + r / 2)), ∅) ⊔
        (capFigure guideSide guideRise A).map (boxPlace (1 / 2) (1 / 2) (h + r / 2) (r / 4)) := by
  have hbend : BendsLines H id (guideCurve h r) {3 / 8, 3 / 4} :=
    bendsLines_of_eventually hH differentiable_id (fun t => by simp)
      (fun a => (contDiff_guideCurve a).differentiable (by simp))
      (X := fun _ x => x) (fun _ => rfl) (fun _ => by simp) fun a ha t => by
        filter_upwards [Icc_mem_nhds (a := (3 / 8 : ℝ)) (b := 5 / 8) (by norm_num) (by norm_num)]
          with x hx
        refine hHs (x, a, t) hx ?_
        rcases ha with rfl | rfl <;> constructor <;> norm_num
  rw [shortGuide, Figure.map_sup, Figure.map_map (differentiable_boxPlace _ _ _ _) hH]
  refine congrArg₂ (· ⊔ ·) (Prod.ext ?_ (image_empty _)) (Figure.map_congr ?_ fun w hw => hw.elim)
  · exact (image_rowLines hbend (fun a ha => place_archRow A ha) _).trans (by rw [image_id])
  · rintro _ ⟨s, hs, a, -, b, -, c, rfl⟩
    obtain ⟨h1, h2⟩ := guide_mem s hs
    have hopen : IsOpen (Ioo (3 / 8 : ℝ) (5 / 8) ×ˢ Ioo (6 / 25 : ℝ) (19 / 25) ×ˢ
        Ioo (-(1 / 2) : ℝ) (4 / 5)) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    filter_upwards [hopen.mem_nhds (x := ((1 / 2 : ℝ), guideSide s, guideRise s))
      ⟨⟨by norm_num, by norm_num⟩, h1, by linarith [h2.1], by linarith [h2.2]⟩] with p hp
    obtain ⟨hx, hy, hz⟩ := hp
    have e : 2 / r * (h + r / 2 + r / 4 * p.2.2 - h) = 1 + p.2.2 / 2 := by
      field_simp
      ring
    have hq := hHs (p.1, 3 / 16 + 3 / 4 * p.2.1, h + r / 2 + r / 4 * p.2.2)
      (Ioo_subset_Icc_self hx) ⟨by simp only; linarith [hy.1], by simp only; linarith [hy.2]⟩
    refine hq.trans ?_
    simp only [boxPlace]
    rw [slideShare_eq hr (by nlinarith [hz.2]), e,
      smoothStep_of_ge (by norm_num) (by linarith [hz.1])]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only
    ring

/-! ### The conjugate of a map of the cube -/

/-- A supported map of the cube in a box. -/
theorem exists_boxConj {Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}
    (hΘ : ∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1))) {K : Set (ℝ × ℝ × ℝ)} (hK : ∀ x ∉ K, Θ x = x) (a h : ℝ) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) :
    ∃ Θ' : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ p, Θ' (boxPlace a s h r p) = boxPlace a s h r (Θ p)) ∧
      spaceManifoldOrientation.Preserves spaceManifoldOrientation Θ' ∧
      ∀ x ∉ boxPlace a s h r '' K, Θ' x = x := by
  have h1 : ∀ p, boxPlace (-(a / s)) s⁻¹ (-(h / r)) r⁻¹ (boxPlace a s h r p) = p := fun p => by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [boxPlace] <;> field_simp <;> ring
  have h2 : ∀ p, boxPlace a s h r (boxPlace (-(a / s)) s⁻¹ (-(h / r)) r⁻¹ p) = p := fun p => by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [boxPlace] <;> field_simp <;> ring
  let A : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := boxPlace a s h r
      invFun := boxPlace (-(a / s)) s⁻¹ (-(h / r)) r⁻¹
      left_inv := h1
      right_inv := h2
      contMDiff_toFun := ((contDiff_boxPlace a s h r).of_le le_top).contMDiff
      contMDiff_invFun := ((contDiff_boxPlace _ _ _ _).of_le le_top).contMDiff }
  refine ⟨A.symm.trans (Θ.trans A), fun p => ?_, ?_, fun x hx => ?_⟩
  · show A (Θ (A.symm (A p))) = _
    rw [A.symm_apply_apply]
    rfl
  · have hA : spaceManifoldOrientation.Preserves spaceManifoldOrientation A := fun p =>
      preservesAt_space_of_det3_pos (f := A) (by
        show 0 < det3 (fderiv ℝ (boxPlace a s h r) p (1, 0, 0))
          (fderiv ℝ (boxPlace a s h r) p (0, 1, 0)) (fderiv ℝ (boxPlace a s h r) p (0, 0, 1))
        simp only [fderiv_boxPlace, det3]
        simpa using mul_pos hs hr)
    have hd : ∀ φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
        MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) φ := fun φ =>
      φ.contMDiff.mdifferentiable (by simp)
    have hA' := hA.of_inverse (g := A.symm) A.apply_symm_apply (hd A) (hd A.symm)
    have hΘo : spaceManifoldOrientation.Preserves spaceManifoldOrientation Θ := fun p =>
      preservesAt_space_of_det3_pos (hΘ p)
    exact (hA.comp hΘo (hd A) (hd Θ)).comp hA' ((hd A).comp (hd Θ)) (hd A.symm)
  · have h3 : A.symm x ∉ K := fun h => hx ⟨_, h, h2 x⟩
    show A (Θ (A.symm x)) = x
    rw [hK _ h3]
    exact h2 x

/-! ### The expression -/

variable [MonoidalCategory C] [RightRigidCategory C] {A : C}

variable (A) in
/-- Two strands slide to the right. -/
def guideSlide : RibbonDiagramB C (archRow A) (FreeMonoidalCategory.unit.tensor (capRow A)) :=
  .struct (α_ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) (.of (A, true))
    (.of (A, false))).hom

/-- A cap on two strands after their slide. -/
def guideCap (D : RibbonDiagramB C (capRow A) .unit) : RibbonDiagramB C (archRow A) .unit :=
  (guideSlide A).comp (((RibbonDiagramB.id .unit).tensor D).comp
    (.struct (λ_ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom))

theorem eval_guideCap [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (D : RibbonDiagramB C (capRow A) .unit) :
    RibbonDiagramB.eval θ (guideCap D) = ((λ_ A).hom ▷ (Aᘁ : C)) ≫ RibbonDiagramB.eval θ D := by
  have key : ∀ f : A ⊗ (Aᘁ : C) ⟶ 𝟙_ C,
      (α_ (𝟙_ C) A (Aᘁ : C)).hom ≫ (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom =
        ((λ_ A).hom ▷ (Aᘁ : C)) ≫ f := fun f => by simp
  exact key (RibbonDiagramB.eval θ D)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A strand that slides, in a box. -/
theorem map_tubeFigure_slide (c : C × Bool) {m m' : Block} {y y' : ℝ}
    (hm : ∀ x, m.app (x, 1 / 2) = (x, y)) (hm' : ∀ x, m'.app (x, 1 / 2) = (x, y')) (h : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ((RibbonDiagramB.point c).tubeFigure (Block.slide m m')).map (boxPlace 0 1 h r) =
      (rowLines (.of c) (fun _ u => y + smoothStep (1 / 3) (2 / 3) (r⁻¹ * (u - h)) * (y' - y))
        (Icc h (h + r)), ∅) := by
  have hcyl : (RibbonDiagramB.point c).cylinder =
      (rowLines (.of c) (fun a _ => a) (Icc 0 1), ∅) :=
    Prod.ext (Set.ext fun z => (mem_rowLines_straight (X := .of c)).symm) rfl
  have happ : ∀ x t, (Block.slide m m' t).app (x, 1 / 2) =
      (x, y + smoothStep (1 / 3) (2 / 3) t * (y' - y)) := fun x t => by
    have e : (Block.slide m m' t).app (x, 1 / 2) = (1 - smoothStep (1 / 3) (2 / 3) t) •
        m.app (x, 1 / 2) + smoothStep (1 / 3) (2 / 3) t • m'.app (x, 1 / 2) := by
      refine Prod.ext ?_ ?_ <;>
        simp only [Block.slide, Block.app, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul] <;> ring
    rw [e, hm, hm']
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have ht := (Block.contDiff_tube (Block.contDiff_slide m m')).differentiable (by simp)
  have hbend : BendsLines (boxPlace 0 1 h r ∘ Block.tube (Block.slide m m')) (fun t => h + r * t)
      (fun _ u => y + smoothStep (1 / 3) (2 / 3) (r⁻¹ * (u - h)) * (y' - y)) {1 / 2} :=
    bendsLines_of_eventually ((differentiable_boxPlace _ _ _ _).comp ht) (by fun_prop)
      (fun t => by
        have h1 : HasDerivAt (fun t => h + r * t) (r * 1) t :=
          ((hasDerivAt_id t).const_mul r).const_add h
        rw [h1.deriv, mul_one]
        exact hr)
      (fun a => ((contDiff_const.add (((contDiff_smoothStep _ _).comp (contDiff_const.mul
        (contDiff_id.sub contDiff_const))).mul contDiff_const)).differentiable (by simp)))
      (X := fun _ x => x) (fun _ => rfl) (fun _ => by simp) fun a ha t => by
        refine Eventually.of_forall fun x => ?_
        rw [ha]
        simp only [Function.comp_apply, Block.tube, happ, boxPlace, id]
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ hr.ne']
        simp
  rw [Boundary.tubeFigure, Figure.map_map ht (differentiable_boxPlace _ _ _ _), hcyl]
  refine Prod.ext ?_ (image_empty _)
  refine (image_rowLines hbend (fun a ha => ?_) _).trans ?_
  · rw [show a = _ from ha]
    rfl
  · refine congrArg (rowLines (.of c) _) (Set.ext fun t => ?_)
    simp only [mem_image, mem_Icc]
    exact ⟨by rintro ⟨u, hu, rfl⟩; constructor <;> nlinarith [hu.1, hu.2],
      fun ht => ⟨(t - h) / r, ⟨div_nonneg (by linarith [ht.1]) hr.le,
        (div_le_one hr).2 (by linarith [ht.2])⟩, by field_simp; ring⟩⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbons of the two strands. -/
theorem mem_rowLines_archRow {γ : ℝ → ℝ → ℝ} {S : Set ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ rowLines (archRow A) γ S ↔ ∃ top : Bool,
      z ∈ rowLines (.of (A, !top)) (fun _ => γ (9 / 16 + 3 / 16 * outward top)) S := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨top, rfl⟩ := (mem_pts_archRow A).1 ha
    exact ⟨top, _, rfl, h⟩
  · rintro ⟨top, a, rfl, h⟩
    exact ⟨_, (mem_pts_archRow A).2 ⟨top, rfl⟩, h⟩

/-- The slide of the strands, in a box. -/
theorem map_figure_guideSlide (A : C) (h : ℝ) {r : ℝ} (hr : 0 < r) :
    (guideSlide A).figure.map (boxPlace 0 1 h (r / 2)) =
      (rowLines (archRow A) (guideCurve h r) (Icc h (h + r / 2)), ∅) := by
  have e : (guideSlide A).figure =
      (RibbonDiagramB.point (A, true)).tubeFigure (Block.slide
          (Block.lHalf.comp (Block.rHalf.comp Block.one))
          (Block.rHalf.comp (Block.lHalf.comp Block.one))) ⊔
        (RibbonDiagramB.point (A, false)).tubeFigure (Block.slide
          (Block.rHalf.comp Block.one) (Block.rHalf.comp (Block.rHalf.comp Block.one))) := by
    simp only [guideSlide, RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends]
    simp [iSup_or, iSup_sup_eq]
  have happ : ∀ m : Block, ∀ x, m = Block.one → m.app (x, 1 / 2) = (x, 1 / 2) := by
    rintro _ x rfl
    simp [Block.one, Block.app]
  rw [e, Figure.map_sup,
    map_tubeFigure_slide (y := 3 / 8) (y' := 5 / 8) _ (fun x => ?_) (fun x => ?_) _ (half_pos hr),
    map_tubeFigure_slide (y := 3 / 4) (y' := 7 / 8) _ (fun x => ?_) (fun x => ?_) _ (half_pos hr)]
  · have hγ : rowLines (archRow A) (guideCurve h r) (Icc h (h + r / 2)) = rowLines (archRow A)
        (fun a u => a + smoothStep (1 / 3) (2 / 3) ((r / 2)⁻¹ * (u - h)) * (3 / 8 - a / 3))
        (Icc h (h + r / 2)) := rowLines_congr fun a _ u hu => by
      filter_upwards [Iio_mem_nhds (show u < h + 4 / 5 * r by linarith [hu.2])] with t ht
      rw [guideCurve, slideShare_eq hr (le_of_lt ht), inv_div]
    rw [hγ]
    refine Prod.ext (Set.ext fun z => ?_) (union_empty _)
    rw [mem_rowLines_archRow, Bool.exists_bool]
    refine or_congr ?_ ?_ <;> norm_num [outward]
  all_goals
    simp only [Block.app_comp, Block.lHalf, Block.rHalf, Block.app_rect, happ _ _ rfl]
    norm_num

/-- **The figure of the cap**: the strands slide to the right, below the smaller cap. -/
theorem figure_guideCap (D : RibbonDiagramB C (capRow A) .unit) (h : ℝ) {r : ℝ} (hr : 0 < r) :
    (guideCap D).figure.map (boxPlace 0 1 h r) =
      (rowLines (archRow A) (guideCurve h r) (Icc h (h + r / 2)), ∅) ⊔
        D.figure.map (boxPlace (1 / 2) (1 / 2) (h + r / 2) (r / 4)) := by
  have h0 : (RibbonDiagramB.id .unit : RibbonDiagramB C .unit .unit).figure = ⊥ := by
    refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => hz.elim⟩) rfl
    rintro ⟨a, ha, -⟩
    exact ha.elim
  have h1 := RibbonDiagramB.figure_struct_eq_bot
    (λ_ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom rfl
  have hbot : ∀ f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, (⊥ : Figure C).map f = ⊥ := fun f =>
    (Figure.map_eq_bot_iff _ _).2 rfl
  have e : (guideCap D).figure = (guideSlide A).figure.map (squeeze false) ⊔
      (((RibbonDiagramB.id .unit : RibbonDiagramB C .unit .unit).figure.map
          (Block.tube fun _ => Block.lHalf) ⊔
        D.figure.map (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
      (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.unit : FreeMonoidalCategory
        (C × Bool))).hom).figure.map (squeeze true)).map (squeeze true) := rfl
  have hmap : ∀ (a s h r a' s' h' r' : ℝ) (T : Figure C), (T.map (boxPlace a' s' h' r')).map
      (boxPlace a s h r) = T.map (boxPlace (a + s * a') (s * s') (h + r * h') (r * r')) :=
    fun a s h r a' s' h' r' T => by
      rw [Figure.map_map (differentiable_boxPlace _ _ _ _) (differentiable_boxPlace _ _ _ _),
        boxPlace_comp]
  rw [e, h0, h1, hbot, hbot, bot_sup_eq, sup_bot_eq, Figure.map_sup, squeeze_eq_boxPlace,
    squeeze_eq_boxPlace, tube_rHalf_eq_boxPlace, hmap, hmap, hmap, hmap,
    ← map_figure_guideSlide A h hr]
  refine congrArg₂ (· ⊔ ·) (congrArg (fun f => Figure.map f _) ?_)
    (congrArg (fun f => Figure.map f _) ?_) <;> simp only [level, if_true] <;> congr 1 <;>
    norm_num <;> ring

/-- Two long strands with a cap. -/
def longGuide (E : RibbonDiagramB C (archRow A) .unit) (h r : ℝ) : Figure C :=
  (rowLines (archRow A) (fun a _ => a) (Ioc (-18) h), ∅) ⊔ E.figure.map (boxPlace 0 1 h r)

theorem longGuide_guideCap (D : RibbonDiagramB C (capRow A) .unit) {h r : ℝ} (hh : 0 < h)
    (hr : 0 < r) : longGuide (guideCap D) h r =
      (rowLines (archRow A) (guideCurve h r) (Ioc (-18) (h + r / 2)), ∅) ⊔
        D.figure.map (boxPlace (1 / 2) (1 / 2) (h + r / 2) (r / 4)) := by
  have h1 : rowLines (archRow A) (fun a _ => a) (Ioc (-18) h) =
      rowLines (archRow A) (guideCurve h r) (Ioc (-18) h) := rowLines_congr fun a _ u hu => by
    filter_upwards [Iio_mem_nhds (show u < h + r / 6 by linarith [hu.2])] with t ht
    have ht' : t < h + r / 6 := ht
    have h2 : 2 / r * (t - h) ≤ 1 / 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      linarith
    rw [guideCurve, slideShare_eq hr (by linarith), smoothStep_of_le (by norm_num) h2, zero_mul,
      add_zero]
  have h2 : Ioc (-18) (h + r / 2) = Ioc (-18) h ∪ Icc h (h + r / 2) :=
    (Ioc_union_Icc_eq_Ioc (by linarith) (by linarith)).symm
  rw [longGuide, figure_guideCap D h hr, ← sup_assoc, h1, h2, rowLines_union]
  exact congrArg (· ⊔ _) (Prod.ext rfl (union_empty _))

/-- **The arch of a site is carried onto two long strands with a cap.** -/
theorem exists_guideCarry [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (A : C) :
    ∃ cap : RibbonDiagramB C (archRow A) .unit,
      RibbonDiagramB.eval θ cap =
        ((λ_ A).hom ▷ (Aᘁ : C)) ≫ ModifiedTrace.twistedEvaluation θ A ∧
      ∀ (g : ℕ) (b : Bool) (δ h r : ℝ) (K : ℝ → ℝ), 0 < δ → 0 < h → 0 < r → ContDiff ℝ ∞ K →
        (∀ u, deriv K u < 0) → K 1 = -18 → (∀ u, K u < 0) →
        ∃ (φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
          (N : Set (ℝ × ℝ × ℝ)), (IsCompact N ∧ N ⊆ guideRoom (h + r) ∧ ∀ x ∉ N, φ x = x) ∧
          spaceManifoldOrientation.Preserves spaceManifoldOrientation φ ∧
          Figure.map φ (cubeBand (guideWindow g b δ K) A {t | t ^ 2 < 1 / 2}, ∅) =
            longGuide cap h r := by
  obtain ⟨D, hD, Θ, N₁, hN₁, hN₁o, hfix, hdet, hfig⟩ :=
    exists_capExpression isCapProfile_guide hθ A
  refine ⟨guideCap D, (eval_guideCap θ D).trans (congrArg _ hD),
    fun g b δ h r K hδ hh hr hK hK' hK1 hK0 => ?_⟩
  obtain ⟨V, NV, ξ, ⟨hNV, hNV', hV⟩, hVo, ⟨hξ, hξ', hξ0, hξK⟩, hVξ⟩ :=
    exists_guideLift hh hr hK hK' hK1 hK0
  obtain ⟨H, NH, ⟨hNH, hNH', hH⟩, hHo, hHs⟩ := exists_guideSlide hh hr
  obtain ⟨Θ', hΘ, hΘo, hΘ'⟩ := exists_boxConj hdet hfix (1 / 2) (h + r / 2) one_half_pos
    (show 0 < r / 4 by linarith)
  have hd : ∀ φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) φ := fun φ =>
    φ.contMDiff.mdifferentiable (by simp)
  have hd' : ∀ φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      Differentiable ℝ φ := fun φ => φ.contMDiff.contDiff.differentiable (by simp)
  set N₂ := boxPlace (1 / 2) (1 / 2) (h + r / 2) (r / 4) '' N₁
  have hN₂ : IsCompact N₂ := hN₁.image (contDiff_boxPlace _ _ _ _).continuous
  have hN₂' : ∀ p ∈ N₂, h + r / 2 < p.2.2 := by
    rintro _ ⟨p, hp, rfl⟩
    have := (hN₁o hp).2.1
    simp only [boxPlace]
    nlinarith
  refine ⟨V.symm.trans (H.trans Θ'), NV ∪ NH ∪ N₂, ⟨(hNV.union hNH).union hN₂, ?_, fun x hx => ?_⟩,
    ?_, ?_⟩
  · refine union_subset (union_subset hNV' hNH') ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hN₁o hp
    refine ⟨h1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [boxPlace]
    · linarith [h2.1]
    · linarith [h2.2]
    · nlinarith [h3.1]
    · nlinarith [h3.2]
  · simp only [mem_union, not_or] at hx
    show Θ' (H (V.symm x)) = x
    have h1 : V.symm x = x := by
      conv_lhs => rw [← hV x hx.1.1, V.symm_apply_apply]
    rw [h1, hH x hx.1.2, hΘ' x hx.2]
  · have hV' := hVo.of_inverse (g := V.symm) V.apply_symm_apply (hd V) (hd V.symm)
    exact (hΘo.comp hHo (hd Θ') (hd H)).comp hV' ((hd Θ').comp (hd H)) (hd V.symm)
  · rw [← map_shortGuide g b hδ hh hr hK hK' hK1 A (hd' V) hξ hξ' hξ0 hξK hVξ,
      Figure.map_map (hd' V) (hd' _)]
    have e : ⇑(V.symm.trans (H.trans Θ')) ∘ V = Θ' ∘ H := funext fun p => by
      show Θ' (H (V.symm (V p))) = _
      rw [V.symm_apply_apply]
      rfl
    rw [e, ← Figure.map_map (hd' H) (hd' Θ'), map_slide_shortGuide hr A (hd' H) hHs,
      longGuide_guideCap D hh hr, Figure.map_sup, Figure.map_map (differentiable_boxPlace _ _ _ _)
        (hd' Θ'), hfig, Figure.map_map (hd' Θ) (differentiable_boxPlace _ _ _ _)]
    refine congrArg₂ (· ⊔ ·) (Figure.map_eq_self (fun z hz => ?_) fun w hw => hw.elim)
      (congrArg (fun f => Figure.map f _) (funext hΘ))
    obtain ⟨a, -, u, hu, x, -, y, -, k, rfl⟩ := hz
    have he : ⇑Θ' =ᶠ[𝓝 ((1 / 2 : ℝ), guideCurve h r a.1.2 u, u)] id :=
      eventually_of_mem (hN₂.isClosed.isOpen_compl.mem_nhds fun hp => (hN₂' _ hp).not_ge hu.2) hΘ'
    exact ⟨he.self_of_nhds, he.fderiv_eq.trans fderiv_id⟩

end FieldTheoryResults.DGGPR

end
