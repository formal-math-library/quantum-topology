/-
Windows of a sketch which show two sketches side by side.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Value
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeObjects
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue

/-!
# Sketches side by side

A window of a sketch which shows, in the two halves of the square, the windows of two sketches
over the same heights reads as the tensor product of their values.

## Main definitions

* `DefectTQFT.FRS.GraphSketch.IsShiftedCopy`: one sketch shows another in a half of the square.

## Main results

* `DefectTQFT.FRS.GraphSketch.ReadsAs.beside`: the value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Autonomous
open DefectTQFT.FrobeniusNetwork (planarValue)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.GraphSketch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Between the heights `a` and `b` the ribbons `σ r` and rectangles `κ c` of `S` are those of
`T`, at half their places moved by `o`. -/
structure IsShiftedCopy (S T : GraphSketch C) (σ : T.Ribbon → S.Ribbon)
    (κ : T.Coupon → S.Coupon) (o a b : ℝ) : Prop where
  /-- The ribbons span the same heights of the window. -/
  spans : ∀ r, max a (S.start (σ r)) = max a (T.start r) ∧
    min b (S.finish (σ r)) = min b (T.finish r)
  /-- They have the same colours. -/
  colour : ∀ r, S.colour (σ r) = T.colour r
  /-- They run alike. -/
  curve : ∀ r, ∀ t ∈ Icc a b, (S.path (σ r) =ᶠ[𝓝 t] fun h => o + T.path r h / 2) ∧
    S.depth (σ r) =ᶠ[𝓝 t] T.depth r
  /-- The rectangles are the same. -/
  rect : ∀ c, S.left (κ c) = o + T.left c / 2 ∧ S.right (κ c) = o + T.right c / 2 ∧
    S.bot (κ c) = T.bot c ∧ S.top (κ c) = T.top c
  /-- They have the same morphisms. -/
  morph : ∀ c, Arrow.mk (S.morph (κ c)) = Arrow.mk (T.morph c)

namespace IsShiftedCopy

variable {S T : GraphSketch C} {σ : T.Ribbon → S.Ribbon} {κ : T.Coupon → S.Coupon} {o a b : ℝ}

omit [RightRigidCategory C] in
/-- The heights of a ribbon in the window. -/
theorem mem_iff (h : IsShiftedCopy S T σ κ o a b) {r : T.Ribbon} {t : ℝ} :
    (t ∈ Icc (S.start (σ r)) (S.finish (σ r)) ∧ t ∈ Icc a b) ↔
      (t ∈ Icc (T.start r) (T.finish r) ∧ t ∈ Icc a b) := by
  have e : ∀ (U : GraphSketch C) (r : U.Ribbon), (t ∈ Icc (U.start r) (U.finish r) ∧ t ∈ Icc a b) ↔
      t ∈ Icc (max a (U.start r)) (min b (U.finish r)) := fun U r => by
    simp only [mem_Icc, max_le_iff, le_min_iff]
    tauto
  rw [e, e, (h.spans r).1, (h.spans r).2]

omit [RightRigidCategory C] in
/-- The points and the directions. -/
theorem cube_eq (h : IsShiftedCopy S T σ κ o a b) (r : T.Ribbon) {t : ℝ} (ht : t ∈ Icc a b) :
    S.cubePoint a b (σ r) t =
        ((T.cubePoint a b r t).1, o + (T.cubePoint a b r t).2.1 / 2,
          (T.cubePoint a b r t).2.2) ∧
      S.cubeSpeed a b (σ r) t =
        ((T.cubeSpeed a b r t).1, (T.cubeSpeed a b r t).2.1 / 2,
          (T.cubeSpeed a b r t).2.2) := by
  obtain ⟨hp, hd⟩ := h.curve r t ht
  have hd' : deriv (fun x => o + T.path r x / 2) t = deriv (T.path r) t / 2 :=
    ((((T.contDiff_path r).differentiable (by simp) t).hasDerivAt.div_const 2).const_add o).deriv
  constructor
  · simp only [cubePoint, hp.eq_of_nhds, hd.eq_of_nhds]
  · simp only [cubeSpeed, hp.deriv_eq, hd.deriv_eq, hd']

end IsShiftedCopy

variable {S T₀ T₁ : GraphSketch C} {σ₀ : T₀.Ribbon → S.Ribbon} {κ₀ : T₀.Coupon → S.Coupon}
  {σ₁ : T₁.Ribbon → S.Ribbon} {κ₁ : T₁.Coupon → S.Coupon} {a b : ℝ}

omit [RightRigidCategory C] in
/-- The points of a cut at an end of the window. -/
theorem row_eq_tensor (h₀ : IsShiftedCopy S T₀ σ₀ κ₀ 0 a b)
    (h₁ : IsShiftedCopy S T₁ σ₁ κ₁ (1 / 2) a b) {t : ℝ} (ht : t ∈ Icc a b) (hS : S.IsCut t)
    (hT₀ : T₀.IsCut t) (hT₁ : T₁.IsCut t)
    (hcov : ∀ r, (S.start r < b ∧ a < S.finish r) → r ∈ range σ₀ ∪ range σ₁) :
    (S.row t hS).pts = ((T₀.row t hT₀).tensor (T₁.row t hT₁)).pts := by
  have hin : ∀ {T : GraphSketch C} {σ : T.Ribbon → S.Ribbon} {κ : T.Coupon → S.Coupon} {o : ℝ},
      IsShiftedCopy S T σ κ o a b → T.IsCut t → ∀ r,
      ((S.start (σ r) < t ∧ t < S.finish (σ r)) ↔ (T.start r < t ∧ t < T.finish r)) := by
    intro T σ κ o h hT r
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨h3, h4⟩, -⟩ := h.mem_iff.1 ⟨⟨h1.le, h2.le⟩, ht⟩
      exact ⟨lt_of_le_of_ne h3 (hT.ends r).1, lt_of_le_of_ne h4 (hT.ends r).2.symm⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨h3, h4⟩, -⟩ := h.mem_iff.2 ⟨⟨h1.le, h2.le⟩, ht⟩
      exact ⟨lt_of_le_of_ne h3 (hS.ends _).1, lt_of_le_of_ne h4 (hS.ends _).2.symm⟩
  have hmove : ∀ (o : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool), z.1.1 = 1 / 2 → z.2.1 = (1, 0) →
      Boundary.movePt (Block.rect 0 1 o (1 / 2)) z =
        ((1 / 2, o + z.1.2 / 2), (1, 0), z.2.2) := by
    rintro o ⟨⟨x, y⟩, f, c⟩ e e'
    obtain rfl : x = 1 / 2 := e
    obtain rfl : f = (1, 0) := e'
    simp [Boundary.movePt, Block.app_rect, Block.lin_rect, div_eq_inv_mul, mul_comm]
  ext z
  simp only [row, Boundary.tensor, mem_union, mem_image, mem_range]
  constructor
  · rintro ⟨⟨r, hr⟩, rfl⟩
    rcases hcov r ⟨lt_of_lt_of_le hr.1 ht.2, lt_of_le_of_lt ht.1 hr.2⟩ with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine Or.inl ⟨_, ⟨⟨r, (hin h₀ hT₀ r).1 hr⟩, rfl⟩, ?_⟩
      rw [Block.lHalf, hmove _ _ rfl rfl]
      simp [(h₀.curve r t ht).1.eq_of_nhds, h₀.colour]
    · refine Or.inr ⟨_, ⟨⟨r, (hin h₁ hT₁ r).1 hr⟩, rfl⟩, ?_⟩
      rw [Block.rHalf, hmove _ _ rfl rfl]
      simp [(h₁.curve r t ht).1.eq_of_nhds, h₁.colour]
  · rintro (⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩)
    · refine ⟨⟨σ₀ r, (hin h₀ hT₀ r).2 hr⟩, ?_⟩
      rw [Block.lHalf, hmove _ _ rfl rfl]
      simp [(h₀.curve r t ht).1.eq_of_nhds, h₀.colour]
    · refine ⟨⟨σ₁ r, (hin h₁ hT₁ r).2 hr⟩, ?_⟩
      rw [Block.rHalf, hmove _ _ rfl rfl]
      simp [(h₁.curve r t ht).1.eq_of_nhds, h₁.colour]

/-- The figure of the window. -/
theorem figure_eq_sup (h₀ : IsShiftedCopy S T₀ σ₀ κ₀ 0 a b)
    (h₁ : IsShiftedCopy S T₁ σ₁ κ₁ (1 / 2) a b) (hS : S.IsWindow a b) (hT₀ : T₀.IsWindow a b)
    (hT₁ : T₁.IsWindow a b)
    (hcov : ∀ r, (S.start r < b ∧ a < S.finish r) → r ∈ range σ₀ ∪ range σ₁)
    (hcov' : ∀ c, (a < S.bot c ∧ S.top c < b) → c ∈ range κ₀ ∪ range κ₁) :
    (S.diagram hS).figure = (T₀.diagram hT₀).figure.map (Block.tube fun _ => Block.lHalf) ⊔
      (T₁.diagram hT₁).figure.map (Block.tube fun _ => Block.rHalf) := by
  rw [Block.lHalf, Block.rHalf, Figure.map_tube_rect, Figure.map_tube_rect]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [Prod.fst_sup, Set.sup_eq_union, mem_union, mem_image, Diagram.figure,
      S.mem_strandFigure_diagram hS]
    have hfwd : ∀ {T : GraphSketch C} (hT : T.IsWindow a b) {σ : T.Ribbon → S.Ribbon}
        {κ : T.Coupon → S.Coupon} {o : ℝ}, IsShiftedCopy S T σ κ o a b → ∀ (r : T.Ribbon) (t : ℝ),
        t ∈ Icc (T.start r) (T.finish r) → t ∈ Icc a b → ∀ α β γ : ℝ, 0 < α → 0 < β →
        ∃ w ∈ (T.diagram hT).strandFigure,
          ((w.1.1, o + w.1.2.1 / 2, w.1.2.2), (w.2.1.1, w.2.1.2.1 / 2, w.2.1.2.2),
            (w.2.2.1.1, w.2.2.1.2.1 / 2, w.2.2.1.2.2), w.2.2.2) =
          (S.cubePoint a b (σ r) t, α • S.cubeSpeed a b (σ r) t,
            β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + γ • S.cubeSpeed a b (σ r) t, S.colour (σ r)) := by
      intro T hT σ κ o h r t ht hab α β γ hα hβ
      obtain ⟨ep, es⟩ := h.cube_eq r hab
      refine ⟨_, (T.mem_strandFigure_diagram hT).2
        ⟨r, t, ht, hab, α, hα, β, hβ, γ, rfl⟩, ?_⟩
      rw [ep, es, h.colour]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, mul_zero, zero_add]
        exact Prod.ext rfl (Prod.ext (by ring) rfl)
    constructor
    · rintro ⟨r, t, ht, hab, α, hα, β, hβ, γ, rfl⟩
      have hspan : S.start r < b ∧ a < S.finish r :=
        ⟨lt_of_le_of_ne (ht.1.trans hab.2) (hS.high.ends r).1,
          lt_of_le_of_ne (hab.1.trans ht.2) (hS.low.ends r).2.symm⟩
      rcases hcov r hspan with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact Or.inl (hfwd hT₀ h₀ r t (h₀.mem_iff.1 ⟨ht, hab⟩).1 hab α β γ hα hβ)
      · exact Or.inr (hfwd hT₁ h₁ r t (h₁.mem_iff.1 ⟨ht, hab⟩).1 hab α β γ hα hβ)
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · obtain ⟨r, t, ht, hab, α, hα, β, hβ, γ, rfl⟩ := (T₀.mem_strandFigure_diagram hT₀).1 hw
        obtain ⟨ep, es⟩ := h₀.cube_eq r hab
        refine ⟨σ₀ r, t, (h₀.mem_iff.2 ⟨ht, hab⟩).1, hab, α, hα, β, hβ, γ, ?_⟩
        rw [ep, es, h₀.colour]
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
        · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_add, Prod.snd_add, mul_zero, zero_add]
          exact Prod.ext rfl (Prod.ext (by ring) rfl)
      · obtain ⟨r, t, ht, hab, α, hα, β, hβ, γ, rfl⟩ := (T₁.mem_strandFigure_diagram hT₁).1 hw
        obtain ⟨ep, es⟩ := h₁.cube_eq r hab
        refine ⟨σ₁ r, t, (h₁.mem_iff.2 ⟨ht, hab⟩).1, hab, α, hα, β, hβ, γ, ?_⟩
        rw [ep, es, h₁.colour]
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
        · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_add, Prod.snd_add, mul_zero, zero_add]
          exact Prod.ext rfl (Prod.ext (by ring) rfl)
  · simp only [Prod.snd_sup, Set.sup_eq_union, Diagram.figure, couponFigure_diagram, ← image_comp]
    have hw : ∀ {T : GraphSketch C} {σ : T.Ribbon → S.Ribbon} {κ : T.Coupon → S.Coupon} {o : ℝ},
        IsShiftedCopy S T σ κ o a b → ∀ c,
        (unitSquare.domRestrict (S.cubeSquare a b (κ c)), Arrow.mk (S.morph (κ c))) =
          ((fun q => ((unitSquare.domRestrict (T.cubeSquare a b c) q).1,
            o + (unitSquare.domRestrict (T.cubeSquare a b c) q).2.1 / 2,
            (unitSquare.domRestrict (T.cubeSquare a b c) q).2.2)), Arrow.mk (T.morph c)) := by
      intro T σ κ o h c
      obtain ⟨e1, e2, e3, e4⟩ := h.rect c
      refine Prod.ext (funext fun q => ?_) (h.morph c)
      simp only [domRestrict_apply, cubeSquare, e1, e2, e3, e4]
      exact Prod.ext rfl (Prod.ext (by ring) rfl)
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases hcov' c hc with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · obtain ⟨-, -, e3, e4⟩ := h₀.rect c
        exact Or.inl ⟨c, ⟨e3 ▸ hc.1, e4 ▸ hc.2⟩, (hw h₀ c).symm⟩
      · obtain ⟨-, -, e3, e4⟩ := h₁.rect c
        exact Or.inr ⟨c, ⟨e3 ▸ hc.1, e4 ▸ hc.2⟩, (hw h₁ c).symm⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · obtain ⟨-, -, e3, e4⟩ := h₀.rect c
        exact ⟨κ₀ c, ⟨e3.symm ▸ hc.1, e4.symm ▸ hc.2⟩, hw h₀ c⟩
      · obtain ⟨-, -, e3, e4⟩ := h₁.rect c
        exact ⟨κ₁ c, ⟨e3.symm ▸ hc.1, e4.symm ▸ hc.2⟩, hw h₁ c⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **Windows side by side read as tensor products.** -/
theorem ReadsAs.beside {u v u' v' : List (C × Bool)}
    {φ : listObj signedObj u ⟶ listObj signedObj u'}
    {ψ : listObj signedObj v ⟶ listObj signedObj v'} (hφ : T₀.ReadsAs hθ a b φ)
    (hψ : T₁.ReadsAs hθ a b ψ) (h₀ : IsShiftedCopy S T₀ σ₀ κ₀ 0 a b)
    (h₁ : IsShiftedCopy S T₁ σ₁ κ₁ (1 / 2) a b) (hS : S.IsWindow a b)
    (hcov : ∀ r, (S.start r < b ∧ a < S.finish r) → r ∈ range σ₀ ∪ range σ₁)
    (hcov' : ∀ c, (a < S.bot c ∧ S.top c < b) → c ∈ range κ₀ ∪ range κ₁) :
    S.ReadsAs hθ a b (w := u ++ v) (w' := u' ++ v')
      ((appIso signedObj u v).hom ≫ (φ ⊗ₘ ψ) ≫ (appIso signedObj u' v').inv) := by
  obtain ⟨hT₀, eu, eu', hφ⟩ := hφ
  obtain ⟨hT₁, ev, ev', hψ⟩ := hψ
  subst eu eu' ev ev'
  have hlow := row_eq_tensor h₀ h₁ ⟨le_rfl, hS.lt.le⟩ hS.low hT₀.low hT₁.low hcov
  have hhigh := row_eq_tensor h₀ h₁ ⟨hS.lt.le, le_rfl⟩ hS.high hT₀.high hT₁.high hcov
  obtain ⟨H, hH⟩ := (T₀.diagram hT₀).exists_isTensor (T₁.diagram hT₁)
  have hfig : H.figure = (S.diagram hS).figure :=
    hH.trans (figure_eq_sup h₀ h₁ hS hT₀ hT₁ hcov hcov').symm
  have : MonoidalLinear ℤ C :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have hv := Diagram.IsTensor.presentedVal_eq ℤ hθ hH (T₀.isCentred_row a hT₀.low)
    (T₀.isCentred_row b hT₀.high) (T₁.isCentred_row a hT₁.low) (T₁.isCentred_row b hT₁.high)
  have hA := Boundary.evalObjIso_tensor (T₀.row a hT₀.low) (T₁.row a hT₁.low)
  have hB := Boundary.evalObjIso_tensor (T₀.row b hT₀.high) (T₁.row b hT₁.high)
  have key : ∀ {X Y : Boundary C} (hX : X.IsCentred) (hY : Y.IsCentred) (D : Diagram X Y),
      X = (T₀.row a hT₀.low).tensor (T₁.row a hT₁.low) →
      Y = (T₀.row b hT₀.high).tensor (T₁.row b hT₁.high) → D.figure = H.figure →
      ∀ (e : X.colWord = (T₀.row a hT₀.low).colWord ++ (T₁.row a hT₁.low).colWord)
        (e' : Y.colWord = (T₀.row b hT₀.high).colWord ++ (T₁.row b hT₁.high).colWord),
      planarValue hθ D hX hY = (castIso signedObj e).hom ≫
        ((appIso signedObj _ _).hom ≫ (φ ⊗ₘ ψ) ≫ (appIso signedObj _ _).inv) ≫
          (castIso signedObj e').inv := by
    intro X Y hX hY D eX eY hD e e'
    subst eX eY
    have hφ' := hφ
    have hψ' := hψ
    simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
      at hφ' hψ'
    rw [← hφ', ← hψ']
    simp only [planarValue, Diagram.presentedVal_eq_of_figure_eq hθ hX hY hD]
    rw [hv, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    have i1 : ((T₀.row a hT₀.low).tensor (T₁.row a hT₁.low)).evalObjIso.inv ≫
        (Boundary.evalObjTensor (T₀.row a hT₀.low) (T₁.row a hT₁.low)).inv =
        (castIso signedObj e).hom ≫ (appIso signedObj _ _).hom ≫
          ((T₀.row a hT₀.low).evalObjIso.inv ⊗ₘ (T₁.row a hT₁.low).evalObjIso.inv) := by
      have h := hA
      rw [← cancel_epi ((T₀.row a hT₀.low).tensor (T₁.row a hT₁.low)).evalObjIso.hom,
        ← cancel_epi (Boundary.evalObjTensor (T₀.row a hT₀.low) (T₁.row a hT₁.low)).hom]
      rw [reassoc_of% h]
      simp [tensorHom_comp_tensorHom]
    have i2 : (Boundary.evalObjTensor (T₀.row b hT₀.high) (T₁.row b hT₁.high)).hom ≫
        ((T₀.row b hT₀.high).tensor (T₁.row b hT₁.high)).evalObjIso.hom =
        ((T₀.row b hT₀.high).evalObjIso.hom ⊗ₘ (T₁.row b hT₁.high).evalObjIso.hom) ≫
          (appIso signedObj _ _).inv ≫ (castIso signedObj e').inv := by
      rw [← hB]
      simp
    simp only [Category.assoc]
    rw [reassoc_of% i1, i2]
  obtain ⟨eX, eY⟩ : S.row a hS.low = (T₀.row a hT₀.low).tensor (T₁.row a hT₁.low) ∧
      S.row b hS.high = (T₀.row b hT₀.high).tensor (T₁.row b hT₁.high) :=
    ⟨Boundary.eq_of_pts_eq hlow, Boundary.eq_of_pts_eq hhigh⟩
  exact ⟨hS, (congrArg Boundary.colWord eX).trans (Boundary.colWord_tensor _ _),
    (congrArg Boundary.colWord eY).trans (Boundary.colWord_tensor _ _),
    key _ _ _ eX eY hfig.symm _ _⟩

end DefectTQFT.FRS.GraphSketch

end
