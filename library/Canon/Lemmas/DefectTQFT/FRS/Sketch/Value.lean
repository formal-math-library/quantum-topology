/-
The values of the windows of a sketch.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Figure
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Piece
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Stack

/-!
# The values of the windows of a sketch

The value of the diagram of a window of a sketch is read between words of colours.  Values of
windows that follow each other compose to the value of their union.

## Main definitions

* `DefectTQFT.FRS.GraphSketch.word`: the word of a list of ribbons.
* `DefectTQFT.FRS.GraphSketch.ReadsAs`: the value of a window between two words.

## Main results

* `DefectTQFT.FRS.GraphSketch.ReadsAs.comp`: windows that follow each other.
* `DefectTQFT.FRS.GraphSketch.ReadsAs.presentedVal_eq`: diagrams with the figure of a window.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Autonomous
open DefectTQFT.FrobeniusNetwork (planarValue IsPiece)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.GraphSketch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (S : GraphSketch C)

/-- The word of colours of a list of rising ribbons. -/
def word (l : List S.Ribbon) : List (C × Bool) :=
  l.map fun r => (S.colour r, true)

/-- The points of a cut of a sketch read over rescaled heights. -/
theorem row_precomp {e : ℝ ≃o ℝ} {he : ContDiff ℝ ∞ e} {t x : ℝ} (hx : e t = x)
    (i : (S.precomp e he).IsCut t) (j : S.IsCut x) :
    ((S.precomp e he).row t i).pts = (S.row x j).pts := by
  subst hx
  ext z
  constructor
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    exact ⟨⟨r, e.symm_apply_lt.1 h1, e.lt_symm_apply.1 h2⟩, rfl⟩
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    exact ⟨⟨r, e.symm_apply_lt.2 h1, e.lt_symm_apply.2 h2⟩, rfl⟩

variable [RightRigidCategory C]

/-- The diagram of a smaller window is a piece of that of a larger one. -/
theorem isPiece_diagram {a c a' c' : ℝ} (h : S.IsWindow a c) (h' : S.IsWindow a' c')
    (ha : a ≤ a') (hc : c' ≤ c) :
    IsPiece (S.diagram h') (S.diagram h) ((a' - a) / (c - a)) ((c' - a) / (c - a)) := by
  have hw : 0 < c - a := sub_pos.2 h.lt
  have hw' : 0 < c' - a' := sub_pos.2 h'.lt
  have hscale : ∀ t, ((t - a) / (c - a) - (a' - a) / (c - a)) /
      ((c' - a) / (c - a) - (a' - a) / (c - a)) = (t - a') / (c' - a') := fun t => by
    rw [← sub_div, ← sub_div, div_div_div_cancel_right₀ hw.ne', sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right]
  have hmem : ∀ t, (t - a) / (c - a) ∈ Icc ((a' - a) / (c - a)) ((c' - a) / (c - a)) ↔
      t ∈ Icc a' c' := fun t => by
    simp only [mem_Icc, div_le_div_iff_of_pos_right hw, sub_le_sub_iff_right]
  have hspeed : ∀ r t, slabDeriv ((a' - a) / (c - a)) ((c' - a) / (c - a))
      (S.cubeSpeed a c r t) = S.cubeSpeed a' c' r t := fun r t => by
    simp only [slabDeriv_apply, cubeSpeed, ← sub_div, sub_sub_sub_cancel_right, inv_div]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    field_simp
  have hframe : slabDeriv ((a' - a) / (c - a)) ((c' - a) / (c - a)) ((1, 0, 0) : ℝ × ℝ × ℝ) =
      (1, 0, 0) := by simp [slabDeriv_apply]
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [Figure.toSurface, SurfaceFigure.slabPart, SurfaceFigure.mapSpace,
      SurfaceFigure.inside, Diagram.figure, mem_image, mem_ofPred_eq, spaceMapDeriv_slabMap]
    constructor
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨r, t, ht, hab, α, hα, β, hβ, g, rfl⟩ := (S.mem_strandFigure_diagram h').1 hz
      refine ⟨_, ⟨⟨_, (S.mem_strandFigure_diagram h).2 ⟨r, t, ht, ⟨ha.trans hab.1,
        hab.2.trans hc⟩, α, hα, β, hβ, g, rfl⟩, rfl⟩, mem_univ _, (hmem t).2 hab⟩, ?_⟩
      simp only [map_smul, map_add, hspeed, hframe, slabMap, cubePoint, hscale]
    · rintro ⟨_, ⟨⟨_, hz, rfl⟩, -, hab⟩, rfl⟩
      obtain ⟨r, t, ht, -, α, hα, β, hβ, g, rfl⟩ := (S.mem_strandFigure_diagram h).1 hz
      refine ⟨_, (S.mem_strandFigure_diagram h').2 ⟨r, t, ht, (hmem t).1 hab, α, hα, β, hβ, g,
        rfl⟩, ?_⟩
      simp only [map_smul, map_add, hspeed, hframe, slabMap, cubePoint, hscale]
  · simp only [Figure.toSurface, SurfaceFigure.slabPart, SurfaceFigure.mapSpace,
      SurfaceFigure.inside, Diagram.figure, couponFigure_diagram, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨_, ⟨⟨_, ⟨k, ⟨ha.trans_lt hk.1, hk.2.trans_le hc⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩
      · refine ⟨_, ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, rfl⟩, mem_univ _, ?_⟩
        simp only [domRestrict_apply, cubeSquare, mul_zero, add_zero]
        exact (hmem _).2 ⟨hk.1.le, by linarith [S.bot_lt_top k, hk.2]⟩
      · refine Prod.ext (funext fun q => ?_) rfl
        simp only [Function.comp_apply, domRestrict_apply, cubeSquare, slabMap, hscale]
    · rintro ⟨_, ⟨⟨_, ⟨k, hk, rfl⟩, rfl⟩, _, ⟨q, rfl⟩, -, hq⟩, rfl⟩
      simp only [domRestrict_apply, cubeSquare, hmem, mem_Icc] at hq
      obtain ⟨hq2, hq2'⟩ := q.2.2
      have hk' : a' < S.bot k ∧ S.top k < c' := by
        refine ⟨lt_of_not_ge fun hle => h'.low.rects k ⟨hle, ?_⟩,
          lt_of_not_ge fun hle => h'.high.rects k ⟨?_, hle⟩⟩ <;>
          nlinarith [S.bot_lt_top k]
      refine ⟨_, ⟨k, hk', rfl⟩, Prod.ext (funext fun q => ?_) rfl⟩
      simp only [Function.comp_apply, domRestrict_apply, cubeSquare, slabMap, hscale]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- The value of the window between two heights is `φ`, read between the words `w` and `w'`. -/
def ReadsAs (a b : ℝ) {w w' : List (C × Bool)}
    (φ : listObj signedObj w ⟶ listObj signedObj w') : Prop :=
  ∃ (h : S.IsWindow a b) (e : (S.row a h.low).colWord = w) (e' : (S.row b h.high).colWord = w'),
    planarValue hθ (S.diagram h) (S.isCentred_row a h.low) (S.isCentred_row b h.high) =
      (castIso signedObj e).hom ≫ φ ≫ (castIso signedObj e').inv

variable {S}

/-- **Windows that follow each other compose.** -/
theorem ReadsAs.comp {a b c : ℝ} {w w' w'' : List (C × Bool)}
    {φ : listObj signedObj w ⟶ listObj signedObj w'}
    {ψ : listObj signedObj w' ⟶ listObj signedObj w''} (hφ : S.ReadsAs hθ a b φ)
    (hψ : S.ReadsAs hθ b c ψ) (hac : S.IsWindow a c) : S.ReadsAs hθ a c (φ ≫ ψ) := by
  obtain ⟨h₀, e₀, e₁, hφ⟩ := hφ
  obtain ⟨h₁, e₁', e₂, hψ⟩ := hψ
  refine ⟨hac, e₀, e₂, ?_⟩
  have hw : 0 < c - a := sub_pos.2 hac.lt
  have hpos : (0 : ℝ) < (b - a) / (c - a) := div_pos (sub_pos.2 h₀.lt) hw
  have hlt : (b - a) / (c - a) < (c - a) / (c - a) :=
    (div_lt_div_iff_of_pos_right hw).2 (by linarith [h₁.lt])
  have p₀ := S.isPiece_diagram hac h₀ le_rfl h₁.lt.le
  have p₁ := S.isPiece_diagram hac h₁ h₀.lt.le le_rfl
  rw [sub_self, zero_div] at p₀
  rw [div_self hw.ne'] at p₁ hlt
  obtain ⟨E, hE, hiso⟩ := SurfaceDiagram.exists_isStack_of_slabPart
    (S := (S.diagram hac).toSurface) hpos hlt (T₀ := (S.diagram h₀).toSurface)
    (T₁ := (S.diagram h₁).toSurface) (T := (S.diagram hac).toSurface)
    (by rw [Diagram.figure_toSurface, Diagram.figure_toSurface]; exact p₀)
    (by rw [Diagram.figure_toSurface, Diagram.figure_toSurface]; exact p₁)
    (S.diagram hac).toSurface.slabPart_figure.symm
  obtain ⟨E', rfl⟩ := Diagram.surfaceEquiv.surjective E
  have hval : planarValue hθ (S.diagram hac) (S.isCentred_row a hac.low)
      (S.isCentred_row c hac.high) =
      planarValue hθ (S.diagram h₀) (S.isCentred_row a h₀.low) (S.isCentred_row b h₀.high) ≫
        planarValue hθ (S.diagram h₁) (S.isCentred_row b h₁.low) (S.isCentred_row c h₁.high) := by
    rw [planarValue, planarValue, planarValue,
      ((Diagram.isomorphic_of_toSurface hiso.isomorphic).isDeformableTo
        (S.isCentred_row a hac.low) (S.isCentred_row c hac.high)).presentedVal_eq hθ
          (S.isCentred_row a hac.low) (S.isCentred_row c hac.high),
      ((Diagram.isStack_toSurface_iff _ _ _).1 hE).presentedVal_eq hθ
        (S.isCentred_row a hac.low) (S.isCentred_row b h₀.high) (S.isCentred_row c hac.high)]
    simp
  rw [hval, hφ, hψ]
  simp only [castIso_inv, Category.assoc]
  rw [castIso_hom_trans_assoc]
  simp

/-- **The value of a diagram with the figure of a window.** -/
theorem ReadsAs.presentedVal_eq {a b : ℝ} {w w' : List (C × Bool)}
    {φ : listObj signedObj w ⟶ listObj signedObj w'} (hφ : S.ReadsAs hθ a b φ)
    {X Y : Boundary C} (hX : X.IsCentred) (hY : Y.IsCentred) (h : S.IsWindow a b)
    (hXp : X.pts = (S.row a h.low).pts) (hYp : Y.pts = (S.row b h.high).pts)
    {D : Diagram X Y} (hD : D.figure = (S.diagram h).figure) :
    ∃ (e : X.colWord = w) (e' : Y.colWord = w'),
      D.presentedVal hθ hX hY =
        X.evalObjIso.hom ≫ (castIso signedObj e).hom ≫ φ ≫ (castIso signedObj e').inv ≫
          Y.evalObjIso.inv := by
  obtain rfl := Boundary.eq_of_pts_eq hXp
  obtain rfl := Boundary.eq_of_pts_eq hYp
  obtain ⟨_, e, e', hφ⟩ := hφ
  refine ⟨e, e', ?_⟩
  rw [Diagram.presentedVal_eq_of_figure_eq hθ hX hY hD]
  calc (S.diagram h).presentedVal hθ hX hY = (S.row a h.low).evalObjIso.hom ≫
        planarValue hθ (S.diagram h) hX hY ≫ (S.row b h.high).evalObjIso.inv := by
        simp [planarValue]
    _ = _ := by rw [hφ]; simp only [Category.assoc]

end DefectTQFT.FRS.GraphSketch

end
