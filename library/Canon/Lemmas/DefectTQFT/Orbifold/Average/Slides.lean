/-
Slides of the weighted crossings over two lines, and lines looped around morphisms.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Loop
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Linear
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Renormalised
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands

/-!
# A line looped around a morphism, next to a second line

A morphism between two objects of `C_A` is looped by a line that it crosses and crosses back.
When it crosses a second line first, the slides past a vertex move that line inside the loop,
where it meets two vertices.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.dblCross_slide_fst`, `dblCross_slide_snd`,
  `dblCross_slide_third`: the slides in the three forms that are used.
* `CrossingObject.throughLine`, `lineLoop`: a morphism moved onto a line, and its loop.
* `CrossingObject.sigma_lineLoop`: the second line moved inside the loop.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

variable (D) in
/-- The weighted vertex back absorbs the contraction of its input. -/
theorem contraction_vertexBar :
    contraction (D.actAt 0) D.bimodule.actLeft ≫ D.vertexBar = D.vertexBar := by
  have e : contraction (D.actAt 0) D.bimodule.actLeft ≫ D.alphaBar = D.alphaBar :=
    D.contraction_alphaBar
  rw [vertexBar, ← reassoc_of% whiskerRight_comp_contraction D (D.actAt_sheetWeight 0 0),
    reassoc_of% e]

variable (D) in
/-- The weighted vertex back absorbs the contraction of its output. -/
theorem vertexBar_contraction :
    D.vertexBar ≫ contraction (D.actAt 1) D.bimodule.actLeft = D.vertexBar := by
  simp only [vertexBar, Category.assoc]
  have e : D.alphaBar ≫ contraction (D.actAt 1) D.bimodule.actLeft = D.alphaBar :=
    D.alphaBar_contraction
  rw [whiskerRight_comp_contraction D (D.actAt_sheetWeight 1 1), reassoc_of% e]

namespace CrossingObject

variable (X Y : D.CrossingObject)

/-- The contraction between two lines moves through the crossing of the first one. -/
theorem contraction_sigma (j : Fin 2) :
    X.X ◁ contraction (D.actAt j) D.bimodule.actLeft ≫ (α_ X.X D.T D.T).inv ≫ X.sigma j ▷ D.T =
      (α_ X.X D.T D.T).inv ≫ X.sigma j ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫ D.T ◁ X.below ≫
        (α_ D.T X.X D.T).inv := by
  have h := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft) (l' := D.bimodule.actLeft)
    (X.isCrossing_sigma j).right.symm (by simp)
  rw [tensorHom_id, DefectTQFT.contraction_actSecondRight,
    DefectTQFT.contraction_actSecondRight] at h
  rw [h]
  simp

/-- Two crossings absorb the contraction between their lines below. -/
theorem contraction_dblCross (j i : Fin 2) :
    X.X ◁ contraction (D.actAt j) D.bimodule.actLeft ≫ dblCross (X.sigma j) (X.sigma i) =
      dblCross (X.sigma j) (X.sigma i) := by
  simp only [dblCross]
  rw [reassoc_of% X.contraction_sigma j, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, X.below_sigma]

/-- Two crossings absorb the contraction between their lines above. -/
theorem dblCross_contraction (i : Fin 2) :
    dblCross (X.sigma 1) (X.sigma i) ≫ contraction (D.actAt 1) D.bimodule.actLeft ▷ X.X =
      dblCross (X.sigma 1) (X.sigma i) := by
  have h := contraction_natural (f := 𝟙 D.T) (r := D.actAt 1) (r' := D.actAt 1) (by simp)
    (X.isCrossing_sigma i).left.symm
  rw [id_tensorHom, DefectTQFT.contraction_actFirstLeft,
    DefectTQFT.contraction_actFirstLeft] at h
  simp only [Category.assoc] at h
  have h' : D.T ◁ X.sigma i ≫ (α_ D.T D.T X.X).inv ≫
      contraction (D.actAt 1) D.bimodule.actLeft ▷ X.X =
      (α_ D.T X.X D.T).inv ≫ X.above 1 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫ D.T ◁ X.sigma i ≫
        (α_ D.T D.T X.X).inv := by
    rw [← cancel_mono (α_ D.T D.T X.X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h
  simp only [dblCross, Category.assoc]
  rw [h', Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, X.sigma_above]

/-- The contraction between two lines passes a crossing that leaves its sheet alone. -/
theorem contraction_dblCross_braiding :
    X.X ◁ contraction (D.actAt 0) D.bimodule.actLeft ≫ dblCross (X.sigma 1) (β_ X.X D.T).hom =
      dblCross (X.sigma 1) (β_ X.X D.T).hom ≫
        contraction (D.actAt 0) D.bimodule.actLeft ▷ X.X := by
  let g : D.T ⟶ D.A ⊗ D.T := (λ_ D.T).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T ≫ (α_ D.A D.A D.T).hom ≫
    D.A ◁ D.bimodule.actLeft
  have hg : ∀ {M : C} (r : M ⊗ D.A ⟶ M), contraction r D.bimodule.actLeft =
      M ◁ g ≫ (α_ M D.A D.T).inv ≫ r ▷ D.T := by
    intro M r
    simp only [contraction, g, MonoidalCategory.tensorHom_def']
    monoidal
  have h := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft) (l' := D.bimodule.actLeft)
    (X.isCrossing_sigma 1).rightOther.symm (by simp)
  rw [tensorHom_id, DefectTQFT.contraction_actSecondRight] at h
  simp only [Category.assoc] at h
  have h' : X.X ◁ contraction (D.actAt 0) D.bimodule.actLeft ≫ (α_ X.X D.T D.T).inv ≫
      X.sigma 1 ▷ D.T = (α_ X.X D.T D.T).inv ≫ X.sigma 1 ▷ D.T ≫
        contraction (actFirstRight false (D.actAt 0) X.X) D.bimodule.actLeft := by
    rw [← cancel_epi (α_ X.X D.T D.T).hom, Iso.hom_inv_id_assoc]
    exact h.symm
  simp only [dblCross, Category.assoc]
  rw [reassoc_of% h']
  refine congrArg (fun z => (α_ X.X D.T D.T).inv ≫ X.sigma 1 ▷ D.T ≫ z) ?_
  have hn : X.X ◁ g ≫ (β_ X.X (D.A ⊗ D.T)).hom = (β_ X.X D.T).hom ≫ g ▷ X.X :=
    braiding_naturality_right X.X g
  rw [braiding_tensor_right_hom] at hn
  rw [hg, hg]
  simp only [actFirstRight, crossLeftwards]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ (X.X ◁ g ≫ (α_ X.X D.A D.T).inv ≫ (β_ X.X D.A).hom ▷ D.T ≫
          (α_ D.A X.X D.T).hom) ⊗≫
        (D.actAt 0 ▷ (X.X ⊗ D.T) ≫ D.T ◁ (β_ X.X D.T).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (X.X ◁ g ≫ (α_ X.X D.A D.T).inv ≫ (β_ X.X D.A).hom ▷ D.T ≫
          (α_ D.A X.X D.T).hom ≫ D.A ◁ (β_ X.X D.T).hom ≫ (α_ D.A D.T X.X).inv) ⊗≫
        D.actAt 0 ▷ (D.T ⊗ X.X) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hn]; monoidal

/-- The slide onto the first sheet. -/
theorem dblCross_slide_fst :
    dblCross (X.sigma 0) (β_ D.T X.X).inv ≫ D.vertex ▷ X.X =
      X.X ◁ D.vertex ≫ dblCross (X.sigma 0) (X.sigma 0) := by
  rw [← cancel_mono (α_ D.T D.T X.X).hom]
  simp only [dblCross, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact X.sigma_slide_fst

/-- The slide between the two sheets, past the vertex back. -/
theorem dblCross_slide_snd :
    dblCross (X.sigma 0) (X.sigma 1) ≫ D.vertexBar ▷ X.X =
      X.X ◁ D.vertexBar ≫ dblCross (X.sigma 1) (X.sigma 0) := by
  have e : dblCross (X.sigma 1) (X.sigma 0) ≫ D.vertex ▷ X.X =
      X.X ◁ D.vertex ≫ dblCross (X.sigma 0) (X.sigma 1) := by
    rw [← cancel_mono (α_ D.T D.T X.X).hom]
    simp only [dblCross, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact X.sigma_slide_snd
  symm
  rw [← X.dblCross_contraction 0, ← D.vertex_vertexBar, comp_whiskerRight, reassoc_of% e,
    ← MonoidalCategory.whiskerLeft_comp_assoc, D.vertexBar_vertex,
    reassoc_of% X.contraction_dblCross 0 1]

/-- The slide onto the second sheet, past the vertex back. -/
theorem dblCross_slide_third :
    dblCross (X.sigma 1) (β_ X.X D.T).hom ≫ D.vertexBar ▷ X.X =
      X.X ◁ D.vertexBar ≫ dblCross (X.sigma 1) (X.sigma 1) := by
  have e : dblCross (X.sigma 1) (X.sigma 1) ≫ D.vertex ▷ X.X =
      X.X ◁ D.vertex ≫ dblCross (X.sigma 1) (β_ X.X D.T).hom := by
    rw [← cancel_mono (α_ D.T D.T X.X).hom]
    simp only [dblCross, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact X.sigma_slide_third
  symm
  rw [← X.dblCross_contraction 1, ← D.vertex_vertexBar, comp_whiskerRight, reassoc_of% e,
    ← MonoidalCategory.whiskerLeft_comp_assoc, D.vertexBar_vertex,
    reassoc_of% X.contraction_dblCross_braiding, ← comp_whiskerRight, D.contraction_vertexBar]

variable {X Y}

/-- A morphism moved onto a line by crossing it and crossing back. -/
def throughLine (i : Fin 2) (f : X.X ⟶ Y.X) : X.X ⊗ D.T ⟶ Y.X ⊗ D.T :=
  X.sigma i ≫ D.T ◁ f ≫ Y.sigmaBar i

/-- The loop of a line, weighted as a bubble, around a morphism moved onto it. -/
def lineLoop (i : Fin 2) (f : X.X ⟶ Y.X) : X.X ⟶ Y.X :=
  loop θ (X.X ◁ D.bubbleWeight ≫ throughLine i f)

/-- A morphism on a line is balanced below. -/
theorem below_throughLine (i : Fin 2) (f : X.X ⟶ Y.X) :
    X.below ≫ throughLine i f = throughLine i f := by
  rw [throughLine, X.below_sigma_assoc]

/-- A morphism on a line is balanced above. -/
theorem throughLine_below (i : Fin 2) (f : X.X ⟶ Y.X) :
    throughLine i f ≫ Y.below = throughLine i f := by
  simp only [throughLine, Category.assoc, sigmaBar_below]

/-- A left linear morphism on a line crosses as it did before. -/
theorem throughLine_sigma (i : Fin 2) {f : X.X ⟶ Y.X}
    (hf : D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f) :
    throughLine i f ≫ Y.sigma i = X.sigma i ≫ D.T ◁ f := by
  have h := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp) hf
  rw [id_tensorHom] at h
  simp only [throughLine, Category.assoc, Y.sigmaBar_sigma, CrossingObject.above]
  rw [h, reassoc_of% X.sigma_above i]

/-- A second line that a morphism crosses before a loop enters the loop between two vertices. -/
theorem sigma_lineLoop (i j : Fin 2) {U V' : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    {cX : X.X ⊗ D.T ⟶ D.T ⊗ X.X} {cY : Y.X ⊗ D.T ⟶ D.T ⊗ Y.X} {f : X.X ⟶ Y.X}
    (hUV : U ≫ V' = contraction (D.actAt j) D.bimodule.actLeft)
    (hV : V' ≫ contraction (D.actAt j) D.bimodule.actLeft = V')
    (sX : dblCross (X.sigma i) cX ≫ V' ▷ X.X = X.X ◁ V' ≫ dblCross (X.sigma j) (X.sigma i))
    (sY : dblCross (Y.sigma i) cY ≫ V' ▷ Y.X = Y.X ◁ V' ≫ dblCross (Y.sigma j) (Y.sigma i))
    (hf : D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f)
    (hc : f ▷ D.T ≫ cY = cX ≫ D.T ◁ f) :
    X.sigma j ≫ D.T ◁ lineLoop i f =
      loopPair θ (X.X ◁ (D.T ◁ D.bubbleWeight ≫ U) ≫ (α_ X.X D.T D.T).inv ≫
        throughLine i f ▷ D.T ≫ (α_ Y.X D.T D.T).hom ≫ Y.X ◁ V') ≫ Y.sigma j := by
  have top : Y.X ◁ V' ≫ (α_ Y.X D.T D.T).inv ≫ Y.sigma j ▷ D.T =
      Y.X ◁ V' ≫ dblCross (Y.sigma j) (Y.sigma i) ≫ (α_ D.T D.T Y.X).hom ≫
        D.T ◁ Y.sigmaBar i ≫ (α_ D.T Y.X D.T).inv := by
    conv_lhs => rw [← hV, MonoidalCategory.whiskerLeft_comp_assoc, Y.contraction_sigma j]
    simp only [dblCross, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Y.sigma_sigmaBar]
  rw [lineLoop, ← loop_whiskerLeft, ← loop_whiskerRight_comp, loopPair, ← loop_comp_whiskerRight]
  refine congrArg (loop θ) ?_
  simp only [Category.assoc]
  rw [top, ← reassoc_of% sY]
  have mid : throughLine i f ▷ D.T ≫ (α_ Y.X D.T D.T).hom ≫ dblCross (Y.sigma i) cY =
      (α_ X.X D.T D.T).hom ≫ dblCross (X.sigma i) cX ≫ (D.T ⊗ D.T) ◁ f := by
    simp only [dblCross, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, throughLine_sigma i hf, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hc,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]
  rw [reassoc_of% mid, Iso.inv_hom_id_assoc, whisker_exchange_assoc, reassoc_of% sX,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hUV]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% X.contraction_dblCross j i]
  calc
    _ = 𝟙 _ ⊗≫ (X.sigma j ▷ D.T ≫ (D.T ⊗ X.X) ◁ D.bubbleWeight) ⊗≫
        D.T ◁ X.sigma i ⊗≫ D.T ◁ D.T ◁ f ⊗≫ D.T ◁ Y.sigmaBar i ⊗≫ 𝟙 _ := by
      simp only [throughLine]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [dblCross]; monoidal

end CrossingObject

end DefectTQFT.SpecialOrbifoldDatum

end
