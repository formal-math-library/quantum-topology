/-
The move that exchanges the tetrahedra around the edge `14`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.Slides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Pentagon
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Vertices

/-!
# The move of the pattern `{1, 4}`

Of five vertices `0 < 1 < 2 < 3 < 4` the three tetrahedra around the edge `14` are `0134`,
`1234` of one sign and `0124` of the other; the two about the triangle `023` are `0123` and
`0234`.  The identities follow from the pentagon by cancelling vertices against their inverses.

## Main results

* `FieldTheoryResults.Orbifold.vertex_oneFour`, `vertex_oneFour_opposite`: the weightless identities.
* `FieldTheoryResults.Orbifold.alpha_oneFour`, `alpha_oneFour_opposite`: those of `α`, `ᾱ`, with `ψ²` on
  the inner edge.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The braiding of `T` with itself backwards carries the contraction of the second sheet of the
first line with the line behind. -/
theorem contraction_actFirstRight_braiding (i : Fin 2) :
    contraction (D.actAt i) D.bimodule.actLeft ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
        D.T ◁ (β_ D.T D.T).inv ≫ (α_ D.T D.T D.T).inv =
      (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫ (α_ D.T D.T D.T).inv ≫
        contraction (actFirstRight false (D.actAt i) D.T) D.bimodule.actLeft := by
  rw [contraction_actFirstRight]
  simp [crossLeftwards]

/-- The same for the contraction that passes over. -/
theorem braiding_contraction_actFirstRight (i : Fin 2) :
    (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫ (α_ D.T D.T D.T).inv ≫
        contraction (D.actAt i) D.bimodule.actLeft ▷ D.T =
      contraction (actFirstRight true (D.actAt i) D.T) D.bimodule.actLeft ≫
        (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫ (α_ D.T D.T D.T).inv := by
  rw [contraction_actFirstRight]
  simp [crossLeftwards]

/-- **The weightless move `{1, 4}`**: two vertices back and a vertex around the edge `14` are a
vertex and a vertex back. -/
theorem vertex_oneFour :
    (α_ D.T D.T D.T).inv ≫ D.vertexBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertexBar ≫
        (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      D.T ◁ D.vertex ≫ (α_ D.T D.T D.T).inv ≫ D.vertexBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
        D.T ◁ (β_ D.T D.T).hom := by
  let V := D.vertex
  let W := D.vertexBar
  let l := D.bimodule.actLeft
  have hC0 : (α_ D.T D.T D.T).hom ≫ D.T ◁ contraction (D.actAt 0) l ≫
      (α_ D.T D.T D.T).inv ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ contraction (D.actAt 1) l :=
    whiskerRight_contraction_sheet (isCrossing_vertex D)
  have hC1 : V ▷ D.T ≫ contraction (actFirstRight true (D.actAt 1) D.T) l =
      (α_ D.T D.T D.T).hom ≫ D.T ◁ contraction (D.actAt 1) l ≫
        (α_ D.T D.T D.T).inv ≫ V ▷ D.T :=
    whiskerRight_contraction_rev (isCrossing_vertex D)
  have hleft : contraction (D.actAt 0) l ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ V =
      (α_ D.T D.T D.T).hom ≫ D.T ◁ V ≫ (α_ D.T D.T D.T).inv ≫
        contraction (D.actAt 0) l ▷ D.T ≫ (α_ D.T D.T D.T).hom :=
    contraction_whiskerLeft_crossing (isCrossing_vertex D)
  -- the left side followed by the crossing of the two outer lines and one more vertex
  let Y := (α_ D.T D.T D.T).inv ≫ W ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ W ≫
    (α_ D.T D.T D.T).inv ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫
      (α_ D.T D.T D.T).inv
  have hY : Y ≫ V ▷ D.T =
      D.T ◁ V ≫ (α_ D.T D.T D.T).inv ≫ contraction (D.actAt 0) l ▷ D.T := by
    calc _ = (α_ D.T D.T D.T).inv ≫ W ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ W ≫
          (α_ D.T D.T D.T).inv ≫ (V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫
            (α_ D.T D.T D.T).inv ≫ V ▷ D.T) := by simp [Y]
      _ = (α_ D.T D.T D.T).inv ≫ W ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (W ≫ V) ≫
          (α_ D.T D.T D.T).inv ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ V ≫
            (α_ D.T D.T D.T).inv := by
        rw [vertex_pentagon]; simp [V, W]
      _ = (α_ D.T D.T D.T).inv ≫ (W ≫ V) ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
          D.T ◁ (contraction (D.actAt 1) l ≫ V) ≫ (α_ D.T D.T D.T).inv := by
        rw [show W ≫ V = contraction (D.actAt 0) l from D.vertexBar_vertex, reassoc_of% hC0]
        simp [l, W, V, ← D.vertexBar_vertex]
      _ = _ := by
        rw [show contraction (D.actAt 1) l ≫ V = V from D.contraction_vertex,
          show W ≫ V = contraction (D.actAt 0) l from D.vertexBar_vertex, reassoc_of% hleft]
        simp
  have hYC : Y ≫ contraction (D.actAt 1) l ▷ D.T = Y := by
    simp only [Y, Category.assoc, l]
    rw [braiding_contraction_actFirstRight, reassoc_of% hC1, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [show W ≫ contraction (D.actAt 1) D.bimodule.actLeft = W from vertexBar_contraction D]
  have h : Y = D.T ◁ V ≫ (α_ D.T D.T D.T).inv ≫ W ▷ D.T := by
    rw [← hYC, ← D.vertex_vertexBar, comp_whiskerRight, reassoc_of% hY, ← comp_whiskerRight,
      contraction_vertexBar]
  have h' := congrArg (· ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).hom) h
  simp only [Category.assoc, Y, V, W] at h'
  rw [← h']
  simp

/-- **The weightless move `{1, 4}` with the signs changed.** -/
theorem vertex_oneFour_opposite :
    (α_ D.T D.T D.T).inv ≫ D.vertexBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertex ≫
        (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      D.T ◁ (β_ D.T D.T).inv ≫ (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫
        (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertexBar := by
  let V := D.vertex
  let W := D.vertexBar
  let l := D.bimodule.actLeft
  let b := (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫ (α_ D.T D.T D.T).inv
  have hC0 : (α_ D.T D.T D.T).hom ≫ D.T ◁ contraction (D.actAt 0) l ≫
      (α_ D.T D.T D.T).inv ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ contraction (D.actAt 1) l :=
    whiskerRight_contraction_sheet (isCrossing_vertex D)
  have hfirst : contraction (actFirstRight false (D.actAt 0) D.T) l ≫ V ▷ D.T =
      V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ contraction (D.actAt 0) l ≫
        (α_ D.T D.T D.T).inv := by
    have e := contraction_natural (g := 𝟙 D.T) (l := l) (l' := l)
      (vertex_actFirstRight D).symm (by simp)
    simp only [tensorHom_id, contraction_actSecondRight] at e
    exact e.symm
  have hP : b ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ W =
      W ▷ D.T ≫ (V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫
        (α_ D.T D.T D.T).inv ≫ V ▷ D.T) ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ W := by
    calc b ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ W
        = b ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
            D.T ◁ (contraction (D.actAt 0) l ≫ W) := by
          rw [show contraction (D.actAt 0) l ≫ W = W from contraction_vertexBar D]
      _ = b ≫ contraction (actFirstRight false (D.actAt 0) D.T) l ≫ V ▷ D.T ≫
            (α_ D.T D.T D.T).hom ≫ D.T ◁ W := by
          rw [reassoc_of% hfirst]; simp
      _ = contraction (D.actAt 0) l ▷ D.T ≫ b ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
            D.T ◁ W := by
          simp only [b, l, Category.assoc]
          rw [reassoc_of% contraction_actFirstRight_braiding D 0]
      _ = _ := by
          rw [← D.vertexBar_vertex]
          simp [b, V, W]
  have h : b ≫ V ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ W =
      W ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ V ≫ (α_ D.T D.T D.T).inv ≫ V ▷ D.T ≫
        (α_ D.T D.T D.T).hom := by
    rw [hP, vertex_pentagon]
    simp only [V, W, l, Category.assoc, Iso.inv_hom_id_assoc] at hC0 ⊢
    rw [← MonoidalCategory.whiskerLeft_comp, D.vertex_vertexBar, ← hC0, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, D.vertex_contraction]
  have h' := congrArg ((α_ D.T D.T D.T).inv ≫ ·) h
  simp only [b, V, W, Category.assoc, Iso.inv_hom_id_assoc] at h'
  exact h'.symm

/-- **The move `{1, 4}`**: `α` and `ᾱ` twice, with `ψ²` on the inner edge `14`, are `ᾱ` and `α`. -/
theorem alpha_oneFour :
    (α_ D.T D.T D.T).inv ≫ D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.alphaBar ≫
        (α_ D.T D.T D.T).inv ≫ (D.weightAt 1 ▷ D.T ≫ D.alpha) ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      D.T ◁ D.alpha ≫ (α_ D.T D.T D.T).inv ≫ D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
        D.T ◁ (β_ D.T D.T).hom := by
  let s := (D.sheetWeight 0).hom
  let u := (D.sheetWeight 1).hom
  let p := D.leftWeight.hom
  let e : D.T ⊗ (D.T ⊗ D.T) ≅ D.T ⊗ (D.T ⊗ D.T) :=
    whiskerRightIso (D.sheetWeight 0) (D.T ⊗ D.T) ≪≫
      whiskerLeftIso D.T (whiskerLeftIso D.T D.leftWeight)
  have he : e.hom = s ▷ (D.T ⊗ D.T) ≫ D.T ◁ (D.T ◁ p) := rfl
  have hV : D.vertex = D.T ◁ p ≫ D.alpha ≫ s ▷ D.T := by
    rw [SpecialOrbifoldDatum.vertex, reassoc_of% D.sheetWeight_comp 1 D.contraction_alpha]
  have hbd : D.alphaBar ≫ u ▷ D.T = D.alphaBar ≫ D.T ◁ p :=
    alphaBar_edge_bd D D.isCentralEnd_psi
  have hW : D.vertexBar = s ▷ D.T ≫ D.alphaBar ≫ D.T ◁ p :=
    congrArg (s ▷ D.T ≫ ·) hbd
  have hW' : D.vertexBar = D.T ◁ p ≫ D.alphaBar ≫ D.T ◁ p := by
    rw [hW, reassoc_of% D.sheetWeight_comp 0 D.contraction_alphaBar]
  have hab : D.T ◁ s ≫ D.alphaBar = D.alphaBar ≫ s ▷ D.T := alphaBar_edge_ab D D.psi.hom
  have h := vertex_oneFour D
  rw [← cancel_epi e.hom, ← cancel_mono e.hom, he]
  refine Eq.trans (Eq.symm ?_) (h.trans ?_)
  · calc
      _ = (α_ D.T D.T D.T).inv ≫ (s ▷ D.T ≫ D.alphaBar ≫ u ▷ D.T) ▷ D.T ≫
          (α_ D.T D.T D.T).hom ≫ D.T ◁ (D.T ◁ p ≫ D.alphaBar ≫ D.T ◁ p) ≫
            (α_ D.T D.T D.T).inv ≫ (u ▷ D.T ≫ D.alpha ≫ s ▷ D.T) ▷ D.T ≫
              (α_ D.T D.T D.T).hom := by
        conv_lhs => enter [2, 2, 2, 1]; rw [hW']
        rfl
      _ = 𝟙 _ ⊗≫ s ▷ (D.T ⊗ D.T) ⊗≫ D.alphaBar ▷ D.T ⊗≫
          (u ▷ (D.T ⊗ D.T) ≫ D.T ◁ (D.T ◁ p ≫ D.alphaBar ≫ D.T ◁ p)) ⊗≫
            u ▷ (D.T ⊗ D.T) ⊗≫ (D.alpha ≫ s ▷ D.T) ▷ D.T ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ s ▷ (D.T ⊗ D.T) ⊗≫ (D.alphaBar ▷ D.T ≫ (D.T ⊗ D.T) ◁ p) ⊗≫
          D.T ◁ D.alphaBar ⊗≫
            ((D.T ⊗ D.T) ◁ p ≫ ((u ≫ u) ▷ D.T ≫ D.alpha ≫ s ▷ D.T) ▷ D.T) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (f := u)]; monoidal
      _ = 𝟙 _ ⊗≫ s ▷ (D.T ⊗ D.T) ⊗≫ D.T ◁ (D.T ◁ p) ⊗≫ D.alphaBar ▷ D.T ⊗≫
          D.T ◁ D.alphaBar ⊗≫ ((u ≫ u) ▷ D.T ≫ D.alpha ≫ s ▷ D.T) ▷ D.T ⊗≫
            (D.T ⊗ D.T) ◁ p ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (f := D.alphaBar),
          whisker_exchange (f := (u ≫ u) ▷ D.T ≫ D.alpha ≫ s ▷ D.T)]
        monoidal
      _ = _ := by
        rw [show u ≫ u = D.weightAt 1 from rfl]
        monoidal
  · rw [hV, hW]
    calc
      _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ◁ p ≫ D.alpha) ⊗≫ (D.T ◁ (s ▷ D.T) ≫ s ▷ (D.T ⊗ D.T)) ⊗≫
          D.alphaBar ▷ D.T ⊗≫ D.T ◁ (p ▷ D.T ≫ (β_ D.T D.T).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (D.T ◁ (D.T ◁ p ≫ D.alpha) ≫ s ▷ (D.T ⊗ D.T)) ⊗≫
          (D.T ◁ s ≫ D.alphaBar) ▷ D.T ⊗≫ D.T ◁ ((β_ D.T D.T).hom ≫ D.T ◁ p) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, BraidedCategory.braiding_naturality_left]; monoidal
      _ = 𝟙 _ ⊗≫ (s ▷ (D.T ⊗ D.T) ≫ D.T ◁ (D.T ◁ p ≫ D.alpha)) ⊗≫
          D.alphaBar ▷ D.T ⊗≫ (s ▷ (D.T ⊗ D.T) ≫ D.T ◁ ((β_ D.T D.T).hom ≫ D.T ◁ p)) ⊗≫
            𝟙 _ := by
        rw [hab, whisker_exchange (f := s)]; monoidal
      _ = 𝟙 _ ⊗≫ s ▷ (D.T ⊗ D.T) ⊗≫ D.T ◁ (D.T ◁ p ≫ D.alpha) ⊗≫ D.alphaBar ▷ D.T ⊗≫
          (D.T ◁ (β_ D.T D.T).hom ≫ s ▷ (D.T ⊗ D.T)) ⊗≫ D.T ◁ (D.T ◁ p) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by monoidal

/-- **The move `{1, 4}` with the signs changed**: `ᾱ` and `α` twice, with `ψ²` on the inner edge
`14`, are `α` and `ᾱ`. -/
theorem alpha_oneFour_opposite :
    (α_ D.T D.T D.T).inv ≫ D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.alpha ≫
        (α_ D.T D.T D.T).inv ≫ (D.weightAt 1 ▷ D.T ≫ D.alpha) ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      D.T ◁ (β_ D.T D.T).inv ≫ (α_ D.T D.T D.T).inv ≫ D.alpha ▷ D.T ≫
        (α_ D.T D.T D.T).hom ≫ D.T ◁ D.alphaBar := by
  let s := (D.sheetWeight 0).hom
  let u := (D.sheetWeight 1).hom
  let p := D.leftWeight.hom
  let e : D.T ⊗ (D.T ⊗ D.T) ≅ D.T ⊗ (D.T ⊗ D.T) :=
    whiskerRightIso (D.sheetWeight 0) (D.T ⊗ D.T) ≪≫
      whiskerLeftIso D.T (whiskerLeftIso D.T D.leftWeight)
  let e' : D.T ⊗ (D.T ⊗ D.T) ≅ D.T ⊗ (D.T ⊗ D.T) :=
    whiskerRightIso (D.sheetWeight 0) (D.T ⊗ D.T) ≪≫
      whiskerLeftIso D.T (whiskerRightIso (D.sheetWeight 1) D.T)
  have he : e.hom = s ▷ (D.T ⊗ D.T) ≫ D.T ◁ (D.T ◁ p) := rfl
  have he' : e'.hom = s ▷ (D.T ⊗ D.T) ≫ D.T ◁ (u ▷ D.T) := rfl
  have hV : D.vertex = D.T ◁ p ≫ D.alpha ≫ s ▷ D.T := by
    rw [SpecialOrbifoldDatum.vertex, reassoc_of% D.sheetWeight_comp 1 D.contraction_alpha]
  have hW : D.vertexBar = s ▷ D.T ≫ D.alphaBar ≫ u ▷ D.T := rfl
  have hsecond : D.T ◁ s ≫ D.alpha = D.alpha ≫ D.T ◁ u := D.alpha_sheetWeight_second
  have hfirst : s ▷ D.T ≫ D.alpha = D.alpha ≫ D.T ◁ s := D.alpha_sheetWeight_first
  have h := vertex_oneFour_opposite D
  rw [← cancel_epi e.hom, ← cancel_mono e'.hom, he, he']
  refine Eq.trans (Eq.symm ?_) (h.trans ?_)
  · calc
      _ = (α_ D.T D.T D.T).inv ≫ (s ▷ D.T ≫ D.alphaBar ≫ u ▷ D.T) ▷ D.T ≫
          (α_ D.T D.T D.T).hom ≫ D.T ◁ (D.T ◁ p ≫ D.alpha ≫ s ▷ D.T) ≫
            (α_ D.T D.T D.T).inv ≫ (u ▷ D.T ≫ D.alpha ≫ s ▷ D.T) ▷ D.T ≫
              (α_ D.T D.T D.T).hom := by
        conv_lhs => enter [2, 2, 2, 1]; rw [hV]
        rfl
      _ = 𝟙 _ ⊗≫ s ▷ (D.T ⊗ D.T) ⊗≫ D.alphaBar ▷ D.T ⊗≫
          (u ▷ (D.T ⊗ D.T) ≫ D.T ◁ (D.T ◁ p ≫ D.alpha)) ⊗≫
          (D.T ◁ (s ▷ D.T) ≫ u ▷ (D.T ⊗ D.T)) ⊗≫ (D.alpha ≫ s ▷ D.T) ▷ D.T ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ s ▷ (D.T ⊗ D.T) ⊗≫ (D.alphaBar ▷ D.T ≫ (D.T ⊗ D.T) ◁ p) ⊗≫
          D.T ◁ D.alpha ⊗≫ (u ≫ u) ▷ (D.T ⊗ D.T) ⊗≫
          (D.T ◁ s ≫ D.alpha) ▷ D.T ⊗≫ s ▷ D.T ▷ D.T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (f := u), whisker_exchange (f := u) (g := s ▷ D.T)]; monoidal
      _ = 𝟙 _ ⊗≫ s ▷ (D.T ⊗ D.T) ⊗≫ (D.T ⊗ D.T) ◁ p ⊗≫ D.alphaBar ▷ D.T ⊗≫
          D.T ◁ D.alpha ⊗≫ ((u ≫ u) ▷ D.T ≫ D.alpha) ▷ D.T ⊗≫
          (D.T ◁ u ≫ s ▷ D.T) ▷ D.T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (f := D.alphaBar), hsecond]; monoidal
      _ = _ := by
        rw [whisker_exchange, show u ≫ u = D.weightAt 1 from rfl]; monoidal
  · rw [hV, hW]
    calc
      _ = 𝟙 _ ⊗≫ D.T ◁ ((β_ D.T D.T).inv ≫ p ▷ D.T) ⊗≫ (D.T ◁ (𝟙 D.T)) ▷ D.T ⊗≫
          (D.T ◁ (𝟙 D.T)) ▷ D.T ⊗≫ D.alpha ▷ D.T ⊗≫
          (s ▷ (D.T ⊗ D.T) ≫ D.T ◁ (s ▷ D.T ≫ D.alphaBar ≫ u ▷ D.T)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ◁ p ≫ (β_ D.T D.T).inv) ⊗≫ (D.alpha ≫ D.T ◁ s) ▷ D.T ⊗≫
          (D.T ◁ (D.alphaBar ≫ u ▷ D.T) ≫ s ▷ (D.T ⊗ D.T)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (f := s), BraidedCategory.braiding_inv_naturality_right]
        monoidal
      _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ◁ p) ⊗≫ (D.T ◁ (β_ D.T D.T).inv ≫ s ▷ (D.T ⊗ D.T)) ⊗≫
          D.alpha ▷ D.T ⊗≫
          D.T ◁ D.alphaBar ⊗≫ (D.T ◁ (u ▷ D.T) ≫ s ▷ (D.T ⊗ D.T)) ⊗≫ 𝟙 _ := by
        rw [← hfirst]; monoidal
      _ = 𝟙 _ ⊗≫ (D.T ◁ (D.T ◁ p) ≫ s ▷ (D.T ⊗ D.T)) ⊗≫ D.T ◁ (β_ D.T D.T).inv ⊗≫
          D.alpha ▷ D.T ⊗≫
          D.T ◁ D.alphaBar ⊗≫ (s ▷ (D.T ⊗ D.T) ≫ D.T ◁ (u ▷ D.T)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

end FieldTheoryResults.Orbifold

end
