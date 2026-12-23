/-
The slides of the crossings back.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleVertex

/-!
# Sliding a crossing back past the vertex

The weighted crossings back of an object of `C_A` slide past the weighted vertex as the
crossings do, as the two undo each other on contractions that commute with the vertex.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.sigmaBar_slide_fst`,
  `sigmaBar_slide_snd`, `sigmaBar_slide_third`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C]

/-- A slide of crossings turns into the slide of the crossings back. -/
theorem slide_back {P Q P' Q' : C} {d : P ⟶ Q} {d' : P' ⟶ Q'} {b : Q ⟶ P} {b' : Q' ⟶ P'}
    {f : P ⟶ P'} {g : Q ⟶ Q'} (hs : d ≫ g = f ≫ d') (hb : b ≫ d ≫ b = b)
    (hb' : b' ≫ d' ≫ b' = b') (hg : g ≫ b' ≫ d' = b ≫ d ≫ g)
    (hf : f ≫ d' ≫ b' = d ≫ b ≫ f) : g ≫ b' = b ≫ f := by
  conv_lhs => rw [← hb', reassoc_of% hg, reassoc_of% hs, hf, reassoc_of% hb]

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The weighted vertex carries the first sheet of its first input to that of its second
output. -/
theorem vertex_right_first :
    D.vertex ▷ D.A ≫ actSecondRight (D.actAt 0) D.T =
      actFirstRight false (D.actAt 0) D.T ≫ D.vertex := by
  simp only [vertex, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst]
  have e : D.alpha ▷ D.A ≫ actSecondRight (D.actAt 0) D.T =
      actFirstRight false (D.actAt 0) D.T ≫ D.alpha := D.alpha_right_first.symm
  rw [reassoc_of% e, actFirstRight_natural_fst_assoc false (D.actAt_sheetWeight 1 0) D.T]

/-- The weighted vertex carries the first sheet of its second input to the second sheet of its
second output. -/
theorem vertex_right_second :
    D.vertex ▷ D.A ≫ actSecondRight (D.actAt 1) D.T =
      actSecondRight (D.actAt 0) D.T ≫ D.vertex := by
  simp only [vertex, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst]
  have e : D.alpha ▷ D.A ≫ actSecondRight (D.actAt 1) D.T =
      actSecondRight (D.actAt 0) D.T ≫ D.alpha := D.alpha_right_second.symm
  rw [reassoc_of% e, reassoc_of% actSecondRight_natural_fst]

/-- The weighted vertex carries the second sheet of its second input to that of its first
output. -/
theorem vertex_right_third :
    D.vertex ▷ D.A ≫ actFirstRight true (D.actAt 1) D.T =
      actSecondRight (D.actAt 1) D.T ≫ D.vertex := by
  simp only [vertex, comp_whiskerRight, Category.assoc]
  rw [actFirstRight_natural_fst true (D.actAt_sheetWeight 0 1) D.T]
  have e : D.alpha ▷ D.A ≫ actFirstRight true (D.actAt 1) D.T =
      actSecondRight (D.actAt 1) D.T ≫ D.alpha := D.alpha_right_third.symm
  rw [reassoc_of% e, reassoc_of% actSecondRight_natural_fst]

namespace CrossingObject

variable {D} (X : D.CrossingObject) (i j : Fin 2)

/-- The contraction below a crossing on the second line passes the crossing back of the first. -/
theorem below_sigmaBar_pass :
    D.T ◁ X.below ≫ (α_ D.T X.X D.T).inv ≫ X.sigmaBar i ▷ D.T ≫ (α_ X.X D.T D.T).hom =
      (α_ D.T X.X D.T).inv ≫ X.sigmaBar i ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫
        X.X ◁ contraction (D.actAt i) D.bimodule.actLeft := by
  have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) (X.isCrossingBar_sigmaBar i).right.symm (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
  rw [← cancel_mono (α_ X.X D.T D.T).inv, ← cancel_epi (α_ D.T X.X D.T).hom]
  simpa using e.symm

/-- The contraction above a crossing on the first line passes the crossing of the second. -/
theorem above_sigma_pass :
    X.above i ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫ D.T ◁ X.sigma j =
      (α_ D.T X.X D.T).hom ≫ D.T ◁ X.sigma j ≫ (α_ D.T D.T X.X).inv ≫
        contraction (D.actAt i) D.bimodule.actLeft ▷ X.X ≫ (α_ D.T D.T X.X).hom := by
  have e := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
    (X.isCrossing_sigma j).left.symm
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  rw [← cancel_epi (α_ D.T X.X D.T).inv]
  simpa using e.symm

variable (a : X.X ⊗ D.T ⟶ D.T ⊗ X.X) (b : D.T ⊗ X.X ⟶ X.X ⊗ D.T)

/-- A braided line between a crossing and its inverse. -/
@[reassoc]
theorem dblCross_crossPair_of_inv (h : a ≫ b = 𝟙 _) :
    dblCross (X.sigma i) a ≫ crossPair (X.sigmaBar i) b =
      (α_ X.X D.T D.T).inv ≫ X.below ▷ D.T ≫ (α_ X.X D.T D.T).hom := by
  simp only [dblCross, crossPair, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, X.sigma_sigmaBar i]

/-- Two crossings and their inverses. -/
@[reassoc]
theorem dblCross_crossPair_sigma :
    dblCross (X.sigma i) (X.sigma j) ≫ crossPair (X.sigmaBar i) (X.sigmaBar j) =
      (α_ X.X D.T D.T).inv ≫ X.below ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫
        X.X ◁ contraction (D.actAt i) D.bimodule.actLeft := by
  simp only [dblCross, crossPair, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, X.sigma_sigmaBar j, below_sigmaBar_pass, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, X.sigma_sigmaBar i]

/-- Two crossings back and their inverses. -/
@[reassoc]
theorem crossPair_dblCross_sigma :
    crossPair (X.sigmaBar i) (X.sigmaBar j) ≫ dblCross (X.sigma i) (X.sigma j) =
      (α_ D.T D.T X.X).hom ≫ D.T ◁ X.above j ≫ (α_ D.T D.T X.X).inv ≫
        contraction (D.actAt i) D.bimodule.actLeft ▷ X.X := by
  simp only [dblCross, crossPair, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, X.sigmaBar_sigma i, reassoc_of% above_sigma_pass,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, X.sigmaBar_sigma j, Iso.hom_inv_id,
    Category.comp_id]

/-- A braided line between a crossing back and its inverse. -/
@[reassoc]
theorem crossPair_dblCross_of_inv :
    crossPair (X.sigmaBar i) b ≫ dblCross (X.sigma i) a =
      (α_ D.T D.T X.X).hom ≫ D.T ◁ b ≫ (α_ D.T X.X D.T).inv ≫ X.above i ▷ D.T ≫
        (α_ D.T X.X D.T).hom ≫ D.T ◁ a ≫ (α_ D.T D.T X.X).inv := by
  simp only [dblCross, crossPair, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, X.sigmaBar_sigma i]

/-- A crossing back with a braided line absorbs its inverse. -/
theorem sigmaBar_inv_absorb (h : a ≫ b = 𝟙 _) :
    crossPair (X.sigmaBar i) b ≫ dblCross (X.sigma i) a ≫ crossPair (X.sigmaBar i) b =
      crossPair (X.sigmaBar i) b := by
  rw [dblCross_crossPair_of_inv X i a b h]
  simp only [crossPair, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, X.sigmaBar_below i]

/-- A pair of crossings back absorbs its inverse. -/
theorem sigmaBar_sigmaBar_absorb :
    crossPair (X.sigmaBar i) (X.sigmaBar j) ≫ dblCross (X.sigma i) (X.sigma j) ≫
      crossPair (X.sigmaBar i) (X.sigmaBar j) = crossPair (X.sigmaBar i) (X.sigmaBar j) := by
  rw [dblCross_crossPair_sigma]
  simp only [crossPair, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, X.sigmaBar_below i, ← below_sigmaBar_pass,
    ← whiskerLeft_comp_assoc, X.sigmaBar_below j]

/-- The vertex commutes with the contraction below a crossing. -/
theorem below_vertex :
    X.below ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertex =
      (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertex ≫ (α_ X.X D.T D.T).inv ≫ X.below ▷ D.T ≫
        (α_ X.X D.T D.T).hom := by
  have e := whiskerLeft_contraction X.bimodule.actRight (l := D.bimodule.actLeft)
    (l' := actFirstLeft D.bimodule.actLeft D.T) (f := D.vertex) (by
      have h := vertex_left (D := D)
      simp only [actFirstLeft, Category.assoc] at h ⊢
      rw [← h, Iso.hom_inv_id_assoc])
  rw [e, contraction_actFirstLeft]

/-- The contraction at a sheet of the second line moves along with that sheet. -/
theorem above_vertex_of {i j : Fin 2} {r : (D.T ⊗ D.T) ⊗ D.A ⟶ D.T ⊗ D.T}
    (h : D.vertex ▷ D.A ≫ actSecondRight (D.actAt j) D.T = r ≫ D.vertex)
    (hr : r = actSecondRight (D.actAt i) D.T) :
    D.vertex ▷ X.X ≫ (α_ D.T D.T X.X).hom ≫ D.T ◁ X.above j =
      (α_ D.T D.T X.X).hom ≫ D.T ◁ X.above i ≫ (α_ D.T D.T X.X).inv ≫
        D.vertex ▷ X.X ≫ (α_ D.T D.T X.X).hom := by
  subst hr
  have e := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft)
    (l' := X.bimodule.actLeft) h (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
  rw [← cancel_mono (α_ D.T D.T X.X).inv]
  simpa using e

/-- The weighted crossing back slides past the vertex, passing over the line beside it. -/
theorem sigmaBar_slide_fst :
    D.vertex ▷ X.X ≫ crossPair (X.sigmaBar 0) (X.sigmaBar 0) =
      crossPair (X.sigmaBar 0) (β_ D.T X.X).hom ≫ X.X ◁ D.vertex := by
  refine slide_back X.sigma_dblCross_fst (sigmaBar_inv_absorb X 0 _ _ (Iso.inv_hom_id _))
    (sigmaBar_sigmaBar_absorb X 0 0) ?_ ?_
  · have h1 := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft)
      (l' := X.bimodule.actLeft) D.vertex_right_first (by simp)
    simp only [tensorHom_id, contraction_actSecondRight, contraction_actFirstRight,
      crossLeftwards, Category.assoc] at h1
    rw [crossPair_dblCross_sigma, crossPair_dblCross_of_inv_assoc, reassoc_of% h1]
    rw [← comp_whiskerRight, D.vertex_contraction]
  · rw [dblCross_crossPair_sigma, dblCross_crossPair_of_inv_assoc X 0 _ _ (Iso.inv_hom_id _),
      X.below_vertex, ← cancel_epi (α_ X.X D.T D.T).hom]
    simp only [Iso.hom_inv_id_assoc]
    rw [← reassoc_of% X.below_vertex, ← MonoidalCategory.whiskerLeft_comp,
      D.vertex_contraction, X.below_vertex]

/-- The weighted crossing back slides past the vertex between the sheets. -/
theorem sigmaBar_slide_snd :
    D.vertex ▷ X.X ≫ crossPair (X.sigmaBar 0) (X.sigmaBar 1) =
      crossPair (X.sigmaBar 1) (X.sigmaBar 0) ≫ X.X ◁ D.vertex := by
  refine slide_back X.sigma_dblCross_snd (sigmaBar_sigmaBar_absorb X 1 0)
    (sigmaBar_sigmaBar_absorb X 0 1) ?_ ?_
  · rw [crossPair_dblCross_sigma, crossPair_dblCross_sigma_assoc,
      reassoc_of% X.above_vertex_of D.vertex_right_second rfl, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight, ← comp_whiskerRight, D.vertex_contraction, D.contraction_vertex]
  · rw [dblCross_crossPair_sigma, dblCross_crossPair_sigma_assoc,
      ← MonoidalCategory.whiskerLeft_comp, D.contraction_vertex, X.below_vertex,
      ← cancel_epi (α_ X.X D.T D.T).hom]
    simp only [Iso.hom_inv_id_assoc]
    rw [← reassoc_of% X.below_vertex, ← MonoidalCategory.whiskerLeft_comp,
      D.vertex_contraction, X.below_vertex]

/-- The weighted crossing back slides past the vertex, passing under the line beside it. -/
theorem sigmaBar_slide_third :
    D.vertex ▷ X.X ≫ crossPair (X.sigmaBar 1) (β_ X.X D.T).inv =
      crossPair (X.sigmaBar 1) (X.sigmaBar 1) ≫ X.X ◁ D.vertex := by
  refine slide_back X.sigma_dblCross_third (sigmaBar_sigmaBar_absorb X 1 1)
    (sigmaBar_inv_absorb X 1 _ _ (Iso.hom_inv_id _)) ?_ ?_
  · have h1 := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft)
      (l' := X.bimodule.actLeft) D.vertex_right_third (by simp)
    simp only [tensorHom_id, contraction_actSecondRight, contraction_actFirstRight,
      crossLeftwards, Iso.symm_hom, Iso.symm_inv, Category.assoc] at h1
    rw [crossPair_dblCross_of_inv, crossPair_dblCross_sigma_assoc, h1, ← comp_whiskerRight,
      D.contraction_vertex]
  · rw [dblCross_crossPair_of_inv X 1 _ _ (Iso.hom_inv_id _), dblCross_crossPair_sigma_assoc,
      ← MonoidalCategory.whiskerLeft_comp, D.contraction_vertex, X.below_vertex,
      ← cancel_epi (α_ X.X D.T D.T).hom]
    simp only [Iso.hom_inv_id_assoc]

end CrossingObject

end SpecialOrbifoldDatum

end DefectTQFT

end
