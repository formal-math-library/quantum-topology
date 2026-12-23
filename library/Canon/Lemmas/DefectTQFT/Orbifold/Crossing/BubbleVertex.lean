/-
The double crossing passes the vertex.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleCrossing

/-!
# The double crossing passes the vertex

Both sides are compared after the crossings of both strands over both lines, which are
injective on maps that absorb the contractions.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.doubleCrossing_vertex`: it passes the vertex.
* `doubleCrossing_sheetWeight`: it passes the weights of the sheets.
* `contraction_average_doubleCrossing`: it is the contraction with its average beside `T`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Mixed

variable {A X Y S S' S'' : C}

/-- A pair crosses with the first object onto the sheet and the second past it. -/
theorem crossPair_right_fst {ov : Bool} {a : X ⊗ S' ⟶ S'' ⊗ X} {b : Y ⊗ S ⟶ S' ⊗ Y}
    {rS : S ⊗ A ⟶ S} {rS' : S' ⊗ A ⟶ S'} {rX : X ⊗ A ⟶ X}
    (ha : actSecondRight rS' X ≫ a = a ▷ A ≫ actSecondRight rX S'')
    (hb : actSecondRight rS Y ≫ b = b ▷ A ≫ actFirstRight ov rS' Y) :
    actSecondRight rS (X ⊗ Y) ≫ crossPair a b =
      crossPair a b ▷ A ≫ actSecondRight (actFirstRight ov rX Y) S'' := by
  simp only [actSecondRight, actFirstRight, Category.assoc] at ha hb
  simp only [actSecondRight, actFirstRight, crossPair]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((α_ Y S A).hom ≫ Y ◁ rS ≫ b) ⊗≫ a ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ b ▷ A ⊗≫ (X ⊗ S') ◁ (crossLeftwards ov A Y).hom ⊗≫
          ((α_ X S' A).hom ≫ X ◁ rS' ≫ a) ▷ Y ⊗≫ 𝟙 _ := by rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ b ▷ A ⊗≫ ((X ⊗ S') ◁ (crossLeftwards ov A Y).hom ≫ a ▷ (A ⊗ Y)) ⊗≫
          S'' ◁ rX ▷ Y ⊗≫ 𝟙 _ := by rw [ha]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A pair crosses back with the first object from the sheet and the second past it. -/
theorem crossPairBar_right_fst {ov : Bool} {a : S ⊗ X ⟶ X ⊗ S'} {b : S' ⊗ Y ⟶ Y ⊗ S''}
    {rX : X ⊗ A ⟶ X} {rS' : S' ⊗ A ⟶ S'} {rS'' : S'' ⊗ A ⟶ S''}
    (ha : actSecondRight rX S ≫ a = a ▷ A ≫ actSecondRight rS' X)
    (hb : actFirstRight ov rS' Y ≫ b = b ▷ A ≫ actSecondRight rS'' Y) :
    actSecondRight (actFirstRight ov rX Y) S ≫ crossPairBar a b =
      crossPairBar a b ▷ A ≫ actSecondRight rS'' (X ⊗ Y) := by
  simp only [actSecondRight, actFirstRight, Category.assoc] at ha hb
  simp only [actSecondRight, actFirstRight, crossPairBar]
  calc
    _ = 𝟙 _ ⊗≫ (S ⊗ X) ◁ (crossLeftwards ov A Y).hom ⊗≫
          ((α_ S X A).hom ≫ S ◁ rX ≫ a) ▷ Y ⊗≫ X ◁ b ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((S ⊗ X) ◁ (crossLeftwards ov A Y).hom ≫ a ▷ (A ⊗ Y)) ⊗≫
          X ◁ rS' ▷ Y ⊗≫ X ◁ b ⊗≫ 𝟙 _ := by rw [ha]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (Y ⊗ A) ⊗≫
          X ◁ ((α_ S' Y A).hom ≫ S' ◁ (crossLeftwards ov A Y).hom ≫ (α_ S' A Y).inv ≫
            rS' ▷ Y ≫ b) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [hb]; monoidal

/-- An action on the lower right object passes under in a braiding. -/
theorem actSecondRight_braiding (r : Y ⊗ A ⟶ Y) :
    actSecondRight r X ≫ (β_ X Y).hom = (β_ X Y).hom ▷ A ≫ actFirstRight false r X := by
  simp only [actSecondRight, actFirstRight, crossLeftwards, Category.assoc]
  rw [braiding_naturality_right, braiding_tensor_right_hom]
  simp

/-- An action on the lower left object passes over in a braiding. -/
theorem actFirstRight_braiding (r : X ⊗ A ⟶ X) :
    actFirstRight true r Y ≫ (β_ X Y).hom = (β_ X Y).hom ▷ A ≫ actSecondRight r Y := by
  simp only [actSecondRight, actFirstRight, crossLeftwards, Category.assoc, Iso.symm_hom]
  rw [braiding_naturality_left, braiding_tensor_left_hom]
  simp

end Mixed

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject)

/-- The crossing of both strands over the second of two lines above the vertex. -/
abbrev upperPair : (Y.X ⊗ X.X) ⊗ D.T ⟶ D.T ⊗ (Y.X ⊗ X.X) :=
  crossPair (Y.sigma 0) (β_ X.X D.T).hom

/-- The crossing of both strands over the second of two lines below the vertex. -/
abbrev lowerPair : (Y.X ⊗ X.X) ⊗ D.T ⟶ D.T ⊗ (Y.X ⊗ X.X) :=
  crossPair (β_ D.T Y.X).inv (X.sigma 1)

/-- The crossing of both strands back over two lines. -/
abbrev upperBar : (D.T ⊗ D.T) ⊗ (Y.X ⊗ X.X) ⟶ (Y.X ⊗ X.X) ⊗ (D.T ⊗ D.T) :=
  (α_ D.T D.T (Y.X ⊗ X.X)).hom ≫ D.T ◁ crossPairBar (Y.sigmaBar 0) (β_ X.X D.T).inv ≫
      (α_ D.T (Y.X ⊗ X.X) D.T).inv ≫
    mixedPairBar X Y ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom

/-- Crossing a pair onto two sheets and back is a pair of contractions. -/
theorem crossPair_sigma_sigmaBar (X Y : D.CrossingObject) (i j : Fin 2) :
    crossPair (X.sigma i) (Y.sigma j) ≫ crossPairBar (X.sigmaBar i) (Y.sigmaBar j) =
      (α_ X.X Y.X D.T).hom ≫ X.X ◁ Y.below ≫ (α_ X.X Y.X D.T).inv ≫
        contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T := by
  simp only [crossPair, crossPairBar, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, X.sigma_sigmaBar i]
  have e : X.below ▷ Y.X ≫ (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.sigmaBar j =
      (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.sigmaBar j ≫
        contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft D.T) :=
    whiskerLeft_contraction X.bimodule.actRight (l := D.bimodule.actLeft)
      (l' := actFirstLeft Y.bimodule.actLeft D.T) (f := Y.sigmaBar j) (by
        have h := (Y.isCrossingBar_sigmaBar j).left
        simp only [actFirstLeft, Category.assoc] at h ⊢
        rw [← h, Iso.hom_inv_id_assoc])
  rw [reassoc_of% e, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Y.sigma_sigmaBar j, contraction_actFirstLeft]
  simp

/-- Crossing and crossing back on one line is a pair of contractions. -/
theorem mixedPairSwap_mixedPairBar :
    mixedPairSwap X Y ≫ mixedPairBar X Y =
      (α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.below ≫ (α_ Y.X X.X D.T).inv ≫
        contraction Y.bimodule.actRight X.bimodule.actLeft ▷ D.T :=
  crossPair_sigma_sigmaBar Y X 0 1

/-- The retraction of the crossings over two lines. -/
theorem dblCross_upperBar {Z : C} (f : Z ⟶ (Y.X ⊗ X.X) ⊗ (D.T ⊗ D.T)) (h₀ : f ≫
    (Y.X ⊗ X.X) ◁ (contraction (D.actAt 0) D.bimodule.actLeft) = f)
    (h₁ : f ≫ (α_ (Y.X ⊗ X.X) D.T D.T).inv ≫ (mixedPairSwap X Y ≫ mixedPairBar X Y) ▷ D.T ≫
        (α_ (Y.X ⊗ X.X) D.T D.T).hom = f) :
    f ≫ dblCross (mixedPairSwap X Y) (upperPair X Y) ≫ upperBar X Y = f := by
  let R := actFirstRight false Y.bimodule.actRight X.X
  have hB : upperPair X Y ≫ crossPairBar (Y.sigmaBar 0) (β_ X.X D.T).inv =
      contraction R D.bimodule.actLeft := by
    simp only [R, contraction_actFirstRight, upperPair, crossPair, crossPairBar, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, Y.sigma_sigmaBar 0]
    rfl
  have hK : mixedPairSwap X Y ▷ D.A ≫ actSecondRight R D.T =
      actSecondRight (D.actAt 0) (Y.X ⊗ X.X) ≫ mixedPairSwap X Y :=
    (crossPair_right_fst (Y.isCrossing_sigma 0).right (X.isCrossing_sigma 1).rightOther).symm
  have hnat : mixedPairSwap X Y ▷ D.T ≫ (α_ D.T (Y.X ⊗ X.X) D.T).hom ≫
      D.T ◁ contraction R D.bimodule.actLeft =
      contraction (actSecondRight (D.actAt 0) (Y.X ⊗ X.X)) D.bimodule.actLeft ≫
        mixedPairSwap X Y ▷ D.T ≫ (α_ D.T (Y.X ⊗ X.X) D.T).hom := by
    have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
      (l' := D.bimodule.actLeft) hK (by simp)
    simp only [tensorHom_id] at e
    rw [← reassoc_of% e, contraction_actSecondRight]
    simp
  calc
    _ = f ≫ (α_ (Y.X ⊗ X.X) D.T D.T).inv ≫ (mixedPairSwap X Y ▷ D.T ≫ (α_ D.T (Y.X ⊗ X.X) D.T).hom ≫
          D.T ◁ (upperPair X Y ≫ crossPairBar (Y.sigmaBar 0) (β_ X.X D.T).inv)) ≫
              (α_ D.T (Y.X ⊗ X.X) D.T).inv ≫
            mixedPairBar X Y ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom := by
      simp only [dblCross, upperBar]; monoidal
    _ = (f ≫ (Y.X ⊗ X.X) ◁ (contraction (D.actAt 0) D.bimodule.actLeft)) ≫
        (α_ (Y.X ⊗ X.X) D.T D.T).inv ≫
        (mixedPairSwap X Y ≫ mixedPairBar X Y) ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom := by
      rw [hB, hnat, contraction_actSecondRight]; monoidal
    _ = _ := by rw [h₀, h₁]

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A map after a middle object carries a right action. -/
theorem whiskerLeft_actSecondRight {A M N : C} (r : M ⊗ A ⟶ M) (r' : N ⊗ A ⟶ N) {f : M ⟶ N}
    (h : r ≫ f = f ▷ A ≫ r') (S : C) :
    actSecondRight r S ≫ S ◁ f = (S ◁ f) ▷ A ≫ actSecondRight r' S :=
  (actSecondRight_natural_snd h.symm S).symm

/-- The double crossing is linear for both sheets. -/
theorem doubleCrossing_actAt (i : Fin 2) :
    doubleCrossing X Y ▷ D.A ≫ actSecondRight (D.actAt i) (Y.X ⊗ X.X) =
      actSecondRight (D.actAt i) (X.X ⊗ Y.X) ≫ doubleCrossing X Y := by
  have hX := (X.isCrossing_sigma 1)
  have hY := (Y.isCrossing_sigma 0)
  have hX' := (X.isCrossingBar_sigmaBar 1)
  have hY' := (Y.isCrossingBar_sigmaBar 0)
  have hXo : actSecondRight (D.actAt 0) X.X ≫ X.sigma 1 =
      X.sigma 1 ▷ D.A ≫ actFirstRight false (D.actAt 0) X.X := hX.rightOther
  have hYo : actSecondRight (D.actAt 1) Y.X ≫ Y.sigma 0 =
      Y.sigma 0 ▷ D.A ≫ actFirstRight true (D.actAt 1) Y.X := hY.rightOther
  have hXo' : actFirstRight false (D.actAt 0) X.X ≫ X.sigmaBar 1 =
      X.sigmaBar 1 ▷ D.A ≫ actSecondRight (D.actAt 0) X.X := hX'.rightOther
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [doubleCrossing, mixedPair, mixedPairBar, comp_whiskerRight, Category.assoc]
    rw [← crossPairBar_right_fst hY'.right hXo',
      reassoc_of% crossPair_right hY.right,
      reassoc_of% whiskerLeft_actSecondRight _ _
        (actSecondRight_braiding Y.bimodule.actRight) D.T]
  · simp only [doubleCrossing, mixedPair, mixedPairBar, comp_whiskerRight, Category.assoc]
    rw [← crossPairBar_right hX'.right,
      reassoc_of% crossPair_right_fst hX.right hYo,
      reassoc_of% whiskerLeft_actSecondRight _ _
        (actFirstRight_braiding X.bimodule.actRight) D.T]

/-- The double crossing passes the weights of the sheets. -/
theorem doubleCrossing_sheetWeight (i : Fin 2) :
    (X.X ⊗ Y.X) ◁ (D.sheetWeight i).hom ≫ doubleCrossing X Y =
      doubleCrossing X Y ≫ (Y.X ⊗ X.X) ◁ (D.sheetWeight i).hom := by
  have h := actRightBy_naturality (doubleCrossing_actAt X Y i) D.psi.hom
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h

/-- The double crossing passes the vertex. -/
theorem doubleCrossing_vertex :
    doubleCrossing X Y ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫ (Y.X ⊗ X.X) ◁ D.vertex =
      (α_ (X.X ⊗ Y.X) D.T D.T).hom ≫ (X.X ⊗ Y.X) ◁ D.vertex ≫ (α_ (X.X ⊗ Y.X) D.T D.T).inv ≫
          doubleCrossing X Y ▷ D.T ≫
        (α_ (Y.X ⊗ X.X) D.T D.T).hom := by
  have hc : contraction (D.actAt 0) D.bimodule.actLeft ≫
      contraction (D.actAt 0) D.bimodule.actLeft =
      contraction (D.actAt 0) D.bimodule.actLeft :=
    contraction_comp D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
      (D.contraction_actAt_balanced 0 D.bimodule.mul_actLeft)
  have hR : doubleCrossing X Y ≫ mixedPairSwap X Y ≫ mixedPairBar X Y = doubleCrossing X Y := by
    rw [← Category.assoc, doubleCrossing_mixedPairSwap, doubleCrossing, Category.assoc]
  let f₁ := doubleCrossing X Y ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫ (Y.X ⊗ X.X) ◁ D.vertex
  let f₂ := (α_ (X.X ⊗ Y.X) D.T D.T).hom ≫ (X.X ⊗ Y.X) ◁ D.vertex ≫
      (α_ (X.X ⊗ Y.X) D.T D.T).inv ≫ doubleCrossing X Y ▷ D.T ≫
    (α_ (Y.X ⊗ X.X) D.T D.T).hom
  let K := mixedPairSwap X Y
  let P := mixedPair X Y
  have hW : dblCross K (lowerPair X Y) ≫ D.vertex ▷ (Y.X ⊗ X.X) =
      (Y.X ⊗ X.X) ◁ D.vertex ≫ dblCross K (upperPair X Y) :=
    dblCross_crossPair_slide (Y.sigma_dblCross_fst) (X.sigma_dblCross_third)
  have hW' : dblCross P (crossPair (X.sigma 1) (β_ D.T Y.X).inv) ≫ D.vertex ▷ (X.X ⊗ Y.X) =
      (X.X ⊗ Y.X) ◁ D.vertex ≫ dblCross P (crossPair (β_ X.X D.T).hom (Y.sigma 0)) :=
    dblCross_crossPair_slide (X.sigma_dblCross_third) (Y.sigma_dblCross_fst)
  have e₁ : f₁ ≫ dblCross K (upperPair X Y) =
      (α_ (X.X ⊗ Y.X) D.T D.T).hom ≫ dblCross P (crossPair (X.sigma 1) (β_ D.T Y.X).inv) ≫
        D.vertex ▷ (X.X ⊗ Y.X) ≫ (D.T ⊗ D.T) ◁ (β_ X.X Y.X).hom := by
    simp only [f₁, Category.assoc]
    rw [← hW, reassoc_of% doubleCrossing_dblCross X Y (lowerPair X Y)
      (crossPair (X.sigma 1) (β_ D.T Y.X).inv) (crossPair_braiding_under _), ← whisker_exchange]
  have e₂ : f₂ ≫ dblCross K (upperPair X Y) =
      (α_ (X.X ⊗ Y.X) D.T D.T).hom ≫ dblCross P (crossPair (X.sigma 1) (β_ D.T Y.X).inv) ≫
        D.vertex ▷ (X.X ⊗ Y.X) ≫ (D.T ⊗ D.T) ◁ (β_ X.X Y.X).hom := by
    simp only [f₂, Category.assoc]
    rw [doubleCrossing_dblCross X Y (upperPair X Y) (crossPair (β_ X.X D.T).hom (Y.sigma 0))
        (crossPair_braiding_over _),
      Iso.inv_hom_id_assoc, reassoc_of% hW']
  have hV₀ : (Y.X ⊗ X.X) ◁ D.vertex ≫
      (Y.X ⊗ X.X) ◁ (contraction (D.actAt 0) D.bimodule.actLeft) = (Y.X ⊗ X.X) ◁ D.vertex := by
    rw [← MonoidalCategory.whiskerLeft_comp, D.vertex_contraction]
  have a₁ : f₁ ≫ (Y.X ⊗ X.X) ◁ (contraction (D.actAt 0) D.bimodule.actLeft) = f₁ := by
    simp only [f₁, Category.assoc, hV₀]
  have hc₂ : doubleCrossing X Y ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫
      (Y.X ⊗ X.X) ◁ (contraction (D.actAt 0) D.bimodule.actLeft) =
      (α_ (X.X ⊗ Y.X) D.T D.T).hom ≫
          (X.X ⊗ Y.X) ◁ (contraction (D.actAt 0) D.bimodule.actLeft) ≫
          (α_ (X.X ⊗ Y.X) D.T D.T).inv ≫ doubleCrossing X Y ▷ D.T ≫
          (α_ (Y.X ⊗ X.X) D.T D.T).hom := by
    have hs : doubleCrossing X Y ▷ D.A ≫ actSecondRight (D.actAt 0) (Y.X ⊗ X.X) =
        actSecondRight (D.actAt 0) (X.X ⊗ Y.X) ≫ doubleCrossing X Y := doubleCrossing_actAt X Y 0
    have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
      (l' := D.bimodule.actLeft) hs (by simp)
    simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
    rw [← cancel_mono (α_ (Y.X ⊗ X.X) D.T D.T).inv]
    simpa using e
  have a₂ : f₂ ≫ (Y.X ⊗ X.X) ◁ (contraction (D.actAt 0) D.bimodule.actLeft) = f₂ := by
    simp only [f₂, Category.assoc]
    rw [hc₂, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      D.vertex_contraction]
  have b₁ : f₁ ≫ (α_ (Y.X ⊗ X.X) D.T D.T).inv ≫ (mixedPairSwap X Y ≫ mixedPairBar X Y) ▷ D.T ≫
      (α_ (Y.X ⊗ X.X) D.T D.T).hom = f₁ := by
    have hV : X.below ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertex =
        (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertex ≫ (α_ X.X D.T D.T).inv ≫ X.below ▷ D.T ≫
          (α_ X.X D.T D.T).hom := by
      have e := whiskerLeft_contraction X.bimodule.actRight (l := D.bimodule.actLeft)
        (l' := actFirstLeft D.bimodule.actLeft D.T) (f := D.vertex) (by
          have h := vertex_left (D := D)
          simp only [actFirstLeft, Category.assoc] at h ⊢
          rw [← h, Iso.hom_inv_id_assoc])
      rw [e, contraction_actFirstLeft]
    have hcomm : (mixedPairSwap X Y ≫ mixedPairBar X Y) ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫
        (Y.X ⊗ X.X) ◁ D.vertex =
        (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫ (Y.X ⊗ X.X) ◁ D.vertex ≫ (α_ (Y.X ⊗ X.X) D.T D.T).inv ≫
          (mixedPairSwap X Y ≫ mixedPairBar X Y) ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom := by
      rw [mixedPairSwap_mixedPairBar]
      generalize contraction Y.bimodule.actRight X.bimodule.actLeft = E
      calc
        _ = 𝟙 _ ⊗≫ Y.X ◁ (X.below ▷ D.T) ⊗≫ (E ▷ (D.T ⊗ D.T) ≫
            (Y.X ⊗ X.X) ◁ D.vertex) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ Y.X ◁ (X.below ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertex) ⊗≫
            E ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
        _ = _ := by rw [hV]; monoidal
    simp only [f₁, Category.assoc]
    rw [← hcomm, ← comp_whiskerRight_assoc, hR]
  have b₂ : f₂ ≫ (α_ (Y.X ⊗ X.X) D.T D.T).inv ≫ (mixedPairSwap X Y ≫ mixedPairBar X Y) ▷ D.T ≫
      (α_ (Y.X ⊗ X.X) D.T D.T).hom = f₂ := by
    simp only [f₂, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hR]
  have h := congrArg (· ≫ upperBar X Y) (e₁.trans e₂.symm)
  simp only [Category.assoc] at h
  rwa [dblCross_upperBar X Y f₁ a₁ b₁, dblCross_upperBar X Y f₂ a₂ b₂] at h

/-- The double crossing is the contraction with its average beside `T`. -/
theorem contraction_average_doubleCrossing :
    contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft ≫
        D.average (doubleCrossing X Y) ▷ D.T = doubleCrossing X Y :=
  D.contraction_average _ (doubleCrossing_isBalanced X Y) (doubleCrossing_sheetWeight X Y)
    (doubleCrossing_vertex X Y)

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT
