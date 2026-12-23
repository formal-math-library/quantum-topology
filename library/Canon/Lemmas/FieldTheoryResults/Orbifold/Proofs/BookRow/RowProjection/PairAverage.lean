/-
Averages beside an object of `C_A`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SpareClosure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SlotCrossings

/-!
# Averages beside an object of `C_A`

A morphism of `C` beside an object of `C_A`, cut down to their product, averages to the product
of the object with the average of the morphism.

## Main results

* `FieldTheoryResults.Orbifold.averageMap_whiskerLeft`: a morphism on the right of an object.
* `FieldTheoryResults.Orbifold.averageMap_whiskerRight`: a morphism on the left of an object.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  [IsIdempotentComplete C] (X Y : D.CrossingObject)

/-- The inclusion of a product absorbs the contraction of its factors. -/
theorem pairIncl_comp_contraction :
    pairIncl X Y ≫ contraction X.bimodule.actRight Y.bimodule.actLeft = pairIncl X Y := by
  rw [← pairProj_incl, pairIncl_proj_assoc]

/-- The projection onto a product absorbs the contraction of its factors. -/
theorem contraction_comp_pairProj :
    contraction X.bimodule.actRight Y.bimodule.actLeft ≫ pairProj X Y = pairProj X Y := by
  rw [← pairProj_incl, Category.assoc, pairIncl_proj, Category.comp_id]

/-- A loop round a morphism on the right of a product passes the left factor. -/
theorem lineLoop_pair_left (i : Fin 2) (f : Y.X ⟶ Y.X) :
    lineLoop i (pairIncl X Y ≫ X.X ◁ f ≫ pairProj X Y) =
      pairIncl X Y ≫ X.X ◁ lineLoop i f ≫ pairProj X Y := by
  refine (comp_loop_comp i (pairIncl_sigma X Y i) (pairProj_sigmaBar X Y i).symm _).symm.trans ?_
  have h := loop_crossPair_left (θ := θ) (isPartCrossing_sigma X i) D.bubbleWeight (Y.sigma i)
    (isPartCrossing_sigma Y i).crossingBar.left f
  unfold pairSigma pairSigmaBar
  rw [h, id_whiskerRight, Category.id_comp, Category.assoc, contraction_comp_pairProj]
  rfl

/-- A loop round a morphism on the left of a product passes the right factor. -/
theorem lineLoop_pair_right (i : Fin 2) (f : X.X ⟶ X.X) :
    lineLoop i (pairIncl X Y ≫ f ▷ Y.X ≫ pairProj X Y) =
      pairIncl X Y ≫ lineLoop i f ▷ Y.X ≫ pairProj X Y := by
  refine (comp_loop_comp i (pairIncl_sigma X Y i) (pairProj_sigmaBar X Y i).symm _).symm.trans ?_
  have h := (isPartCrossing_sigma X i).loop_pair_right (Y.isCrossing_sigma i) (sigma_bend Y i)
    (E := f) (L := lineLoop i f) (Category.id_comp _).symm
  unfold pairSigma pairSigmaBar
  rw [h]
  simp [glue, reassoc_of% pairIncl_comp_contraction]

/-- Making linear on the right on the left of a product is nothing there. -/
theorem averageActRight_pair_right (f : X.X ⟶ X.X) :
    averageActRight (pairIncl X Y ≫ f ▷ Y.X ≫ pairProj X Y) =
      pairIncl X Y ≫ averageActRight f ▷ Y.X ≫ pairProj X Y := by
  have lin : (pairIncl X Y ≫ f ▷ Y.X ≫ pairProj X Y) ▷ D.A ≫
      (pairObject X Y).bimodule.actRight =
      (pairObject X Y).bimodule.actRight ≫ pairIncl X Y ≫ f ▷ Y.X ≫ pairProj X Y := by
    have e : pairIncl X Y ▷ D.A ≫ actSecondRight Y.bimodule.actRight X.X =
        (pairObject X Y).bimodule.actRight ≫ pairIncl X Y := tensorOverIncl_right ..
    have n : f ▷ Y.X ▷ D.A ≫ actSecondRight Y.bimodule.actRight X.X =
        actSecondRight Y.bimodule.actRight X.X ≫ f ▷ Y.X := by
      simp only [actSecondRight, Category.assoc]
      rw [whisker_exchange]; simp
    simp only [comp_whiskerRight, Category.assoc]
    rw [pairProj_right, reassoc_of% n, reassoc_of% e]
  rw [averageActRight_eq_self lin]
  have bal : averageActRight f ▷ Y.X ≫ pairProj X Y =
      contraction X.bimodule.actRight Y.bimodule.actLeft ≫ f ▷ Y.X ≫ pairProj X Y := by
    have b := pairProj_isBalanced X Y
    unfold IsBalancedPairing at b
    rw [contraction_eq]
    simp only [averageActRight, comp_whiskerRight, Category.assoc]
    rw [b]
    simp only [associator_naturality_left_assoc]
    rw [← whisker_exchange_assoc]
  rw [bal, reassoc_of% pairIncl_comp_contraction]

/-- Making linear on the right on the right of a product. -/
theorem averageActRight_pair_left (f : Y.X ⟶ Y.X) :
    averageActRight (pairIncl X Y ≫ X.X ◁ f ≫ pairProj X Y) =
      pairIncl X Y ≫ X.X ◁ averageActRight f ≫ pairProj X Y := by
  have e : pairIncl X Y ▷ D.A ≫ actSecondRight Y.bimodule.actRight X.X =
      (pairObject X Y).bimodule.actRight ≫ pairIncl X Y := tensorOverIncl_right ..
  simp only [averageActRight, comp_whiskerRight, Category.assoc, pairProj_right]
  rw [← comp_whiskerRight_assoc ((pairObject X Y).bimodule.actRight), ← e]
  simp only [actSecondRight, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]
  monoidal

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

attribute [local instance] CrossingObject.monoidalCategory

/-- **The average of a morphism on the right of an object of `C_A`.** -/
theorem averageMap_whiskerLeft (f : Y.X ⟶ Y.X) :
    averageMap (pairIncl X Y ≫ X.X ◁ f ≫ pairProj X Y) = X ◁ averageMap f := by
  refine Subtype.ext ?_
  rw [← smul_averageActRight_lineLoop_lineLoop, lineLoop_pair_left, lineLoop_pair_left,
    averageActRight_pair_left]
  refine Eq.trans ?_ (pairIncl_proj_assoc X Y _)
  rw [pairProj_whiskerLeft, ← smul_averageActRight_lineLoop_lineLoop,
    MonoidalLinear.whiskerLeft_smul]
  simp

/-- **The average of a morphism on the left of an object of `C_A`.** -/
theorem averageMap_whiskerRight (f : X.X ⟶ X.X) :
    averageMap (pairIncl X Y ≫ f ▷ Y.X ≫ pairProj X Y) = averageMap f ▷ Y := by
  refine Subtype.ext ?_
  rw [← smul_averageActRight_lineLoop_lineLoop, lineLoop_pair_right, lineLoop_pair_right,
    averageActRight_pair_right]
  refine Eq.trans ?_ (pairIncl_proj_assoc X Y _)
  rw [pairProj_whiskerRight, ← smul_averageActRight_lineLoop_lineLoop,
    MonoidalLinear.smul_whiskerRight]
  simp

end FieldTheoryResults.Orbifold

end
