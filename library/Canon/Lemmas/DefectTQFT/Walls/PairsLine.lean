/-
A line between the wall of the field and the wall of the pairs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction
import Canon.Lemmas.DefectTQFT.Walls.SumLabels
import Canon.Lemmas.DefectTQFT.Walls.UnitPhase
import Canon.Lemmas.TensorCat.VecFusion

/-!
# A line between the wall of the field and the wall of the pairs

In rational vector spaces with the trivial twist:

* `DefectTQFT.SumLabels.unitLabel`: the field over two copies of itself.
* `DefectTQFT.SumLabels.pairsLine`: the pairs as a line from this wall to that of the pairs.
* `DefectTQFT.SumLabels.keepsDim`: whether a linear map has source and target of one dimension.
-/

noncomputable section

namespace DefectTQFT.SumLabels

open CategoryTheory Limits MonoidalCategory MonObj TensorCat AlgebraOverModels DomainWallModels

attribute [local instance] FrobeniusObj.instTensorUnit pairsFrobenius vecTwistPivotal

/-- The field labels a wall between two phases of the field. -/
def unitLabel : WallLabel (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ)) where
  algebra := UnitBimoduleWalls.over (𝟙_ _)
  isDeltaSeparableSymmetric := Walls.unit_isDeltaSeparableSymmetric isRibbon_refl_of_symmetric

/-- An algebra as a module over the unit and itself. -/
def unitBimod {C : Type*} [Category* C] [MonoidalCategory C] (G : C) [MonObj G] :
    Bimod (.mk (𝟙_ C)) (.mk G) where
  X := G
  actLeft := (λ_ G).hom
  actRight := μ[G]
  one_actLeft := by simp [MonObj.one_def]
  left_assoc := by simp [MonObj.mul_def]
  actRight_one := MonObj.mul_one G
  right_assoc := MonObj.mul_assoc_flip G
  middle_assoc := by simp

/-- The pairs as a line between the wall of the field and the wall of the pairs. -/
def pairsLine : Bimod (.mk unitLabel.algebra.obj) (.mk unitPairsLabel.algebra.obj) :=
  unitBimod pairsObj

/-- The number `1` if source and target of a linear map have the same dimension, else `0`. -/
def keepsDim (a : Arrow (FGModuleCat.{0} ℚ)) : ZMod 2 :=
  if Module.finrank ℚ a.left = Module.finrank ℚ a.right then 1 else 0

/-- Isomorphic maps have the same number. -/
theorem keepsDim_congr (a b : Arrow (FGModuleCat.{0} ℚ)) (h : Nonempty (a ≅ b)) :
    keepsDim a = keepsDim b := by
  obtain ⟨e⟩ := h
  have h1 := (FGModuleCat.isoToLinearEquiv (Arrow.leftFunc.mapIso e)).finrank_eq
  have h2 := (FGModuleCat.isoToLinearEquiv (Arrow.rightFunc.mapIso e)).finrank_eq
  exact if_congr (by rw [show Module.finrank ℚ a.left = Module.finrank ℚ b.left from h1,
    show Module.finrank ℚ a.right = Module.finrank ℚ b.right from h2]) rfl rfl

/-- The actions of the two walls on the line of the pairs: that of the field keeps the dimension,
that of the pairs does not. -/
theorem keepsDim_pairsLine :
    keepsDim (Arrow.mk (coLeft (A := unitLabel.algebra.obj) pairsLine.actLeft)) = 1 ∧
    keepsDim (Arrow.mk pairsLine.actLeft) = 1 ∧
    keepsDim (Arrow.mk pairsLine.actRight) = 0 := by
  have h (X Y : FGModuleCat.{0} ℚ) : Module.finrank ℚ (X ⊗ Y : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ X * Module.finrank ℚ Y := Module.finrank_tensorProduct ..
  have h1 : Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ) = 1 :=
    Module.finrank_self ℚ
  have h2 : Module.finrank ℚ pairsObj = 2 := Module.finrank_fin_fun ℚ
  refine ⟨if_pos ?_, if_pos ?_, if_neg ?_⟩
  · change Module.finrank ℚ pairsObj = Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ) ⊗ pairsObj :
      FGModuleCat.{0} ℚ)
    rw [h, h1, _root_.one_mul]
  · change Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ) ⊗ pairsObj : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ pairsObj
    rw [h, h1, _root_.one_mul]
  · change ¬ Module.finrank ℚ (pairsObj ⊗ pairsObj : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ pairsObj
    rw [h, h2]
    norm_num

end DefectTQFT.SumLabels

end
