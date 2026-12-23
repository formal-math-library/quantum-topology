/-
Labels of domain walls for the tests of sums.
-/
import Canon.DefectTQFT.Walls.WallBicategory
import Canon.Lemmas.DefectTQFT.Walls.CharacterLabels
import Canon.Lemmas.Frobenius.HandleTwisted
import Canon.Lemmas.TensorCat.UnitBimoduleWalls

/-!
# Labels that are sums and labels that are not

In rational vector spaces with the trivial twist:

* `DefectTQFT.SumLabels.coordinateLabel i`: the field over the pairs and itself through the
  coordinate `i`.
* `DefectTQFT.SumLabels.pairsLabel`: the pairs over themselves and the field.
* `DefectTQFT.SumLabels.unitPairsLabel`, `DefectTQFT.SumLabels.matricesLabel`: the pairs, and the
  matrices with twice the trace, over two copies of the field.
* `DefectTQFT.SumLabels.zeroLabel`: the zero algebra.
* `DefectTQFT.SumLabels.coordinatesIsLimit`: the pairs are the product of their coordinates.
-/

noncomputable section

universe v u

namespace DefectTQFT.SumLabels

open CategoryTheory Limits MonoidalCategory MonObj ComonObj Frobenius TensorCat AlgebraOverModels
  DomainWallModels

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A commutative Frobenius algebra over itself and the unit. -/
def leftOver (A : C) [FrobeniusObj A] [IsCommMonObj A] : FrobeniusAlgebraOver A (𝟙_ C) where
  obj := A
  frobenius := inferInstance
  bimodule := leftSelf A
  actLeft_mul := by simp [leftSelf, MonObj.mul_assoc]
  actLeft_mul_braiding := by
    change μ[A] ▷ A ≫ μ[A] = _
    simp only [leftSelf, ← MonObj.mul_assoc]
    rw [← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]
  actRight_mul := by simp [leftSelf]
  actRight_mul_braiding := by simp [leftSelf, braiding_inv_tensorUnit_right]

end General

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The pivotal structure of rational vector spaces with the trivial twist. -/
local instance : PivotalCategoryB (FGModuleCat.{0} ℚ) := vecTwistPivotal

/-- The pairs with counit one on each coordinate. -/
local instance pairsFrobenius : FrobeniusObj pairsObj :=
  SymmetricFrobeniusModels.pairs

/-- The pairs are commutative. -/
local instance pairsComm : IsCommMonObj pairsObj where
  mul_comm := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    exact mul_comm (G := Fin 2 → ℚ) b a

/-- The coordinate `i`, as multiplicative for the Frobenius structure. -/
instance coordinate_isMonHom (i : Fin 2) : IsMonHom (coordinate i) :=
  AlgebraOverModels.coordinate_isMonHom i

/-- The field labels a wall between the phases of the pairs and of the field through each
coordinate. -/
def coordinateLabel (i : Fin 2) : WallLabel pairsObj (𝟙_ (FGModuleCat.{0} ℚ)) where
  algebra := CharacterLabels.over (coordinate i)
  isDeltaSeparableSymmetric := CharacterLabels.isDeltaSeparableSymmetric_over _

/-- The pairs are Δ-separable symmetric. -/
theorem pairs_isDeltaSeparableSymmetric : IsDeltaSeparableSymmetric pairsObj :=
  (CharacterLabels.isDeltaSeparableSymmetric_iff
    isRibbon_refl_of_symmetric _).2
    SymmetricFrobeniusModels.pairs_comul_mul_symmetric

/-- The pairs label a wall between their phase and that of the field. -/
def pairsLabel : WallLabel pairsObj (𝟙_ (FGModuleCat.{0} ℚ)) where
  algebra := leftOver pairsObj
  isDeltaSeparableSymmetric := pairs_isDeltaSeparableSymmetric

/-- The pairs label a wall between two phases of the field. -/
def unitPairsLabel : WallLabel (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ)) where
  algebra := UnitBimoduleWalls.over pairsObj
  isDeltaSeparableSymmetric := pairs_isDeltaSeparableSymmetric

/-- The zero space with its only Frobenius structure. -/
@[instance_reducible]
def zeroFrobenius : FrobeniusObj zeroSpace :=
  FGModuleCat.weightedFrobenius ℚ fun _ : Fin 0 => (1 : ℚˣ)

attribute [local instance] zeroFrobenius

/-- The zero algebra over the pairs and the field. -/
def zeroLabel : WallLabel pairsObj (𝟙_ (FGModuleCat.{0} ℚ)) where
  algebra :=
    { obj := zeroSpace
      frobenius := zeroFrobenius
      bimodule :=
        { actLeft := 0
          actRight := 0
          one_actLeft := isZero_zeroSpace.eq_of_tgt _ _
          mul_actLeft := isZero_zeroSpace.eq_of_tgt _ _
          actRight_one := isZero_zeroSpace.eq_of_tgt _ _
          actRight_mul := isZero_zeroSpace.eq_of_tgt _ _
          actLeft_actRight := isZero_zeroSpace.eq_of_tgt _ _ }
      actLeft_mul := isZero_zeroSpace.eq_of_tgt _ _
      actLeft_mul_braiding := isZero_zeroSpace.eq_of_tgt _ _
      actRight_mul := isZero_zeroSpace.eq_of_tgt _ _
      actRight_mul_braiding := isZero_zeroSpace.eq_of_tgt _ _ }
  isDeltaSeparableSymmetric :=
    ⟨isZero_zeroSpace.eq_of_src _ _, isZero_zeroSpace.eq_of_src _ _⟩

/-- Twice the identity matrix. -/
def two : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := (2 : ℚ) • 1
  inv := (1 / 2 : ℚ) • 1
  val_inv := by simp [smul_smul]
  inv_val := by simp [smul_smul]

/-- The matrices with twice the trace as counit. -/
@[instance_reducible]
def doubledTrace : FrobeniusObj matricesObj :=
  letI := twistedMatrixCoalgebra ℚ (Fin 2) two
  haveI : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  FGModuleCat.frobeniusObj ℚ (Matrix (Fin 2) (Fin 2) ℚ)

attribute [local instance] doubledTrace

/-- The matrices with twice the trace are Δ-separable symmetric. -/
theorem matrices_isDeltaSeparableSymmetric : IsDeltaSeparableSymmetric matricesObj := by
  let _ := twistedMatrixCoalgebra ℚ (Fin 2) two
  have : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine (CharacterLabels.isDeltaSeparableSymmetric_iff
    isRibbon_refl_of_symmetric _).2
    ⟨(SymmetricFrobeniusModels.comul_mul_iff _).2 ?_,
      (SymmetricFrobeniusModels.symmetric_iff _).2 fun a b => ?_⟩
  · rw [mul'_comul_one_twistedMatrix]
    simp [two]
  · change Matrix.trace (a * b * (two : Matrix (Fin 2) (Fin 2) ℚ)) =
      Matrix.trace (b * a * (two : Matrix (Fin 2) (Fin 2) ℚ))
    simp [two, Matrix.trace_mul_comm a b]

/-- The matrices label a wall between two phases of the field. -/
def matricesLabel : WallLabel (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ)) where
  algebra := UnitBimoduleWalls.over matricesObj
  isDeltaSeparableSymmetric := matrices_isDeltaSeparableSymmetric

/-- The pairs are the product of their coordinates. -/
def coordinatesIsLimit : IsLimit (BinaryFan.mk (coordinate 0) (coordinate 1)) :=
  BinaryFan.isLimitMk
    (fun s => FGModuleCat.ofHom (LinearMap.pi ![s.fst.hom.hom, s.snd.hom.hom]))
    (fun s => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => rfl)))
    (fun s => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => rfl)))
    (fun s m h₁ h₂ => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun j => by
        fin_cases j
        · exact congrArg (fun f => f.hom.hom x) h₁
        · exact congrArg (fun f => f.hom.hom x) h₂)))

/-- A coordinate respects multiplication by the pairs. -/
theorem coordinate_comp_mul (i : Fin 2) :
    μ[pairsObj] ≫ coordinate i =
      pairsObj ◁ coordinate i ≫ coordinate i ▷ 𝟙_ _ ≫ (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom := by
  rw [IsMonHom.mul_hom, MonObj.mul_def, tensorHom_def', Category.assoc]

/-- A coordinate respects the action of the field. -/
theorem coordinate_comp_rightUnitor (i : Fin 2) :
    (ρ_ pairsObj).hom ≫ coordinate i =
      coordinate i ▷ 𝟙_ _ ≫ (ρ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom :=
  (rightUnitor_naturality _).symm

end DefectTQFT.SumLabels

end
