/-
Discs whose labels have different ranks.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.DefectTQFT.FRS.FlatSheets
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Discs over vector spaces with labels of different ranks

For the trivial algebra in finite-dimensional vector spaces: the disc with two boundary
insertions, zero fields and modules of ranks `1` and `2`, and the disc without insertions.

## Main definitions

* `DefectTQFT.FRS.rankSheet n`: the disc with two insertions of objects of rank `n`.
* `DefectTQFT.FRS.rankDisc`: the disc without insertions.
-/

open CategoryTheory MonoidalCategory MonObj Module

noncomputable section

namespace DefectTQFT.FRS

/-- The standard space of dimension `n`. -/
abbrev rankObj (n : ℕ) : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin n → ℚ)

/-- The standard space of dimension `n` as a module of the trivial algebra. -/
def rankModule (n : ℕ) :
    letI := FrobeniusObj.instTensorUnit (C := FGModuleCat ℚ)
    Mod (FGModuleCat ℚ) (𝟙_ (FGModuleCat ℚ)) :=
  letI := FrobeniusObj.instTensorUnit (C := FGModuleCat ℚ)
  { X := rankObj n
    mod :=
      { smul := (λ_ _).hom
        one_smul := by simp
        mul_smul := by
          show (λ_ (𝟙_ (FGModuleCat ℚ))).hom ▷ rankObj n ≫ (λ_ (rankObj n)).hom =
            (α_ _ _ _).hom ≫ 𝟙_ _ ◁ (λ_ (rankObj n)).hom ≫ (λ_ (rankObj n)).hom
          monoidal } }

/-- The disc with two insertions of objects of rank `n` and zero fields, between modules of rank
`1` after the upper and rank `2` after the lower insertion. -/
def rankSheet (n : ℕ) :
    letI := FrobeniusObj.instTensorUnit (C := FGModuleCat ℚ)
    WorldSheet ℚ (𝟙_ (FGModuleCat ℚ)) :=
  letI := FrobeniusObj.instTensorUnit (C := FGModuleCat ℚ)
  FlatDisc.discPair (fun b => if b then rankModule 1 else rankModule 2) (c := fun _ => rankObj n)
    (fun _ => 0) (fun _ => Submodule.zero_mem _)

/-- The disc without insertions, labelled by the module of rank `1`. -/
def rankDisc :
    letI := FrobeniusObj.instTensorUnit (C := FGModuleCat ℚ)
    WorldSheet ℚ (𝟙_ (FGModuleCat ℚ)) :=
  letI := FrobeniusObj.instTensorUnit (C := FGModuleCat ℚ)
  { carrier := BordismB.planarDisc.carrier
    orientation := BordismB.planarDisc.orientation
    Bulk := Empty
    bulkPt := Empty.elim
    bulkPt_interior := fun b => b.elim
    bulkPt_injective := fun b => b.elim
    bulkVec := fun b => b.elim
    bulkVec_ne_zero := fun b => b.elim
    bulkLeft := Empty.elim
    bulkRight := Empty.elim
    bulkField := fun b => b.elim
    bulkField_mem := fun b => b.elim
    Bdry := Empty
    bdryPt := Empty.elim
    bdryPt_boundary := fun b => b.elim
    bdryPt_injective := fun b => b.elim
    bdryVec := fun b => b.elim
    bdryVec_ne_zero := fun b => b.elim
    bdryVec_tangent := fun b => b.elim
    bdryColour := Empty.elim
    bdrySource := Empty.elim
    bdryTarget := Empty.elim
    bdryField := fun b => b.elim
    bdryField_mem := fun b => b.elim
    segmentLabel := fun _ => rankModule 1
    isLocallyConstant_segmentLabel := IsLocallyConstant.const _
    segmentLabel_near := fun b => b.elim }

theorem finrank_rankObj (n : ℕ) : finrank ℚ (rankObj n) = n :=
  finrank_fin_fun ℚ

theorem finrank_unit : finrank ℚ (𝟙_ (FGModuleCat ℚ) : FGModuleCat ℚ) = 1 :=
  finrank_self ℚ

theorem finrank_tensor (U V : FGModuleCat ℚ) :
    finrank ℚ (U ⊗ V : FGModuleCat ℚ) = finrank ℚ U * finrank ℚ V :=
  finrank_tensorProduct

end DefectTQFT.FRS

end
