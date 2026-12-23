import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.Grid
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionCode

/-!
# Codes of the cells of `RigidBrTens`

A tensor category is cp-rigid exactly when its code is, a bimodule category has enough compact
projectives exactly when its code has, and the plane of a braided tensor category is cp-rigid
exactly when the category is an object of `RigidBrTens`.

## Main results

* `BraidedDualizability.BrTensModel.Cut.isCpRigid_code_iff`,
  `Cut.hasEnoughCompactProjectives_code_iff`.
* `BraidedDualizability.BrTensModel.isCpRigid_objPlane_iff`,
  `CentredCollage.isCpRigid_toPlane_iff`.
-/

universe u

open CategoryTheory Limits MonoidalCategory PrTensor PrTensorLemmas

namespace BraidedDualizability.BrTensModel

open TensModel Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k]

namespace Cut

section Code

variable (S : Canon.TensorCat.{u, u, u + 1} k)

/-- A tensor category of the other part of the library is one of this library. -/
theorem isPrTensor_carrier : IsPrTensor k S.carrier where
  locallyPresentable := S.isLocallyPresentable
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  preservesColimits_tensorLeft := S.preservesColimits_tensorLeft
  preservesColimits_tensorRight := S.preservesColimits_tensorRight

/-- The code of a tensor category is a tensor category. -/
theorem isPrTensor_code : IsPrTensor k (TensorCat.code S).Obj where
  locallyPresentable := inferInstance
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  preservesColimits_tensorLeft := inferInstance
  preservesColimits_tensorRight := inferInstance

/-- The code of a tensor category is cp-rigid exactly when the category is. -/
theorem isCpRigid_code_iff : IsCpRigid k (TensorCat.code S).Obj ↔ IsCpRigid k S.carrier := by
  have := (TensorCat.isCocontinuousLinear_encode S).additive
  have := (TensorCat.isCocontinuousLinear_encode S).linear
  have : (TensorCat.encode S).IsEquivalence :=
    inferInstanceAs (TensorCat.codeEquivalence S).inverse.IsEquivalence
  have := isPrTensor_carrier S
  have := isPrTensor_code S
  exact ⟨isCpRigid_of_functor (TensorCat.decode S), isCpRigid_of_functor (TensorCat.encode S)⟩

/-- The code of a bimodule category has enough compact projectives exactly when the category
has. -/
theorem hasEnoughCompactProjectives_code_iff {S T : Canon.TensorCat.{u, u, u + 1} k}
    (M : Canon.TensorCatBimodule S T) :
    HasEnoughCompactProjectives k (TensorCatBimodule.code M).Obj ↔
      HasEnoughCompactProjectives k M.carrier :=
  ⟨hasEnoughCompactProjectives_of_isEquivalence k (TensorCatBimodule.codeEquivalence M).functor,
    hasEnoughCompactProjectives_of_isEquivalence k
      (TensorCatBimodule.codeEquivalence M).symm.functor⟩

end Code

section Point

attribute [local instance] Collage.monoidal Collage.monoidalPreadditive Collage.monoidalLinear

variable (A : PrCode k) [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- The points of the collage of a monoidal code are cp-rigid exactly when the code is. -/
theorem cpRigidAt_point_iff (i : Fin 1) :
    CpRigidAt (Collage.point A) i ↔ IsCpRigid k A.Obj := by
  have : IsPrTensor k A.Obj := ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩
  have := isPrTensor_cell (Collage.point A) i
  let _ := fromPointMonoidal A i
  let _ := toPointMonoidal A i
  exact ⟨isCpRigid_of_functor (fromPoint A i), isCpRigid_of_functor (toPoint A i)⟩

variable [BraidedCategory A.Obj] (Q : Type) [Preorder Q]

/-- The constant plane of a cp-rigid code is cp-rigid. -/
theorem isCpRigid_braidedPlane (hA : IsCpRigid k A.Obj) : (braidedPlane A Q).IsCpRigid where
  cell _ _ _ _ _ _ := hA.hasEnoughCompactProjectives
  rowPoint i _ _ _ := (cpRigidAt_point_iff A i).2 hA
  colPoint i j h p :=
    let _ := toColumnMonoidal A Q i j h p
    have := isPrTensor_cell ((braidedPlane A Q).col i j h) p
    isCpRigid_of_functor (toColumn A Q i j h p) hA

end Point

end Cut

open Cut

/-- The plane of a braided tensor category is cp-rigid exactly when it is an object of
`RigidBrTens`. -/
theorem isCpRigid_objPlane_iff (X : BrTensCat k) (Q : Type) [Preorder Q] [Nonempty Q] :
    (objPlane X Q).IsCpRigid ↔ SubBrTens.IsRigidBrTens.IsObj X :=
  ⟨fun h ↦ (isCpRigid_code_iff (tens X.toTensCat)).1
      ((cpRigidAt_point_iff _ 0).1 (h.rowPoint 0 _ _ (le_refl (Classical.arbitrary Q)))),
    fun h ↦ isCpRigid_braidedPlane (TensorCat.code (tens X.toTensCat)) Q
      ((isCpRigid_code_iff (tens X.toTensCat)).2 h)⟩

namespace CentredCollage

variable {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M : CentredCollage k Q A.Obj A'.Obj)

/-- The plane of a centred collage with cp-rigid acting categories is cp-rigid exactly when the
cells of the collage have enough compact projectives and its points are cp-rigid. -/
theorem isCpRigid_toPlane_iff (hA : IsCpRigid k A.Obj) (hA' : IsCpRigid k A'.Obj) :
    M.toPlane.IsCpRigid ↔ (∀ p q g, HasEnoughCompactProjectives k (M.collage.Cell p q g)) ∧
      ∀ p, CpRigidAt M.collage p := by
  refine ⟨fun h ↦ ⟨fun p q g ↦ h.cell 0 1 (Fin.zero_le 1) p q g,
    fun p ↦ M.toPlane_col ▸ h.colPoint 0 1 (Fin.zero_le 1) p⟩, fun ⟨hc, hp⟩ ↦ ?_⟩
  have h₀ : (M.toPlane.restrict (SimplexCategory.const (SimplexCategory.mk 0)
      (SimplexCategory.mk 1) 0).toOrderHom OrderHom.id).IsCpRigid :=
    M.toPlane_source ▸ isCpRigid_braidedPlane A Q hA
  have h₁ : (M.toPlane.restrict (SimplexCategory.const (SimplexCategory.mk 0)
      (SimplexCategory.mk 1) 1).toOrderHom OrderHom.id).IsCpRigid :=
    M.toPlane_target ▸ isCpRigid_braidedPlane A' Q hA'
  refine ⟨fun i j h p q g ↦ ?_, fun i p q g ↦ ?_, fun i j h p ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [h₀.cell 0 0 le_rfl p q g, hc p q g, h₁.cell 0 0 le_rfl p q g]
  · fin_cases i
    exacts [h₀.rowPoint 0 p q g, h₁.rowPoint 0 p q g]
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [h₀.colPoint 0 0 le_rfl p, M.toPlane_col.symm ▸ hp p, h₁.colPoint 0 0 le_rfl p]

end CentredCollage

end BraidedDualizability.BrTensModel
