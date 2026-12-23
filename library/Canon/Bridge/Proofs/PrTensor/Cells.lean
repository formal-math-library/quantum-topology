import Canon.PrTensor.Bimodule
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory

/-!
# Cells of the Morita theories in the two parts of the library: categories and bimodules

`PrTensor.TensCat`, `PrTensor.BrTensCat`, `PrTensor.BimodCatB` and the corresponding bundled
notions of `Canon.Other` carry the same data. The translations below keep the underlying
categories, so that carriers agree definitionally in both directions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

/-- A tensor category in the presentable setting as a tensor category of the other part of the library. -/
@[reducible]
def tens (C : PrTensor.TensCat k) : Canon.TensorCat.{u, u, u + 1} k where
  carrier := C.carrier
  isLocallyPresentable := C.isPrTensor.locallyPresentable
  monoidalPreadditive := C.isPrTensor.monoidalPreadditiveB
  monoidalLinear :=
    letI := C.isPrTensor.monoidalPreadditiveB
    C.isPrTensor.monoidalLinear
  preservesColimits_tensorLeft := C.isPrTensor.preservesColimits_tensorLeft
  preservesColimits_tensorRight := C.isPrTensor.preservesColimits_tensorRight

/-- A tensor category of the other part of the library is a tensor category in the presentable setting. -/
theorem isPrTensor_carrier (C : Canon.TensorCat.{u, u, u + 1} k) :
    _root_.PrTensor.IsPrTensor k C.carrier where
  locallyPresentable := C.isLocallyPresentable
  monoidalPreadditiveB := C.monoidalPreadditive
  monoidalLinear := C.monoidalLinear
  preservesColimits_tensorLeft := C.preservesColimits_tensorLeft
  preservesColimits_tensorRight := C.preservesColimits_tensorRight

/-- A tensor category of the other part of the library in this library. -/
@[reducible]
def tensBack (C : Canon.TensorCat.{u, u, u + 1} k) : PrTensor.TensCat k where
  carrier := C.carrier
  isPrTensor := isPrTensor_carrier C

/-- A braided tensor category in the presentable setting as one of the other part of the library. -/
@[reducible]
def br (A : PrTensor.BrTensCat k) : Canon.BraidedTensorCat.{u, u, u + 1} k where
  toTensorCat := tens A.toTensCat
  braided := A.braided

/-- A braided tensor category of the other part of the library in this library. -/
@[reducible]
def brBack (A : Canon.BraidedTensorCat.{u, u, u + 1} k) : PrTensor.BrTensCat k where
  carrier := A.carrier
  braided := A.braided
  isPrTensor := isPrTensor_carrier A.toTensorCat

/-- The braiding on the translated braided tensor category. -/
@[reducible]
def brBraided (A : PrTensor.BrTensCat k) : BraidedCategory (br A).carrier :=
  A.braided

theorem tensBack_tens (C : PrTensor.TensCat k) : tensBack (tens C) = C := rfl

theorem tens_tensBack (C : Canon.TensorCat.{u, u, u + 1} k) : tens (tensBack C) = C := rfl

theorem brBack_br (A : PrTensor.BrTensCat k) : brBack (br A) = A := rfl

theorem br_brBack (A : Canon.BraidedTensorCat.{u, u, u + 1} k) : br (brBack A) = A := rfl

/-- A cocontinuous linear functor is right exact linear in the sense of the other part of the library. -/
theorem isRightExactLinear {M N : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
    [Category.{u} N] [Preadditive N] [Linear k N] {F : M ⥤ N}
    (h : PrTensor.IsCocontinuousLinear k F) : Canon.IsRightExactLinear k F where
  additive := h.1
  linear := h.2.1
  preservesFiniteColimits := by
    have := h.2.2
    have : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
    infer_instance

section Bimodule

variable {C D : PrTensor.TensCat k}

/-- The coherence data of a bimodule category in the presentable setting, with bilinearity and
right exactness read off its cocontinuous actions. -/
@[reducible]
def bimoduleCategory (M : PrTensor.BimodCatB C D) :
    Canon.BimoduleCategory k (tens C).carrier (tens D).carrier M.carrier where
  left_actionLeft c := isRightExactLinear (M.leftAction_bilinear.1 c)
  left_actionRight m := isRightExactLinear (M.leftAction_bilinear.2 m)
  right_actionRight d := isRightExactLinear (M.rightAction_bilinear.1 d)
  right_actionLeft m := isRightExactLinear (M.rightAction_bilinear.2 m)
  middle c m d := TensorCat.BimoduleCategory.middleAssocIso c m d
  middle_naturality_left {c c'} f m d := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
  middle_naturality c {m m'} g d := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
  middle_naturality_right c m {d d'} h := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h
  pentagon_left c c' m d := (TensorCat.BimoduleCategory.pentagon_left c c' m d).symm
  pentagon_right c m d d' := TensorCat.BimoduleCategory.pentagon_right c m d d'
  triangle_left m d := TensorCat.BimoduleCategory.triangle_left m d
  triangle_right c m := TensorCat.BimoduleCategory.triangle_right c m

/-- A bimodule category in the presentable setting as one of the other part of the library. -/
@[reducible]
def bimod (M : PrTensor.BimodCatB C D) : Canon.TensorCatBimodule (tens C) (tens D) where
  carrier := M.carrier
  isLocallyPresentable := M.isLocallyPresentable
  leftAction := M.leftAction
  rightAction := M.rightAction
  bimodule := bimoduleCategory M
  preservesColimits_left c := (M.leftAction_bilinear.1 c).2.2
  preservesColimits_left' m := (M.leftAction_bilinear.2 m).2.2
  preservesColimits_right d := (M.rightAction_bilinear.1 d).2.2
  preservesColimits_right' m := (M.rightAction_bilinear.2 m).2.2

section Back

variable {C D : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [Category.{u} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [Canon.BimoduleCategory k C D M]

variable (k) in
/-- The middle associator of a bimodule category of the other part of the library, with its laws. -/
@[reducible]
def middleBack : _root_.TensorCat.BimoduleCategory C D M where
  middleAssocIso c m d := Canon.BimoduleCategory.middle k c m d
  middleAssocIso_hom_naturality := by
    intro c c' m m' d d' f g h
    simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [Canon.BimoduleCategory.middle_naturality_right,
      reassoc_of% (Canon.BimoduleCategory.middle_naturality (k := k) c' g d),
      reassoc_of% (Canon.BimoduleCategory.middle_naturality_left (k := k) f m d)]
  pentagon_left c c' m d := (Canon.BimoduleCategory.pentagon_left c c' m d).symm
  pentagon_right c m d d' := Canon.BimoduleCategory.pentagon_right c m d d'
  triangle_left m d := Canon.BimoduleCategory.triangle_left m d
  triangle_right c m := Canon.BimoduleCategory.triangle_right c m

end Back

/-- A bimodule category of the other part of the library in this library. -/
@[reducible]
def bimodBack (M : Canon.TensorCatBimodule (tens C) (tens D)) : PrTensor.BimodCatB C D :=
  letI : MonoidalLeftAction C.carrier M.carrier := M.leftAction
  letI : MonoidalRightAction D.carrier M.carrier := M.rightAction
  letI : Canon.BimoduleCategory k C.carrier D.carrier M.carrier := M.bimodule
  { carrier := M.carrier
    leftAction := M.leftAction
    rightAction := M.rightAction
    bimodule := middleBack k M.carrier
    isLocallyPresentable := M.isLocallyPresentable
    leftAction_bilinear :=
      ⟨fun c => ⟨(Canon.BimoduleCategory.left_actionLeft (k := k) (D := D.carrier) c).additive,
        (Canon.BimoduleCategory.left_actionLeft (k := k) (D := D.carrier) c).linear,
        M.preservesColimits_left c⟩,
      fun m => ⟨(Canon.BimoduleCategory.left_actionRight (k := k) (D := D.carrier) m).additive,
        (Canon.BimoduleCategory.left_actionRight (k := k) (D := D.carrier) m).linear,
        M.preservesColimits_left' m⟩⟩
    rightAction_bilinear :=
      ⟨fun d => ⟨(Canon.BimoduleCategory.right_actionRight (k := k) (C := C.carrier) d).additive,
        (Canon.BimoduleCategory.right_actionRight (k := k) (C := C.carrier) d).linear,
        M.preservesColimits_right d⟩,
      fun m => ⟨(Canon.BimoduleCategory.right_actionLeft (k := k) (C := C.carrier) m).additive,
        (Canon.BimoduleCategory.right_actionLeft (k := k) (C := C.carrier) m).linear,
        M.preservesColimits_right' m⟩⟩ }

theorem bimodBack_bimod (M : PrTensor.BimodCatB C D) : bimodBack (bimod M) = M := rfl

theorem bimod_bimodBack (M : Canon.TensorCatBimodule (tens C) (tens D)) :
    bimod (bimodBack M) = M := rfl

end Bimodule

end Canon.Bridge.PrTensorCells
