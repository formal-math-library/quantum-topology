import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Mathlib.CategoryTheory.Endomorphism

/-!
# Reversal of the framed bordisms in dimension one

The orthogonal group of the line acts on the continuous framed bordisms by changing the framings
by a constant matrix, and this keeps the bordisms without compact pieces.

## Main definitions

* `CobordismLow.DimensionOne.reversal`: the action on the framed bordisms.
* `CobordismLow.DimensionOne.openReversal`: the action on those without compact pieces.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherCat

namespace CobordismLow.DimensionOne

/-- The framed bordisms with their framings changed by a constant matrix. -/
noncomputable def reverseBy (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) : contBord ⟶ contBord where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ ⟨σ.family, Framing.changeBy (ContinuousMap.const _ g) σ.str⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The unit changes no framing. -/
theorem reverseBy_one : reverseBy 1 = 𝟙 contBord := by
  ext d L σ
  exact congrArg (Sigma.mk _) (Framing.ext (funext fun p ↦ Canon.frameSMul_one _))

/-- Changes of framings in succession multiply. -/
theorem reverseBy_mul (g h : (Matrix.orthogonalGroup (Fin 1) ℝ)) : reverseBy (g * h) = reverseBy h ≫
    reverseBy g := by
  ext d L σ
  exact congrArg (Sigma.mk _) (Framing.ext (funext fun p ↦ Canon.frameSMul_mul _ _ _))

/-- The orthogonal group of the line acts on the continuous framed bordisms. -/
noncomputable def reversal : (Matrix.orthogonalGroup (Fin 1) ℝ) →* Aut contBord where
  toFun g :=
    { hom := reverseBy g
      inv := reverseBy g⁻¹
      hom_inv_id := by rw [← reverseBy_mul, inv_mul_cancel, reverseBy_one]
      inv_hom_id := by rw [← reverseBy_mul, mul_inv_cancel, reverseBy_one] }
  map_one' := Iso.ext reverseBy_one
  map_mul' g h := Iso.ext (reverseBy_mul g h)

/-- The change of the framings by a constant matrix keeps the absence of compact pieces. -/
noncomputable def openReverseBy (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) : openBord ⟶ openBord where
  app d :=
    { app := fun l ↦ ↾fun z ↦ ⟨((reverseBy g).app d).app l z.1, z.2⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl }
  naturality _ _ u := by
    ext l z
    exact Subtype.ext rfl

/-- The change of framings on the open bordisms is that on all. -/
@[reassoc]
theorem openReverseBy_ι (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) :
    openReverseBy g ≫ openBordι = openBordι ≫ reverseBy g :=
  rfl

/-- The inclusion of the open bordisms is a monomorphism. -/
theorem mono_openBordι : Mono openBordι :=
  Canon.mono_subdiagramι contBord openPart fun {_ _} u {_} _ h ↦ map_mem_openPart u h

/-- The orthogonal group of the line acts on the bordisms without compact pieces. -/
noncomputable def openReversal : (Matrix.orthogonalGroup (Fin 1) ℝ) →* Aut openBord :=
  have : Mono openBordι := mono_openBordι
  { toFun g :=
      { hom := openReverseBy g
        inv := openReverseBy g⁻¹
        hom_inv_id := (cancel_mono openBordι).1 (by
          rw [Category.assoc, openReverseBy_ι, openReverseBy_ι_assoc, ← reverseBy_mul,
            inv_mul_cancel, reverseBy_one, Category.comp_id, Category.id_comp])
        inv_hom_id := (cancel_mono openBordι).1 (by
          rw [Category.assoc, openReverseBy_ι, openReverseBy_ι_assoc, ← reverseBy_mul,
            mul_inv_cancel, reverseBy_one, Category.comp_id, Category.id_comp]) }
    map_one' := Iso.ext ((cancel_mono openBordι).1 (by
      change openReverseBy 1 ≫ openBordι = 𝟙 openBord ≫ openBordι
      rw [openReverseBy_ι, reverseBy_one, Category.comp_id, Category.id_comp]))
    map_mul' g h := Iso.ext ((cancel_mono openBordι).1 (by
      change openReverseBy (g * h) ≫ openBordι = (openReverseBy h ≫ openReverseBy g) ≫ openBordι
      rw [Category.assoc, openReverseBy_ι, openReverseBy_ι, openReverseBy_ι_assoc,
        ← reverseBy_mul])) }

end CobordismLow.DimensionOne
