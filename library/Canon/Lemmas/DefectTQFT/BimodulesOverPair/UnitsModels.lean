/-
Models for tests of bimodules over two copies of the unit.
-/
import Canon.Lemmas.TensorCat.SwappedPairs
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# Bimodules over two copies of the unit

* `DefectTQFT.BimodulesOverPair.unitsBimod`: an object as a bimodule over two units.
* `DefectTQFT.BimodulesOverPair.parity_app_obj_ne`: the parity moves the exchanged pairs.
-/

noncomputable section

namespace DefectTQFT.BimodulesOverPair

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

universe v u

attribute [local instance] FrobeniusObj.instTensorUnit

/-- An object as a bimodule over two copies of the unit. -/
def unitsBimod {E : Type u} [Category.{v} E] [MonoidalCategory E] (Z : E) :
    Bimod (Mon.mk (𝟙_ E)) (Mon.mk (𝟙_ E)) where
  X := Z
  actLeft := (λ_ Z).hom
  actRight := (ρ_ Z).hom
  one_actLeft := by simp
  actRight_one := by simp
  left_assoc := by simp [MonObj.mul_def]
  right_assoc := by simp [MonObj.mul_def]; monoidal
  middle_assoc := by simp

/-- The parity exchanges the two coordinates of the pairs, so it is not the identity. -/
theorem parity_app_obj_ne :
    SignAlgebra.parityTwist.hom.app SwappedPairs.obj ≠ 𝟙 SwappedPairs.obj := by
  intro h
  have h1 := congrArg (fun t : SwappedPairs.obj ⟶ SwappedPairs.obj =>
    (t.hom.hom.hom (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) : Fin 2 → ℂ) 0) h
  change (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) (0 + SwappedPairs.shift (Multiplicative.ofAdd 1)) =
    (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) 0 at h1
  simp [SwappedPairs.shift] at h1

end DefectTQFT.BimodulesOverPair

end
