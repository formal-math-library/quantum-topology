/-
The standard isotopies of discs as paths of morphisms.
-/
import Canon.FactorizationHomology.Coefficient

/-!
# The standard isotopies of discs as paths

The isotopies of associativity, of the units and of the full turn are paths between composites of
the standard embeddings of planes: `associativity`, `leftUnit`, `rightUnit` and `fullTurn`.
-/

universe u

open CategoryTheory

noncomputable section

namespace FactorizationHomology.DiskRecognition

open Disk2Op

private theorem assocIsotopy_zero : assocIsotopy 0 = mulLeftMap.comp mulMap :=
  PlanesEmbedding.ext' rfl (funext fun _ =>
    congrArg (fun a : IncreasingMap => PlaneMap.prod a IncreasingMap.id)
      (IncreasingMap.mix_zero _ _))

private theorem assocIsotopy_one : assocIsotopy 1 = mulRightMap.comp mulMap :=
  PlanesEmbedding.ext' rfl (funext fun _ =>
    congrArg (fun a : IncreasingMap => PlaneMap.prod a IncreasingMap.id)
      (IncreasingMap.mix_one _ _))

/-- The isotopy of associativity. -/
def associativity : Path (mulLeftMap.toHom.{u} ≫ mulMap.toHom) (mulRightMap.toHom ≫ mulMap.toHom)
    where
  toFun t := (assocIsotopy t).toHom
  continuous_toFun := PlanesEmbedding.continuous_toHom assocIsotopy _ (fun _ => rfl)
    continuous_assocIsotopy
  source' := congrArg PlanesEmbedding.toHom assocIsotopy_zero
  target' := congrArg PlanesEmbedding.toHom assocIsotopy_one

private theorem unitIsotopy_zero (a : IncreasingMap) :
    unitIsotopy a 0 = PlanesEmbedding.refl 1 :=
  PlanesEmbedding.ext' (funext fun _ => Subsingleton.elim _ _) (funext fun _ =>
    (congrArg (fun b : IncreasingMap => PlaneMap.prod b IncreasingMap.id)
      (IncreasingMap.mix_zero _ _)).trans PlaneMap.prod_id)

private theorem unitIsotopy_exp_one : unitIsotopy .exp 1 = unitLeftMap.comp mulMap :=
  PlanesEmbedding.ext' rfl (funext fun _ =>
    congrArg (fun b : IncreasingMap => PlaneMap.prod b IncreasingMap.id)
      (IncreasingMap.mix_one _ _))

private theorem unitIsotopy_negExp_one : unitIsotopy .negExp 1 = unitRightMap.comp mulMap :=
  PlanesEmbedding.ext' rfl (funext fun _ =>
    congrArg (fun b : IncreasingMap => PlaneMap.prod b IncreasingMap.id)
      (IncreasingMap.mix_one _ _))

/-- The isotopy of the unit on the left. -/
def leftUnit : Path (𝟙 (planes.{u} 1)) (unitLeftMap.toHom ≫ mulMap.toHom) where
  toFun t := (unitIsotopy .exp t).toHom
  continuous_toFun := PlanesEmbedding.continuous_toHom (unitIsotopy .exp) _ (fun _ => rfl)
    (continuous_unitIsotopy _)
  source' := (congrArg PlanesEmbedding.toHom (unitIsotopy_zero _)).trans
    (PlanesEmbedding.toHom_refl 1)
  target' := congrArg PlanesEmbedding.toHom unitIsotopy_exp_one

/-- The isotopy of the unit on the right. -/
def rightUnit : Path (𝟙 (planes.{u} 1)) (unitRightMap.toHom ≫ mulMap.toHom) where
  toFun t := (unitIsotopy .negExp t).toHom
  continuous_toFun := PlanesEmbedding.continuous_toHom (unitIsotopy .negExp) _ (fun _ => rfl)
    (continuous_unitIsotopy _)
  source' := (congrArg PlanesEmbedding.toHom (unitIsotopy_zero _)).trans
    (PlanesEmbedding.toHom_refl 1)
  target' := congrArg PlanesEmbedding.toHom unitIsotopy_negExp_one

private theorem rotationIsotopy_zero : rotationIsotopy 0 = PlanesEmbedding.refl 1 :=
  PlanesEmbedding.ext' rfl (funext fun _ => by
    change PlaneMap.rot (2 * Real.pi * (0 : ℝ)) = id
    rw [mul_zero, PlaneMap.rot_zero])

private theorem rotationIsotopy_one : rotationIsotopy 1 = PlanesEmbedding.refl 1 :=
  PlanesEmbedding.ext' rfl (funext fun _ => by
    change PlaneMap.rot (2 * Real.pi * (1 : ℝ)) = id
    rw [mul_one, PlaneMap.rot_two_pi])

/-- The full turn of a disc. -/
def fullTurn : Path (𝟙 (planes.{u} 1)) (𝟙 (planes 1)) where
  toFun t := (rotationIsotopy t).toHom
  continuous_toFun := PlanesEmbedding.continuous_toHom rotationIsotopy _ (fun _ => rfl)
    continuous_rotationIsotopy
  source' := (congrArg PlanesEmbedding.toHom rotationIsotopy_zero).trans
    (PlanesEmbedding.toHom_refl 1)
  target' := (congrArg PlanesEmbedding.toHom rotationIsotopy_one).trans
    (PlanesEmbedding.toHom_refl 1)

end FactorizationHomology.DiskRecognition

end
