/-
The straight isotopies of associativity and units of planes, as paths of morphisms of families.
-/
import Canon.FactorizationHomology.Coefficient

/-!
# Paths of planes

* `planesAssocPath`: from multiplying the first two planes first to the last two first.
* `planesLeftUnitPath`, `planesRightUnitPath`: from the identity of the plane to its embedding as a half plane.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op IncreasingMap

theorem assocIsotopy_zero : assocIsotopy 0 = mulLeftMap.comp mulMap :=
  PlanesEmbedding.ext' rfl (funext fun _ =>
    congrArg (fun a => PlaneMap.prod (a : IncreasingMap) IncreasingMap.id) (mix_zero _ _))

theorem assocIsotopy_one : assocIsotopy 1 = mulRightMap.comp mulMap :=
  PlanesEmbedding.ext' rfl (funext fun _ =>
    congrArg (fun a => PlaneMap.prod (a : IncreasingMap) IncreasingMap.id) (mix_one _ _))

theorem unitIsotopy_zero (a : IncreasingMap) : unitIsotopy a 0 = PlanesEmbedding.refl 1 :=
  PlanesEmbedding.ext' (funext fun _ => Subsingleton.elim _ _) (funext fun _ =>
    (congrArg (fun b => PlaneMap.prod (b : IncreasingMap) IncreasingMap.id) (mix_zero _ _)).trans
      PlaneMap.prod_id)

/-- The straight path between the two iterated multiplications of three planes. -/
def planesAssocPath :
    Path (mulLeftMap.toHom.{u} ≫ mulMap.toHom) (mulRightMap.toHom.{u} ≫ mulMap.toHom) where
  toFun t := (assocIsotopy t).toHom
  continuous_toFun :=
    PlanesEmbedding.continuous_toHom assocIsotopy _ (fun _ => rfl) continuous_assocIsotopy
  source' := (congrArg PlanesEmbedding.toHom assocIsotopy_zero).trans
    (mulLeftMap.toHom_comp mulMap)
  target' := (congrArg PlanesEmbedding.toHom assocIsotopy_one).trans
    (mulRightMap.toHom_comp mulMap)

/-- The straight path from the identity of the plane to its embedding by a unit on the left. -/
def planesLeftUnitPath :
    Path (𝟙 (Fam.copies (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) 1
      (Surface.plane.{u} false))) (unitLeftMap.toHom.{u} ≫ mulMap.toHom) where
  toFun t := (unitIsotopy .exp t).toHom
  continuous_toFun :=
    PlanesEmbedding.continuous_toHom (unitIsotopy .exp) _ (fun _ => rfl) (continuous_unitIsotopy _)
  source' := (congrArg PlanesEmbedding.toHom (unitIsotopy_zero _)).trans
    (PlanesEmbedding.toHom_refl 1)
  target' := (congrArg PlanesEmbedding.toHom (PlanesEmbedding.ext' rfl (funext fun _ =>
    congrArg (fun b => PlaneMap.prod (b : IncreasingMap) IncreasingMap.id) (mix_one _ _)) :
      unitIsotopy .exp 1 = unitLeftMap.comp mulMap)).trans (unitLeftMap.toHom_comp mulMap)

/-- The straight path from the identity of the plane to its embedding by a unit on the right. -/
def planesRightUnitPath :
    Path (𝟙 (Fam.copies (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) 1
      (Surface.plane.{u} false))) (unitRightMap.toHom.{u} ≫ mulMap.toHom) where
  toFun t := (unitIsotopy .negExp t).toHom
  continuous_toFun :=
    PlanesEmbedding.continuous_toHom (unitIsotopy .negExp) _ (fun _ => rfl)
      (continuous_unitIsotopy _)
  source' := (congrArg PlanesEmbedding.toHom (unitIsotopy_zero _)).trans
    (PlanesEmbedding.toHom_refl 1)
  target' := (congrArg PlanesEmbedding.toHom (PlanesEmbedding.ext' rfl (funext fun _ =>
    congrArg (fun b => PlaneMap.prod (b : IncreasingMap) IncreasingMap.id) (mix_one _ _)) :
      unitIsotopy .negExp 1 = unitRightMap.comp mulMap)).trans (unitRightMap.toHom_comp mulMap)

end FactorizationHomology.Bridge

end
