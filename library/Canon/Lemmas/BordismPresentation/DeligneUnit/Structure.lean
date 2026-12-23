/-
The symmetric monoidal structure given by formal sums of pairs.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Canon.Lemmas.DeligneMonoidal.PureCells
import Canon.Lemmas.BordismPresentation.DeligneUnit.TwoUnitors

/-!
# A Deligne symmetric monoidal structure with morphisms in any universe

For an algebraically closed field `k` in the lowest universe `DeligneUnit.sumStructure k`
assembles the reassociations, unitors and exchanges of the products of formal sums of pairs into
a `DeligneSymMonBicat.{0, v, u}`, for all universes `v` and `u`.
`Deligne.sumStructure` needs `v` to be the universe of the field.

## Main results

* `DeligneUnit.nonempty_structure`: the finite semisimple linear categories with the Deligne
  product are a symmetric monoidal bicategory in any universes.
-/

universe v u

open CategoryTheory Bicategory TensorCat
open scoped CategoryTheory.Prod

open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.Deligne

namespace BordismPresentation.DeligneUnit

variable (k : Type) [Field k] [IsAlgClosed k]

set_option backward.isDefEq.respectTransparency false in
/-- The symmetric monoidal structure on finite semisimple linear categories by the formal sums of
pairs: the 1-cells are the linear extensions of the evident assignments on pairs and every 2-cell
is the identity at pure tensors. -/
noncomputable def sumStructure : DeligneSymMonBicat.{0, v, u} k where
  monoidal := monoidalBicategory k
  symmetric := symmetricStructure k (tensorUnit k) (twoUnitors k)
  box := tensorBox k
  unitObj := one k
  unitObj_scalar := smul_id_one_bijective k
  unitObj_generates := exists_biproduct_one k
  assocPure _ _ _ := Iso.refl _
  assocPure_natural f g h :=
    ((Category.comp_id _).trans (assocHom_map_box f g h)).trans (Category.id_comp _).symm
  assocPure_map {C C' D D' E E'} F G K x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_assocNatIso F G K ((Functor.const C.carrier).obj x)
          ((Functor.const C.carrier).obj y) ((Functor.const C.carrier).obj z) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  leftPure _ := Iso.refl _
  leftPure_natural f :=
    ((Category.comp_id _).trans (leftHom_map_box f)).trans (Category.id_comp _).symm
  leftPure_map {C C'} F x := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_leftNatIso ((Functor.const C.carrier).obj x) F x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  rightPure _ := Iso.refl _
  rightPure_natural f :=
    ((Category.comp_id _).trans (rightHom_map_box f)).trans (Category.id_comp _).symm
  rightPure_map {C C'} F x := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_rightNatIso ((Functor.const C.carrier).obj x) F x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  braidPure _ _ := Iso.refl _
  braidPure_natural f g :=
    ((Category.comp_id _).trans (braidHom_map_box f g)).trans (Category.id_comp _).symm
  braidPure_map {C C' D D'} F G x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_braidNatIso F G ((Functor.const C.carrier).obj x)
          ((Functor.const C.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  pentagonator_pure {A A' C D} x y z t := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_pentagonCell ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) ((Functor.const A.carrier).obj z)
          ((Functor.const A.carrier).obj t) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  leftUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_leftTriangle ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  middleUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_middleTriangle ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  rightUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_rightTriangle ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  hexR_pure {A A' C} x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_hexagonR ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) ((Functor.const A.carrier).obj z) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  hexS_pure {A A' C} x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_hexagonS ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) ((Functor.const A.carrier).obj z) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | with_reducible apply IsEqToHom.assocInvPure
  syllepsis_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_syllepsisCell ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | apply IsEqToHom.braidInvPure

/-- Over an algebraically closed field the Deligne product makes the finite semisimple linear
categories a symmetric monoidal bicategory. -/
theorem nonempty_structure : Nonempty (DeligneSymMonBicat.{0, v, u} k) :=
  ⟨sumStructure k⟩

end BordismPresentation.DeligneUnit
