/-
Selections at constant families of a part over the circle.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ArrowImageMap
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionRelation
import Canon.FusionFieldTheory.Proofs.Powers.CirclePart

/-!
# Selections at constants of a part

In the power of the fibrant model by the circle the classes of constant 2-morphisms of a part on
classes of semisimple bimodule categories have two different arrows exactly when there are two
different 3-morphisms of families, and these go both ways.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_iff_nontrivial_part`: selections at constants.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (arr pt HasEdgesIn EdgeClasses separableEdges)
open FusionFieldTheory.Powers TensorCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Part

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  {Fc : Set (EdgeClasses A)} (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {x y : (D.obj oneLabel).Obj}
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ NUpleSimplicialSpace.truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {a b : LabelBicat hM oneLabel}
  (Ψ : hoCat ((powerSpace circle (D.obj oneLabel)).homSpace (constObj circle x)
    (constObj circle y)) ⥤ (a ⟶ b))
  (hΨ : ∀ {u' v' : ((powerSpace circle (D.obj oneLabel)).homSpace (constObj circle x)
      (constObj circle y)).Obj} (s t : (((powerSpace circle (D.obj oneLabel)).homSpace
      (constObj circle x) (constObj circle y)).homSpace u' v').Obj),
    (∃ z : hoCat.mk s ⟶ hoCat.mk t, ∀ (i : hoCat.mk s ≅ hoCat.mk s)
      (j : hoCat.mk t ≅ hoCat.mk t), i.hom ≫ z ≫ j.hom = z) →
    (HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
        (Ψ.map (hoCat.homMk s)) (Ψ.map (hoCat.homMk t)) ↔
      Nontrivial (hoCat.mk s ⟶ hoCat.mk t)))

include P hD hFc hι hΨ in
/-- **Selections at constant 1-morphisms of a part.** Over a functor of selections, two different
arrows between families over constant 1-morphisms of the part are two different 3-morphisms of
families, and these go both ways. -/
theorem hasTwoCells_iff_nontrivial_part (u v : ((D.obj oneLabel).homSpace x y).Obj)
    (s t : (((powerSpace circle (D.obj oneLabel)).homSpace (constObj circle x)
      (constObj circle y)).homSpace
        (objMap (homSpaceMap (constPower (D.obj oneLabel) circle) x y) u)
        (objMap (homSpaceMap (constPower (D.obj oneLabel) circle) x y) v)).Obj) :
    (HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
        (Ψ.map (hoCat.homMk s)) (Ψ.map (hoCat.homMk t)) ↔
      Nontrivial (hoCat.mk s ⟶ hoCat.mk t)) ∧
    (Nontrivial (hoCat.mk s ⟶ hoCat.mk t) → Nontrivial (hoCat.mk t ⟶ hoCat.mk s)) :=
  have h := fixed_and_symm_powerTarget_part P hD hFc hι x y u v (hoCat.mk s) (hoCat.mk t)
  ⟨hΨ s t h.1, h.2⟩

end Part

end FusionFieldTheory.Extension
