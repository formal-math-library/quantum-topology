/-
Two different arrows in a power of the fibrant model read from classes of arrows between labels.
-/
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget

/-!
# Selections in a power of the model

Between images of objects the relation of having two different arrows in a power of the fibrant
model is read from classes of arrows of the power: the homotopy category of the space of
1-morphisms of two objects maps fully to the 1-morphisms between their images, and two cells in
the image have two different arrows exactly when their classes have two different morphisms, as
soon as one is fixed by the automorphisms of the ends. So it is a relation in the sense of
`FusionFieldTheory.Extension.relation_id_comp_iff`.

## Main results

* `FusionFieldTheory.Extension.exists_selectionFunctor`: the functor, with edges, cells and
  relation.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

variable (K : SSet.{0}) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hD : IsSymmetricMonoidalComplete D)
  {hP : IsSymmetricMonoidalComplete ((powerTarget K).obj D ⋙ NUpleSimplicialSpace.truncation 2 1)}
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ NUpleSimplicialSpace.truncation 2 1) ⋙ ihom K))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom K))}
  {a b : LabelBicat hP oneLabel} {a' b' : LabelBicat hM oneLabel}
  {x y : (((powerTarget K).obj D).obj oneLabel).Obj}

include hD in
/-- **The functor of a selection.** The classes of 1-morphisms between two objects of a power map
fully to the 1-morphisms between their images in the power of the model, with edges and cells the
images, and two different arrows there are two different morphisms of classes. -/
theorem exists_selectionFunctor (ha : a.mark = labelMark (D := (powerTarget K).obj D) x)
    (hb : b.mark = labelMark (D := (powerTarget K).obj D) y)
    (ha' : (targetMap hP hM (truncationPowerUnit K D) oneLabel).obj a = a')
    (hb' : (targetMap hP hM (truncationPowerUnit K D) oneLabel).obj b = b') :
    ∃ Ψ : hoCat ((((powerTarget K).obj D).obj oneLabel).homSpace x y) ⥤ (a' ⟶ b'), Ψ.Full ∧
      (∀ u, (Ψ.obj (hoCat.mk u)).edge =
        mapPoint (pinnedMap (cellsMap 1 ((truncationPowerUnit K D).app oneLabel)))
          (labelEdge ((powerTarget K).obj D) u)) ∧
      ∀ {u v} (P Q : (((((powerTarget K).obj D).obj oneLabel).homSpace x y).homSpace u v).Obj),
        cellArrowOf hM (Ψ.map (hoCat.homMk P)) =
            (labelArrow ((powerTarget K).obj D) (appendObj ⦋0⦌ _ P)).map
              ((pinnedMap (cellsMap 1 ((truncationPowerUnit K D).app oneLabel))).app (op ⦋1⦌)) ∧
          ((∃ z : hoCat.mk P ⟶ hoCat.mk Q, ∀ (i : hoCat.mk P ≅ hoCat.mk P)
              (j : hoCat.mk Q ≅ hoCat.mk Q), i.hom ≫ z ≫ j.hom = z) →
            (HasTwoCells hMA (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
                (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D))
                (Ψ.map (hoCat.homMk P)) (Ψ.map (hoCat.homMk Q)) ↔
              Nontrivial (hoCat.mk P ⟶ hoCat.mk Q))) := by
  have hDK := isSymmetricMonoidalComplete_powerTarget K hD
  obtain ⟨Ψ₀, hΨ, he, hm⟩ := exists_labelFunctor hDK ha hb
  have := (full_faithful_targetHom (F := truncationPowerUnit K D)
    (isWeakEquivalence_powerTargetUnit K
      ((fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌)) ha' hb').1
  refine ⟨Ψ₀ ⋙ targetHom (truncationPowerUnit K D) ha' hb', inferInstance,
    fun u => (edge_targetHom _ ha' hb' _).trans (congrArg _ (he u)),
    fun {u v} P Q => ⟨(cellArrowOf_targetHom _ ha' hb' _).trans
      (congrArg (fun t => HoArrow.map _ t) (hm P)), ?_⟩⟩
  rintro ⟨z, hz⟩
  exact (hasTwoCells_modelPower_iff K D (hPA := isSymmetricMonoidalComplete_fixLast hDK ⦋1⦌) hD
    ha' hb' _ _).trans (hasTwoCells_iff_nontrivial hDK _ _ (he u) (he v) (hm P) (hm Q) z hz)

end FusionFieldTheory.Extension
