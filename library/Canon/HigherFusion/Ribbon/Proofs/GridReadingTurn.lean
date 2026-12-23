import Canon.Lemmas.HigherFusion.Ribbon.Delooping.PathValue
import Canon.HigherFusion.Ribbon.Proofs.SectionTurn

/-!
# The full turn read in the braided category

In the ribbon category of twisted sections the paths of the full turn at a section are its two
isomorphisms at the ends, so their morphisms in the truncation are read in the braided category
as the values of these isomorphisms.

## Main results

* `HigherFusion.exists_gridValue_map_endHom`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

variable (θ : 𝟭 E ≅ 𝟭 E)

/-- **The morphism of the path of the full turn at an end is the value of the isomorphism of the
section there.** -/
theorem exists_gridValue_map_endHom [RigidCategory E] (hv : ∀ J : BoxCell,
      (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence)
    (φ : TwistedSection θ (PictureCell.mk (squareCell 0))) (v : Fin 2) :
    let C := sectionRibbon θ hv
    let a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌ := ComposableArrows.mk₀ φ
    ∃ (p : (gridValue E).obj (hoCat.mk (C.turnedPoint a)) = _)
      (q : (gridValue E).obj (C.objectClass a) = _),
      (gridValue E).map (C.endHom a v) = eqToHom p ≫ (squareValue E).map (φ.obj.step (turnEnd v)
        (map_turnEnd (𝟙 (PictureCell.mk (squareCell 0))) v)) ≫ eqToHom q.symm := by
  intro C a
  let w := φ.obj.step (turnEnd v) (map_turnEnd (𝟙 (PictureCell.mk (squareCell 0))) v)
  let K := ((gridDiagram E).map
    (eqToHom RotatedPictureExtension.toIndex_squareBox.symm).op).toFunctor
  let L := ((gridDiagram E).map ((consFunctor 2).map (Prod.mkHom (𝟙 ⦋1⦌) ((consFunctor 1).map
    (Prod.mkHom (𝟙 ⦋1⦌) (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))))).op).toFunctor
  obtain ⟨p, q, h⟩ := exists_gridValue_map_homOfPath_eq E (C.endPath a v)
    (C.intervalVertex_zero_endPath a v) (C.intervalVertex_one_endPath a v) (L.map (K.map w)) (by
      refine (yonedaEquiv_endPath_sectionRibbon θ hv a v).trans ?_
      refine PseudoSection.arrows_ext rfl rfl HEq.rfl)
  let P : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) ⟶
      BoxCell.toIndex.obj (squareBox 0) := eqToHom RotatedPictureExtension.toIndex_squareBox.symm
  let j : Fin 1 :=
    (P 2).toOrderHom ((toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) 0).toOrderHom 0)
  have h₀ : P 0 = 𝟙 ⦋1⦌ := eq_of_heq (eqToHom_place_heq _ 0)
  have h₁ : P 1 = 𝟙 ⦋1⦌ := eq_of_heq (eqToHom_place_heq _ 1)
  have hw : HEq ((Grid.value (E := E) (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map
      ((L.map (K.map w)).iso.hom.app 0)) ((squareValue E).map w) :=
    value_restrict_id_heq h₀ h₁ w.iso.hom j
  let x := ((cellGroupoids E).map (turnEnd v)).toFunctor.obj
    (φ.obj.obj (ULift.up (fullTurnPicture ≫ 𝟙 (PictureCell.mk (squareCell 0))).op))
  let y := φ.obj.obj (d := op (squareBox 0))
    (ULift.up (𝟙 (PictureCell.mk (squareCell 0))).op)
  have p' := p.trans (value_restrict_id_obj h₀ h₁ x.of j)
  have q' := q.trans (value_restrict_id_obj h₀ h₁ y.of j)
  exact ⟨p', q',
    (conj_eqToHom_iff_heq _ _ p' q').2 (((conj_eqToHom_iff_heq _ _ p q).1 h).trans hw)⟩

end HigherFusion

end
