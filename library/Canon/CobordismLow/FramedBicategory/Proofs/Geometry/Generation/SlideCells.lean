import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Cusps
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.BirthDeath
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.RotationCells

/-!
# Rotations, births and deaths from slides

Elbows have no automorphisms, so an invertible cell with an elbow at one end is determined by its
ends. Hence a rotation of a standard circle is the composite of any two slides of turned lines
along its two elbows, and any isomorphism of a folded coevaluation with a state turns the framed
birth or death into one of a standard circle.

## Main results

* `CobordismLow.FramedModel.rotationHom_eq_of_slides`.
* `CobordismLow.FramedModel.heq_oriented_leftUnit_comp`,
  `CobordismLow.FramedModel.heq_oriented_comp_rightCounit`.
-/

open CategoryTheory Bicategory
open Canon Canon.Bord2

noncomputable section

namespace CobordismLow.FramedModel

open Canon.Bord2.Oriented (pointCellData)

/-- The oriented coevaluation has no automorphisms but the identity. -/
theorem rigid_oriented_stateTurn (n : ℤ)
    (t : (stateTurn n).oriented ⟶ (stateTurn n).oriented) (ht : IsIso t) : t = 𝟙 _ :=
  eq_id_of_toSubmanifold_eq FramedPoints.orientedPoints_empty orientedPoints_pairEnd
    (B := (pointCellData (1 : ℤˣ)).coev) rfl
    ((congrArg MooreBordism.toSubmanifold (oriented_stateTurn n)).trans toSubmanifold_oriented_coev)
    (fun t ht ↦ @eq_id_of_isIso_coevaluation 1 t ht) t ht

/-- The oriented evaluation has no automorphisms but the identity. -/
theorem rigid_oriented_ev (t : ev.oriented ⟶ ev.oriented) (ht : IsIso t) : t = 𝟙 _ :=
  eq_id_of_toSubmanifold_eq orientedPoints_pairEnd FramedPoints.orientedPoints_empty
    (B := (pointCellData (1 : ℤˣ)).ev) rfl toSubmanifold_oriented_ev
    (fun t ht ↦ @eq_id_of_isIso_evaluation 1 t ht) t ht

/-- Two cells into a state, one invertible, the other with invertible oriented class, are equal. -/
theorem eq_of_isIso_oriented_stateArrow {n : ℤ} {M : FramedPoints.empty ⟶ pairEnd}
    (x y : M ⟶ stateArrow n) [IsIso y] (hx : IsIso ((orientedFunctor _ _).map x)) : x = y := by
  have : IsIso ((orientedFunctor _ _).map (inv y ≫ x)) := by
    rw [Functor.map_comp]
    infer_instance
  have h : inv y ≫ x = 𝟙 (stateArrow n) :=
    FramedTwoCell.eq_id_of_isIso_oriented (reachesEnds_stateTurn n) (rigid_oriented_stateTurn n) _
      (orientedFunctor_map (inv y ≫ x) ▸ this)
  rw [IsIso.inv_comp_eq, Category.comp_id] at h
  exact h

/-- A rotation of a standard circle is made of any slides of turned lines along its elbows. -/
theorem rotationHom_eq_of_slides (n k : ℤ) {Q : (pairEnd : FramedPoints) ⟶ pairEnd}
    (q : @Iso ((pairEnd : FramedPoints) ⟶ pairEnd) _ (FramedBordism.turnedLine pairEnd k) Q)
    (I : evArrow ≅ Q ≫ evArrow) (J : stateArrow n ≫ Q ≅ stateArrow n) :
    FramedBordism.rotationHom rfl rfl (circleTurn n) k =
      stateArrow n ◁ I.hom ≫ (α_ (stateArrow n) Q evArrow).inv ≫ J.hom ▷ evArrow := by
  let line : (pairEnd : FramedPoints) ⟶ pairEnd := FramedBordism.cylinder pairEnd 1 zero_le_one
  let l : line ≅ 𝟙 (pairEnd : FramedPoints) :=
    FramedTwoCell.shapeIso (FramedBordism.cylinder pairEnd 1 zero_le_one)
      (FramedBordism.id pairEnd) rfl
  obtain ⟨i, j, hi, hj, hi', hj', h⟩ := FramedBordism.exists_rotationHom_comp_eq rfl rfl
    (stateArrow n) evArrow k (whiskerRightIso l evArrow ≪≫ λ_ evArrow)
  have ei : IsIso ((orientedFunctor _ _).map i) := by
    rw [orientedFunctor_map, hi']
    exact (eqToIso hi).isIso_hom
  have ej : IsIso ((orientedFunctor _ _).map j) := by
    rw [orientedFunctor_map, hj']
    exact (eqToIso hj).isIso_hom
  have eq' : IsIso ((orientedFunctor _ _).map (q.hom ▷ evArrow)) := by
    let e := whiskerRightIso (B := FramedPoints) q evArrow
    exact ((orientedFunctor pairEnd FramedPoints.empty).mapIso e).isIso_hom
  have hI : (whiskerRightIso l evArrow ≪≫ λ_ evArrow).inv ≫ i ≫ q.hom ▷ evArrow = I.hom := by
    refine FramedTwoCell.eq_of_isIso_oriented reachesEnds_ev rigid_oriented_ev _ _ ?_
    refine orientedFunctor_map ((whiskerRightIso l evArrow ≪≫ λ_ evArrow).inv ≫ i ≫
      q.hom ▷ evArrow) ▸ ?_
    rw [Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso'
      ((orientedFunctor _ _).mapIso (whiskerRightIso l evArrow ≪≫ λ_ evArrow).symm).isIso_hom
      (IsIso.comp_isIso' ei eq')
  have hJ : stateArrow n ◁ q.inv ≫ j ≫ stateArrow n ◁ l.hom ≫ (ρ_ (stateArrow n)).hom =
      J.hom := by
    refine eq_of_isIso_oriented_stateArrow _ _ ?_
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso'
      ((orientedFunctor _ _).mapIso (whiskerLeftIso (stateArrow n) q.symm)).isIso_hom
      (IsIso.comp_isIso' ej (IsIso.comp_isIso'
        ((orientedFunctor _ _).mapIso (whiskerLeftIso (stateArrow n) l)).isIso_hom
        ((orientedFunctor _ _).mapIso (ρ_ (stateArrow n))).isIso_hom))
  rw [← hI, ← hJ]
  refine h.trans ?_
  simp

/-- An isomorphism of a folded coevaluation with a state lies over the identification of the
oriented coevaluations. -/
theorem oriented_iso_coevFold {k : ℤˣ} {n : ℤ} (j : coevFoldArrow k ≅ stateArrow n) :
    FramedTwoCell.oriented j.hom = eqToHom (oriented_coevFold_eq_stateTurn k n) := by
  have hz : IsIso (eqToHom (oriented_coevFold_eq_stateTurn k n).symm ≫
      (orientedFunctor _ _).map j.hom) :=
    IsIso.comp_isIso' (eqToIso (oriented_coevFold_eq_stateTurn k n).symm).isIso_hom
      ((orientedFunctor _ _).mapIso j).isIso_hom
  have h : eqToHom (oriented_coevFold_eq_stateTurn k n).symm ≫
      FramedTwoCell.oriented j.hom = 𝟙 _ := rigid_oriented_stateTurn n _ hz
  rwa [eqToHom_comp_iff, Category.comp_id] at h

/-- The framed birth carried to a standard circle lies over the birth of a circle. -/
theorem heq_oriented_leftUnit_comp {n : ℤ} (j : coevFoldArrow 1 ≅ stateArrow n) :
    HEq (FramedTwoCell.oriented (leftUnit ≫ j.hom ▷ evArrow)) (circleBirth (1 : ℤˣ)) := by
  rw [← orientedFunctor_map, Functor.map_comp, orientedFunctor_map, orientedFunctor_map,
    oriented_whiskerRight_eqToHom _ _ _ (oriented_iso_coevFold j)]
  exact (comp_eqToHom_heq _ _).trans heq_oriented_leftUnit

/-- The framed death carried to a standard circle lies over the death of a circle. -/
theorem heq_oriented_comp_rightCounit {n : ℤ} (j : coevFoldArrow (-1) ≅ stateArrow n) :
    HEq (FramedTwoCell.oriented (j.inv ▷ evArrow ≫ rightCounit)) (circleDeath (1 : ℤˣ)) := by
  have h : FramedTwoCell.oriented j.inv =
      eqToHom (oriented_coevFold_eq_stateTurn (-1) n).symm :=
    congrArg Iso.inv (Iso.ext (oriented_iso_coevFold j) :
      (orientedFunctor _ _).mapIso j = eqToIso (oriented_coevFold_eq_stateTurn (-1) n))
  rw [← orientedFunctor_map, Functor.map_comp, orientedFunctor_map, orientedFunctor_map,
    oriented_whiskerRight_eqToHom _ _ _ h]
  exact (eqToHom_comp_heq _ _).trans heq_oriented_rightCounit

end CobordismLow.FramedModel
