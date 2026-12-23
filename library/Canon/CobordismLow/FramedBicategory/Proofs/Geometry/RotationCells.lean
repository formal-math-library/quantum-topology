import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcClasses
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Rotation
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.RotationNatural
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles

/-!
# The class of a uniform turning as a composite of two whiskered classes

In the bicategory of framed bordisms the uniform turning of `c ≫ line ≫ e` through `k` turns is
`c ◁ i` followed by `j ▷ e`, for classes `i` and `j` between bordisms without new circles whose
oriented classes are identifications of oriented bordisms.

## Main results

* `CobordismLow.FramedBordism.exists_rotationHom_eq`.
* `CobordismLow.FramedBordism.exists_rotationHom_comp_eq`: the same for `c ≫ e`, read through an
  isomorphism of `line ≫ e` with `e`.
-/

open CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedBordism

variable {X Y Z : FramedPoints}

/-- The oriented bordism of turned lines is the straight one. -/
theorem oriented_turnedLine (Y : FramedPoints) (k : ℤ) :
    (turnedLine Y k).oriented = (cylinder Y 1 zero_le_one).oriented :=
  oriented_rotate _ _ _

/-- The uniform turning of `c ≫ line ≫ e` is a whiskering of a class from the line to turned
lines, both followed by `e`, then one of a class back, both after `c`; the oriented classes of
the two are identifications. -/
theorem exists_rotationHom_eq (hX : X.carrier = ∅) (hZ : Z.carrier = ∅) (c : X ⟶ Y) (e : Y ⟶ Z)
    (k : ℤ) :
    ∃ (i : (cylinder Y 1 zero_le_one : Y ⟶ Y) ≫ e ⟶ (turnedLine Y k : Y ⟶ Y) ≫ e)
      (j : c ≫ (turnedLine Y k : Y ⟶ Y) ⟶ c ≫ (cylinder Y 1 zero_le_one : Y ⟶ Y))
      (hi : FramedBordism.oriented ((cylinder Y 1 zero_le_one).comp e) =
        FramedBordism.oriented ((turnedLine Y k).comp e))
      (hj : FramedBordism.oriented (FramedBordism.comp c (turnedLine Y k)) =
        FramedBordism.oriented (FramedBordism.comp c (cylinder Y 1 zero_le_one))),
      FramedTwoCell.oriented i = eqToHom hi ∧ FramedTwoCell.oriented j = eqToHom hj ∧
        rotationHom hX hZ (c ≫ (cylinder Y 1 zero_le_one : Y ⟶ Y) ≫ e) k =
          c ◁ i ≫ (α_ c (turnedLine Y k : Y ⟶ Y) e).inv ≫ j ▷ e ≫
            (α_ c (cylinder Y 1 zero_le_one : Y ⟶ Y) e).hom := by
  obtain ⟨i, j, A, B, U, hi, hj, hA, hB, hU, hE⟩ := exists_rotation_decomposition hX hZ c e k
  have ei : ((cylinder Y 1 zero_le_one).comp e).oriented =
      ((turnedLine Y k).comp e).oriented := by
    rw [oriented_comp, oriented_comp, oriented_turnedLine]
  have ej : (FramedBordism.comp c (turnedLine Y k)).oriented =
      (FramedBordism.comp c (cylinder Y 1 zero_le_one)).oriented := by
    rw [oriented_comp, oriented_comp, oriented_turnedLine]
  refine ⟨FramedTwoCell.mk i, FramedTwoCell.mk j, ei, ej,
    FramedTwoCell.oriented_mk_eq_eqToHom ei ?_, FramedTwoCell.oriented_mk_eq_eqToHom ej ?_, ?_⟩
  · rw [hi]
    exact orientation_turningSurface _ _
  · rw [hj, orientation_turningSurface, ← cylinder_oriented, ← ej, cylinder_oriented]
  · change rotationHom hX hZ (c.comp ((cylinder Y 1 zero_le_one).comp e)) k =
      (FramedTwoCell.whiskerLeft c (FramedTwoCell.mk i) :
          c.comp ((cylinder Y 1 zero_le_one).comp e) ⟶ c.comp ((turnedLine Y k).comp e)) ≫
        eqToHom (c.comp_assoc (turnedLine Y k) e).symm ≫
          (FramedTwoCell.whiskerRight (FramedTwoCell.mk j) e :
            (c.comp (turnedLine Y k)).comp e ⟶ (c.comp (cylinder Y 1 zero_le_one)).comp e) ≫
          eqToHom (c.comp_assoc (cylinder Y 1 zero_le_one) e)
    rw [FramedTwoCell.whiskerLeft_mk hA, FramedTwoCell.whiskerRight_mk hB,
      ← FramedTwoCell.mk_eq_eqToHom_comp (U := B.copy (c.comp_assoc _ e) (c.comp_assoc _ e))
        (c.comp_assoc _ e).symm (c.comp_assoc _ e)
        (by rw [FramedTwoBordism.copy_toSurface]; exact FramedSurface.IsEquivalent.refl _)]
    exact (FramedTwoCell.mk_eq_mk_iff.2 hE).symm.trans (FramedTwoCell.vcomp_mk hU).symm

/-- Through an isomorphism of `line ≫ e` with `e`, every uniform turning of `c ≫ e` is made of
whiskerings of classes over identifications. -/
theorem exists_rotationHom_comp_eq (hX : X.carrier = ∅) (hZ : Z.carrier = ∅) (c : X ⟶ Y)
    (e : Y ⟶ Z) (k : ℤ) (ψ : (cylinder Y 1 zero_le_one : Y ⟶ Y) ≫ e ≅ e) :
    ∃ (i : (cylinder Y 1 zero_le_one : Y ⟶ Y) ≫ e ⟶ (turnedLine Y k : Y ⟶ Y) ≫ e)
      (j : c ≫ (turnedLine Y k : Y ⟶ Y) ⟶ c ≫ (cylinder Y 1 zero_le_one : Y ⟶ Y))
      (hi : FramedBordism.oriented ((cylinder Y 1 zero_le_one).comp e) =
        FramedBordism.oriented ((turnedLine Y k).comp e))
      (hj : FramedBordism.oriented (FramedBordism.comp c (turnedLine Y k)) =
        FramedBordism.oriented (FramedBordism.comp c (cylinder Y 1 zero_le_one))),
      FramedTwoCell.oriented i = eqToHom hi ∧ FramedTwoCell.oriented j = eqToHom hj ∧
        rotationHom hX hZ (c ≫ e) k =
          c ◁ (ψ.inv ≫ i) ≫ (α_ c (turnedLine Y k : Y ⟶ Y) e).inv ≫ j ▷ e ≫
            (α_ c (cylinder Y 1 zero_le_one : Y ⟶ Y) e).hom ≫ c ◁ ψ.hom := by
  obtain ⟨i, j, hi, hj, hi', hj', h⟩ := exists_rotationHom_eq hX hZ c e k
  refine ⟨i, j, hi, hj, hi', hj', ?_⟩
  rw [← cancel_epi (c ◁ ψ.hom)]
  refine (rotationHom_comp hX hZ k (c ◁ ψ.hom)).symm.trans ?_
  simp [h]

end FramedBordism

end CobordismLow
