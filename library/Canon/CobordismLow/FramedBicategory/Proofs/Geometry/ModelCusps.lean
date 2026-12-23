import Canon.CobordismLow.Framed.TensorFunctor
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Cusps
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelAdjunctions
import Canon.Lemmas.CobordismLow.Companions.StructureBijections

/-!
# The cusps over the structural bijections

The zigzags of the tangential elbows built with the arcs over the structural bijections of disjoint
unions are isomorphic to the identities of the two points.

## Main definitions

* `CobordismLow.FramedModel.zigzagPlusIso`, `zigzagMinusIso`: the two cusps.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.FramedModel

open FramedPoints

/-- The coevaluation as a 1-morphism of the framed bicategory. -/
abbrev coevArrow : empty ⟶ pairEnd := coev

/-- The coevaluation turned to have the negative point first. -/
abbrev coevTurnedArrow : empty ⟶ negative.disjUnion positive :=
  coevArrow ≫ FramedBordism.arcs (Bijection.braid positive negative)

/-- The positive point gets the first tag. -/
theorem toFun_rightUnit_symm_zero :
    (Bijection.rightUnit positive).symm.toFun 0 = pointTag 0 0 :=
  Bijection.toFun_of_mem _ (Finset.mem_singleton_self _)

/-- The negative point gets the second tag. -/
theorem toFun_leftUnit_symm_zero :
    (Bijection.leftUnit negative).symm.toFun 0 = pointTag 1 0 :=
  Bijection.toFun_of_mem _ (Finset.mem_singleton_self _)

/-- The zigzag of the positive point is isomorphic to the identity. -/
theorem nonempty_zigzagPlusIso :
    Nonempty ((FramedBordism.arcs (Bijection.rightUnit positive).symm : positive ⟶ _) ≫
        sumHom (𝟙 positive) coevTurnedArrow ≫
          (FramedBordism.arcs (Bijection.assoc positive negative positive).symm : _ ⟶ _) ≫
            sumHom evArrow (𝟙 positive) ≫
              (FramedBordism.arcs (Bijection.leftUnit positive) : _ ⟶ positive) ≅ 𝟙 positive) := by
  have h0 : (0 : Ambient) ∈ positive.carrier := Finset.mem_singleton_self _
  refine nonempty_cuspPlus toFun_rightUnit_symm_zero ?_ ?_
  · rw [Bijection.toFun_assoc_symm (pointTag_one_mem_iff.2 (pointTag_one_mem_iff.2 h0))]
    simp [assocInvPoint]
  · rw [Bijection.toFun_leftUnit (pointTag_one_mem_iff.2 h0), unshiftCoords_pointTag]

/-- The zigzag of the negative point is isomorphic to the identity. -/
theorem nonempty_zigzagMinusIso :
    Nonempty ((FramedBordism.arcs (Bijection.leftUnit negative).symm : negative ⟶ _) ≫
        sumHom coevTurnedArrow (𝟙 negative) ≫
          (FramedBordism.arcs (Bijection.assoc negative positive negative) : _ ⟶ _) ≫
            sumHom (𝟙 negative) evArrow ≫
              (FramedBordism.arcs (Bijection.rightUnit negative) : _ ⟶ negative) ≅ 𝟙 negative) := by
  have h0 : (0 : Ambient) ∈ negative.carrier := Finset.mem_singleton_self _
  refine nonempty_cuspMinus toFun_leftUnit_symm_zero ?_ ?_
  · rw [Bijection.toFun_assoc (pointTag_zero_mem_iff.2 (pointTag_zero_mem_iff.2 h0))]
    simp [assocPoint]
  · rw [Bijection.toFun_rightUnit (pointTag_zero_mem_iff.2 h0), unshiftCoords_pointTag]

/-- The cusp of the positive point over the structural bijections. -/
def zigzagPlusIso := nonempty_zigzagPlusIso.some

/-- The cusp of the negative point over the structural bijections. -/
def zigzagMinusIso := nonempty_zigzagMinusIso.some

end CobordismLow.FramedModel
