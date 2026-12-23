import Canon.HigherFusion.Ribbon.Proofs.ColumnComparisons
import Canon.HigherFusion.Ribbon.Proofs.TruncationFree
import Canon.HigherFusion.Ribbon.Proofs.TwistClause

/-!
# The truncation of the ribbon category presented by tangles

In the ribbon category presented by tangles the truncation is the free ribbon category on the
framed point, once the products at vertices, an equivalence to framed tangles and the word of the
point are given.

## Main results

* `HigherFusion.nonempty_iso_endWord`: the word at a value on the cell of one point.
* `HigherFusion.exists_truncation_of_columnProducts`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Labels

universe v u

noncomputable section

namespace HigherFusion

variable {C : RotatedPictureExtension} (i : OrientedTang ⟶ C.Y)

/-- The map of the objects of the column carries the values at the cell of one point. -/
theorem squareColumn_comp_tensorMap :
    squareColumn ≫ ((Ribbon.tensorMap i ⦋1⦌).app (op ⦋1⦌)).app (op (zeroIndex 1)) =
      i.app (op squareIndex) ≫ C.squareObjects := by
  change OrientedTang.map _ ≫ 𝟙 _ ≫ (OrientedTang.map _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ i.app _ =
    _ ≫ C.Y.map _
  simp only [Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (i.naturality _)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.app _)
    ((OrientedTang.map_comp _ _).symm.trans (congrArg OrientedTang.map ?_)))
  refine Quiver.Hom.unop_inj (funext fun a => ?_)
  have key : ∀ {k k' : Fin 3 → SimplexCategory} (e : k = k') (b : Fin 3) (z : Fin ((k b).len + 1)),
      ((eqToHom e b).toOrderHom z : ℕ) = z := by
    rintro k k' rfl b z
    rfl
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z => Fin.ext ?_))
  refine Eq.trans ?_ (key RotatedPictureExtension.toIndex_squareBox.symm a z).symm
  refine (key columnIndex_squareIndex a _).trans ?_
  fin_cases a <;> rfl

variable {i} {j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G}
  {w : coherentNat (parameterDiagram boxParam labelledValues)
    (BoxCell.toIndex.op ⋙ C.Y) _⦋0⦌}
  (hw : SSet.π₀.mk
      ((coherentNat.precomp tangleValues (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) =
    SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft BoxCell.toIndex.op i)))
  (hv : SSet.π₀.mk
      ((coherentNat.precomp (cutDiagram ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
    SSet.π₀.mk ((coherentNat.precomp aroundInclusion
      (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w))
  {G : BraidedTruncation C.Y ⥤ TangleB.FT}
  (R : Ribbon.Presented (Ribbon.tensorMap i ⦋1⦌) Ribbon.tensorData G)

include hw hv R in
/-- **The word at a value on the cell of one point** is that of the reading of the tangles. -/
theorem nonempty_iso_endWord (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    Nonempty (G.obj (C.objectClass ((j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) x))
      ≅ Ribbon.endWord (squareColumn.app (op ⦋0⦌)
        ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x))) := by
  obtain ⟨p, -⟩ := exists_endHom_eq_turnReading hw hv x
  exact ⟨G.mapIso p.symm ≪≫ R.value (congrArg hoCat.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (squareColumn_comp_tensorMap i) (op ⦋0⦌))
      ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x))).symm⟩

include hw hv R in
/-- **The truncation of the category presented by tangles** is the free ribbon category on the
framed point. -/
theorem exists_truncation_of_columnProducts (hj : ∀ J, IsWeakEquivalence (j.app J))
    (hi : ∀ K, IsWeakEquivalence (i.app K)) [G.IsEquivalence] (V : Ribbon.ColumnProducts)
    (hpoint : Nonempty (Ribbon.endWord (squareColumn.app (op ⦋0⦌)
      ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) OrientedTang.onCells.point)) ≅
        TangleB.FT.of [false])) :
    ∃ (_ : MonoidalCategory (BraidedTruncation C.Y))
      (_ : BraidedCategory (BraidedTruncation C.Y))
      (_ : RigidCategory (BraidedTruncation C.Y))
      (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
      Nonempty (C.FullTurnTwistComparisons θ) ∧
      IsFreeRibbonOn.{v, u} θ (C.objectClass
        ((j.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌) OrientedTang.onCells.point)) ∧
      ∃ (F : TangleB.FT ⥤ BraidedTruncation C.Y) (_ : F.Braided),
        F.IsEquivalence ∧ TensorCat.IsRibbonFunctor F TangleB.FT.twist θ ∧
          Nonempty (F.obj ([false] : List Bool) ≅ C.objectClass
            ((j.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌) OrientedTang.onCells.point)) := by
  obtain ⟨A⟩ := V.nonempty_alongComparisons hi C.isPresentation.1 R
  obtain ⟨c⟩ := hpoint
  exact exists_truncation_isFreeRibbonOn C G A
    (map_endHom_comp_twist_of_levelData G hj hw hv _ (squareColumn_comp_tensorMap i) R.reading
      R.map_pathMor) _ ((nonempty_iso_endWord hw hv R OrientedTang.onCells.point).some ≪≫ c)

end HigherFusion

end
