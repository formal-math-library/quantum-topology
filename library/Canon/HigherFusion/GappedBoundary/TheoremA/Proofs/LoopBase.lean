/-
The loop category of an object of the fully dualizable part depends only on the object of `C`
below it.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.LoopModel
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.Lemmas.FurtherNotions.LoopBraiding.Grids

/-!
# The base of a loop category

The levels of the fully dualizable part are unions of path components, so objects of the part
over one object of `C` are equivalent in the part. Along a path between two objects the category
of double loops is carried over, the multiples by scalars included.

* `HigherFusion.FusEmbedding.isEquivalentObj_of_isObjLift`: objects over one object.
* `HigherFusion.FusEmbedding.IsLoopCategory.of_isEquivalentObj`: loop categories along
  equivalences.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Objects of the part with equivalent images in `C` are equivalent in the part. -/
theorem isEquivalentObj_of_objMap {x y : (E.part.obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (C.obj (1 : ℕ)) (objMap (E.partι.app (1 : ℕ)) x)
      (objMap (E.partι.app (1 : ℕ)) y)) :
    IsEquivalentObj (E.part.obj (1 : ℕ)) x y := by
  have hi := isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ) (op (zeroIndex 3))
  have hC := E.isPart.1.2 (1 : ℕ)
  have := hC.2.1 (zeroIndex 3)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hC _ _).1 h)
  obtain ⟨a, ha⟩ := hi.mem_range e.edge (SimplexCategory.δ 1) (e.src_eq.symm ▸ ⟨x, rfl⟩)
  have hv : ∀ (j : Fin 2) (z : (E.part.obj (1 : ℕ)).Obj),
      ((C.obj (1 : ℕ)).obj (op (zeroIndex 3))).map (SimplexCategory.δ j).op e.edge =
        objMap (E.partι.app (1 : ℕ)) z →
      ((E.part.obj (1 : ℕ)).obj (op (zeroIndex 3))).map (SimplexCategory.δ j).op a = z :=
    fun j z hz =>
      hi.injective _ (((NatTrans.naturality_apply _ _ a).trans (congrArg _ ha)).trans hz)
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (E.part_complete.2 (1 : ℕ)) x y).2
    (SSet.π₀.sound ⟨a, hv 1 x e.src_eq, hv 0 y e.tgt_eq⟩)

/-- Objects of the part over one object of `C` are equivalent in the part. -/
theorem isEquivalentObj_of_isObjLift {x y : (E.part.obj (1 : ℕ)).Obj} {x' : (C.obj (1 : ℕ)).Obj}
    (hx : E.IsObjLift x x') (hy : E.IsObjLift y x') :
    IsEquivalentObj (E.part.obj (1 : ℕ)) x y :=
  E.isEquivalentObj_of_objMap
    (isEquivalentObj_trans_of_isCompleteNFoldSegal (E.isPart.1.2 _) hx (isEquivalentObj_symm hy))

variable {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- **Loop categories along equivalences**, the linear structure included. -/
theorem IsLoopCategory.of_isEquivalentObj {x y : (E.part.obj (1 : ℕ)).Obj}
    (e : IsEquivalentObj (E.part.obj (1 : ℕ)) x y) (h : E.IsLoopCategory B x) :
    E.IsLoopCategory B y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d', hd'⟩ := exists_linear_loopComparisons E.part_complete
    (fun z {_} φ => E.IsUnitScalar z φ) e (Supplements.toGridComparisons c) hc
  exact ⟨d'.toLoopComparisons (E.part_complete.2 _), hd'⟩

end FusEmbedding

end HigherFusion
