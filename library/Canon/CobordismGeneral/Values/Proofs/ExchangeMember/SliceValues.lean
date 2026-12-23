import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.PlanarPoints
import Canon.CobordismGeneral.Values.Proofs.Instances.CornerReading

/-!
# Values of planar models read in the last two directions

A planar model at a level over an edge of the first of the last three directions has as value,
read in the last two, the value of the theory at the slice index on its simplex of bordisms.  So
where a map of a part, read in the edge, has that simplex as value on a cell, the value of the
model is the value of the restricted theory on that cell.

## Main results

* `CobordismGeneral.Exchange.sliceIso_hom_app`: the change of indices.
* `CobordismGeneral.Exchange.sliceIso_planarValue`: the values read in the slice.
* `CobordismGeneral.Exchange.sliceIso_planarValue_eq_cellValue`: **values on the cells of a part.**
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree fixIndex consIndex toEdge cubePart)

noncomputable section

namespace CobordismGeneral.Exchange

/-- The index of a level over an edge is that of a cell of the slice. -/
theorem tripleIndex_eq (b e : SimplexCategory) :
    Local.Index.mk 1 (tripleVec ⦋1⦌ b e) =
      (fixIndex (.mk 1) 2).obj (Local.Index.mk 1 ((cellIndexFunctor 1 2).obj (b, e))) :=
  congrArg (Local.Index.mk 1) (Functor.congr_obj cellIndexFunctor_sectR_replace (b, e))

/-- Renaming the indices of the cells is a change of indices. -/
theorem map_eqToHom_sectR (Z : Local.Diagram 3) {k k' : Fin 3 → SimplexCategory} (e : k' = k) :
    ((Functor.curry.obj Z).obj (1 : ℕ)).map (eqToHom e).op =
      Z.map (eqToHom (congrArg (Local.Index.mk 1) e.symm)) := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, op_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- The identification of the slice changes indices. -/
theorem sliceIso_hom_app (Z : Local.Diagram 3) (b e : SimplexCategory) :
    ((sliceIso Z).hom.app (op b)).app (op e) = Z.map (eqToHom (tripleIndex_eq b e)) := by
  refine Eq.trans ?_ (map_eqToHom_sectR Z
    (Functor.congr_obj cellIndexFunctor_sectR_replace (b, e)).symm)
  refine congrArg ((Functor.curry.obj Z).obj (1 : ℕ)).map (Quiver.Hom.unop_inj ?_)
  simp only [NatIso.op_hom, Iso.symm_hom, NatTrans.op_app, eqToHom_app, Quiver.Hom.unop_op,
    eqToIso.inv]

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {b e : ℕ}
  {D : MovingGrid P (levelLens j ⦋1⦌ ⦋b⦌ ⦋e⦌)} {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))}
  {Q : CriticalData (j + 2 + 1) → Prop} {Z : Local.Diagram (j + 3)}
  (y : (criticalSub Q).toDiagram ⟶ Z)

/-- The index of a level over an edge, read in the slice. -/
theorem levelSliceIndex_eq (b e : ℕ) :
    Local.Index.mk 1 (levelVector j ⦋1⦌ ⦋b⦌ ⦋e⦌) =
      (fixIndex (.mk 1) 2 ⋙ lastThree j).obj
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex b e)) :=
  (levelIndex_eq j _).trans (congrArg (lastThree j).obj (tripleIndex_eq ⦋b⦌ ⦋e⦌))

/-- **The value of a planar model over an edge**, read in the last two directions. -/
theorem sliceIso_planarValue (h : IsPlanarModel D q B) (hQ : HasPlanarCriticalPoints h tag Q)
    (p : P) :
    imageAt (sliceIso (lastThree j ⋙ Z)).hom
        (SSet.yonedaEquiv (parameterPoint p ≫ planarValue y h hQ)) =
      (y.app ((fixIndex (.mk 1) 2 ⋙ lastThree j).obj
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex b e)))).app (op ⦋0⦌)
        (((criticalSub Q).toDiagram.map (eqToHom (levelSliceIndex_eq b e))).app (op ⦋0⦌)
          ((planarMembers (k := levelVector j ⦋1⦌ ⦋b⦌ ⦋e⦌) h tag hQ).app (op ⦋0⦌)
            (SSet.yonedaEquiv (parameterPoint p)))) := by
  have key : ∀ {d d' : Local.Index (j + 3)} {d₀ d₁ : Local.Index 3} (e₁ : d = (lastThree j).obj d₀)
      (e₂ : d₀ = d₁) (e₃ : (lastThree j).obj d₁ = d') (e₄ : d = d'),
      ((y.app d ≫ Z.map (eqToHom e₁)) ≫ Z.map ((lastThree j).map (eqToHom e₂))) ≫
          Z.map (eqToHom e₃) = (criticalSub Q).toDiagram.map (eqToHom e₄) ≫ y.app d' := by
    intro d d' d₀ d₁ e₁ e₂ e₃ e₄
    subst e₂ e₃ e₁
    simp
  refine (congrArg (fun t => (t.app (op ⦋0⦌)) (SSet.yonedaEquiv (parameterPoint p ≫
    planarValue y h hQ))) (sliceIso_hom_app (lastThree j ⋙ Z) ⦋b⦌ ⦋e⦌)).trans ?_
  refine (congrArg (((lastThree j ⋙ Z).map (eqToHom (tripleIndex_eq ⦋b⦌ ⦋e⦌))).app (op ⦋0⦌))
    (SSet.yonedaEquiv_comp _ _)).trans ?_
  have := congrArg (fun t => t.app (op ⦋0⦌)
      ((planarMembers (k := levelVector j ⦋1⦌ ⦋b⦌ ⦋e⦌) h tag hQ).app (op ⦋0⦌)
        (SSet.yonedaEquiv (parameterPoint p))))
    (key (levelIndex_eq j (tripleVec ⦋1⦌ ⦋b⦌ ⦋e⦌)) (tripleIndex_eq ⦋b⦌ ⦋e⦌) rfl
      (levelSliceIndex_eq b e))
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at this
  exact this

/-- **Values on the cells of a part.** Where a map of a part read in the edge has the simplex of
a planar model as value, the value of the model is that of the restricted theory on the cell. -/
theorem sliceIso_planarValue_eq_cellValue (h : IsPlanarModel D q B)
    (hQ : HasPlanarCriticalPoints h tag Q) (p : P)
    {s : LowerSet (Local.Face 1 Local.pairIndex)}
    (v : cubePart (j + 1) s ⟶ (criticalSub Q).toDiagram) (α : ⦋b⦌ ⟶ ⦋3⦌) (β : ⦋e⦌ ⟶ ⦋2⦌)
    (hs : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex b e))
      (pairFace α β) ∈ s)
    (hv : ((toEdge j v).app (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex b e))).app (op ⦋0⦌)
        ⟨pairFace α β, hs⟩ =
      ((criticalSub Q).toDiagram.map (eqToHom (levelSliceIndex_eq b e))).app (op ⦋0⦌)
        ((planarMembers (k := levelVector j ⦋1⦌ ⦋b⦌ ⦋e⦌) h tag hQ).app (op ⦋0⦌)
          (SSet.yonedaEquiv (parameterPoint p)))) :
    imageAt (sliceIso (lastThree j ⋙ Z)).hom
        (SSet.yonedaEquiv (parameterPoint p ≫ planarValue y h hQ)) =
      cellValue ((Canon.mapSpace.precomp (toEdge j v)
          (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app (op ⦋0⦌)
        (Canon.mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) y)))) α β hs := by
  rw [sliceIso_planarValue, ← hv, cellValue, Canon.mapSpace.precomp_ofHom]
  rfl

end CobordismGeneral.Exchange
