import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingPoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingChains

/-!
# Edges of curves between folds as arrows of the curves of cells

At the one-point shape the chain of the cell of a curve over the point is the value of the functor
of that curve, and the arrow of an edge of a curve between folds is the arrow of totals of any
arrow with the edge of cells of the curve.

## Main results

* `HigherCat.Bridge.chainObj_curveVertex`
* `HigherCat.Bridge.edgeArrow_curveVertex_eq_ofFold`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open Canon (bindingShape bindingMap)
open Canon.Planar (Curve curveMap curveVertex)
open GammaFibred

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))

/-- The cell of a curve at a point is that of the curve of cells at its cell. -/
theorem toCells_curveVertex {q : SegalGamma} {b : ℕ}
    {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋b⦌} (hE : E.IsValid)
    (r : bindingShape 0 b ⟶ bindingShape 0 0)
    (hv : ∀ i : Fin 2, (bindingShape 0 b i.castSucc).len ≤ 1) (hb : b ≤ 1)
    (x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌) :
    (toCells S q 0 b).app (op ⦋0⦌) (curveVertex E hE r (1 : Fin 2) (𝟙 ⦋b⦌) hgood hv x) =
      (curveMap hE (cellMap 1 2 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))
          (cellPlace (n := 2) one_lt_two) (placeHom one_lt_two 0 b) hgood
          (cellIndexShape_len_le_one one_lt_two zero_le_one hb)).app (op ⦋0⦌)
        ((toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x) :=
  congrArg (fun φ => φ.app (op ⦋0⦌) x) (toCells_curveMap S hgood hE r hv hb)

/-- An edge arrow of a curve is the arrow of totals of any arrow between the folds with the edge
of cells of the curve. -/
theorem edgeArrow_curveVertex_eq_ofFold
    {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋1⦌}
    (hE : E.IsValid) (r : bindingShape 0 1 ⟶ bindingShape 0 0)
    (hv : ∀ i : Fin 2, (bindingShape 0 1 i.castSucc).len ≤ 1)
    {x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌} {k l : ℕ}
    {z : ((S.moritaGamma 2).obj (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))) _⦋0⦌}
    {w : ((S.moritaGamma 2).obj (toCanonGamma.obj (l : SegalGamma), op (bindingShape 0 0))) _⦋0⦌}
    (h₁ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1))
      (curveVertex E hE r (1 : Fin 2) (𝟙 ⦋1⦌) hgood hv x) = foldImage S z)
    (h₀ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0))
      (curveVertex E hE r (1 : Fin 2) (𝟙 ⦋1⦌) hgood hv x) = foldImage S w)
    {Z : (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj ((k : SegalGamma), op ⦋0⦌)}
    {W : (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj ((l : SegalGamma), op ⦋0⦌)}
    (hZ : Z = chainObj S hgood (k : SegalGamma) 0 z)
    (hW : W = chainObj S hgood (l : SegalGamma) 0 w)
    (v : Fam.fold Z ⟶ Fam.fold W)
    (hv' : HoPoint.arrow v = HoArrow.ofEdge ((edgeMap S hgood one_lt_two hE zero_le_one).app
      (op ⦋0⦌) ((toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x))) :
    edgeArrow S hgood _ h₁ h₀ =
      Mor.ofFold (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood)) v := by
  refine ofFold_congr_arrow _ _ _ v hZ.symm hW.symm ((HoPoint.arrow_congr _ _ _).trans ?_)
  exact (arrow_squareHom S hgood _ h₁ h₀).trans ((congrArg HoArrow.ofEdge
    (toCells_curveVertex S hgood hE r hv le_rfl x)).trans hv'.symm)
/-- The chain of the cell of a curve over the point is the value of its functor. -/
theorem chainObj_curveVertex {q : SegalGamma}
    {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌} (hC : C.IsValid)
    (r : bindingShape 0 0 ⟶ bindingShape 0 0)
    (hv : ∀ i : Fin 2, (bindingShape 0 0 i.castSucc).len ≤ 1)
    (x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌) :
    chainObj S hgood q 0 (curveVertex C hC r (1 : Fin 2) (𝟙 ⦋0⦌) hgood hv x) =
      (curveFun S one_le_two hgood one_pos one_lt_two hC zero_le_one).obj
        ⟨(toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x⟩ := by
  refine congrArg HoPoint.mk ((toCells_curveVertex S hgood hC r hv zero_le_one x).trans ?_)
  refine Eq.trans ?_ (constMap_app_zero_apply _ _).symm
  have h : cellMap 1 2 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    exact congrArg (cellIndexFunctor 1 3).map (Prod.ext rfl (Subsingleton.elim _ _))
  rw [h]
  rfl

end HigherCat.Bridge
