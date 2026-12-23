import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingCellMaps
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurveFunctors
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GroundPoints

/-!
# Curves at pairs of short indices as curves of cells

At `([0], [b], [0])` the cell of a curve over a point is, under the identification with cells of
degree one in two directions, the cell of the curve of cells over the point.

## Main results

* `HigherCat.Bridge.toCells_curveMap`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open Canon (bindingShape bindingMap)
open Canon.Planar (Curve curveMap curveMap_natural)
open GammaFibred

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))

/-- Indices into the one-point shape are unique. -/
theorem hom_bindingShape_zero_ext {v : Canon.MultiSimplex 3} (f g : v ⟶ bindingShape 0 0) :
    f = g :=
  funext fun i => match i with
  | 0 => Subsingleton.elim (α := v 0 ⟶ ⦋0⦌) _ _
  | 1 => Subsingleton.elim (α := v 1 ⟶ ⦋0⦌) _ _
  | 2 => Subsingleton.elim (α := v 2 ⟶ ⦋0⦌) _ _

/-- The cell of a curve at a pair of short indices is that of the curve of cells. -/
theorem toCells_curveMap {q : SegalGamma} {b : ℕ}
    {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋b⦌} (hE : E.IsValid)
    (r : bindingShape 0 b ⟶ bindingShape 0 0)
    (hv : ∀ i : Fin 2, (bindingShape 0 b i.castSucc).len ≤ 1) (hb : b ≤ 1) :
    curveMap hE r (1 : Fin 2) (𝟙 ⦋b⦌) hgood hv ≫ toCells S q 0 b =
      toCells S ((1 : ℕ) : SegalGamma) 0 0 ≫
        curveMap hE (cellMap 1 2 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))
          (cellPlace (n := 2) one_lt_two) (placeHom one_lt_two 0 b) hgood
          (cellIndexShape_len_le_one one_lt_two zero_le_one hb) := by
  have e₁ := curveMap_natural (S := S) (g₀ := 𝟙 (bindingShape 0 0)) hE hE
    (Canon.Planar.Curve.Restricts.refl E) r (1 : Fin 2) (𝟙 ⦋b⦌) (cellShapeHom 0 b)
    (placeHom one_lt_two 0 b) (show placeHom one_lt_two 0 b ≫ 𝟙 ⦋b⦌ =
      cellShapeHom 0 b (1 : Fin 2).castSucc ≫ 𝟙 ⦋b⦌ from rfl) rfl hgood hv (cellIndexShape_len_le_one one_lt_two zero_le_one hb)
  have e₂ := curveMap_natural (S := S) (g₀ := cellShapeHom 0 0) hE hE
    (Canon.Planar.Curve.Restricts.refl E) (cellMap 1 2 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))
    (cellPlace (n := 2) one_lt_two) (placeHom one_lt_two 0 b) (𝟙 (cellIndexShape 1 2 0 b))
    (placeHom one_lt_two 0 b) ((Category.comp_id _).trans (Category.id_comp _).symm) rfl hgood
    (cellIndexShape_len_le_one one_lt_two zero_le_one hb)
    (cellIndexShape_len_le_one one_lt_two zero_le_one hb)
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (bindingShape 0 0)).op :
      (Canon.SegalGamma.mk 1, op (bindingShape 0 0)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp] at e₁
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (cellIndexShape 1 2 0 b)).op :
      (toCanonGamma.obj q, op (cellIndexShape 1 2 0 b)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.comp_id] at e₂
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  congr 1
  exact hom_bindingShape_zero_ext _ _

end HigherCat.Bridge
