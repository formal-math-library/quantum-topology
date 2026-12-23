/-
The sphere over the two sides.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideCurves

/-!
# The sphere over the two sides

The sheared sphere with its cut in the second direction is a triangle of oriented bordisms. Its
short sides are the squares of the lower and the upper side on the nose; its long side is the
square of the whole sphere.

## Main definitions

* `FusionFieldTheory.Extension.sphereTriangle`: the sphere with its cut.
* `FusionFieldTheory.Extension.sphereMember`: **the square of the sphere.**

## Main results

* `FusionFieldTheory.Extension.map_sphereTriangle_two`, `map_sphereTriangle_zero`: **the short
  sides are the two sides.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Values
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The intervals of the cut cell are those of the sheared sphere. -/
theorem len_cutCell (i : Fin 2) : (cellIndex 1 2 i).len = collarLen 1 i.castSucc := by
  fin_cases i <;> rfl

/-- The vertices of the cut cell, as vertices of the intervals of the sheared sphere. -/
def cutVertices (i : Fin 2) :
    Fin ((cellIndex 1 2 i).len + 1) →o Fin (collarLen 1 i.castSucc + 1) :=
  ⟨Fin.cast (congrArg (· + 1) (len_cutCell i)), fun _ _ h ↦ h⟩

/-- The sheared sphere at the cut cell, with its directions. -/
def slicedSphere :
    ((fieldBord (slicedType 2)).obj (Local.Index.mk 1 (cellIndex 1 2))) _⦋0⦌ :=
  (shearedSphere (j := 0) (halfShear 0) (abs_halfShear_lt 0)).reindex some cutVertices (𝟙 _)

/-- **The sphere with its cut.** -/
def sphereTriangle :
    ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 2))) _⦋0⦌ :=
  ((signMap 1).app _).app (op ⦋0⦌) slicedSphere

/-- **The square of the sphere.** -/
def sphereMember :
    ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  ((fieldBord (structureClassType 2 (Signs 2))).map
    (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3)))).app (op ⦋0⦌) sphereTriangle

/-- The signs are natural in the indices. -/
theorem map_signMap_app {d d' : Local.Index 2} (f : d ⟶ d')
    (x : ((fieldBord (slicedType 2)).obj d) _⦋0⦌) :
    ((fieldBord (structureClassType 2 (Signs 2))).map f).app (op ⦋0⦌)
        (((signMap 1).app d).app (op ⦋0⦌) x) =
      ((signMap 1).app d').app (op ⦋0⦌) (((fieldBord (slicedType 2)).map f).app (op ⦋0⦌) x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app ((signMap 1).naturality f) (op ⦋0⦌)) x).symm

/-- A transport of indices keeps the labels and the vertices. -/
theorem eqToHom_spec {k k' : Fin 2 → SimplexCategory}
    (e : Local.Index.mk 1 k = Local.Index.mk 1 k') :
    (∀ β, (Bridge.toCanonGamma.map (eqToHom e).1).toFun β = some β) ∧
      ∀ i x, ((((eqToHom e).2.unop i).toOrderHom x : Fin _) : ℕ) = x := by
  obtain rfl : k = k' := congrArg (fun d : Local.Index 2 ↦ d.2.unop) e
  exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The readings at the cell with one interval that agree on the vertices agree. -/
theorem map_slicedSphere (f : Local.Index.mk 1 (cellIndex 1 2) ⟶ Local.Index.mk 1 (cellIndex 1 1))
    (g : cubeCell 1 ⟶ Local.Index.mk 1 (cellIndex 1 1))
    (γ : ∀ r : Fin 2, Fin (boxLen 1 r + 1) →o Fin (collarLen 1 r.castSucc + 1))
    (hφ : ∀ β, (Bridge.toCanonGamma.map f.1).toFun β = (Bridge.toCanonGamma.map g.1).toFun β)
    (hv : ∀ i x, (cutVertices i ((f.2.unop i).toOrderHom x) : ℕ) =
      γ i ((g.2.unop i).toOrderHom x))
    {τ : ((fieldBord (slicedType 2)).obj (cubeCell 1)) _⦋0⦌}
    (hτ : (shearedSphere (j := 0) (halfShear 0) (abs_halfShear_lt 0)).reindex some γ (𝟙 _) = τ) :
    ((fieldBord (slicedType 2)).map f).app (op ⦋0⦌) slicedSphere =
      ((fieldBord (slicedType 2)).map g).app (op ⦋0⦌) τ := by
  subst hτ
  refine (fieldBord_map_apply _ _).trans ((StructuredFamily.reindex_reindex _ _ _ _ _ _ _).trans
    (Eq.trans ?_ ((fieldBord_map_apply _ _).trans
      (StructuredFamily.reindex_reindex _ _ _ _ _ _ _)).symm))
  congr 1
  · exact funext hφ
  · exact funext fun i ↦ OrderHom.ext _ _ (funext fun x ↦ Fin.ext (hv i x))

/-- **The lower short side is the lower side.** -/
theorem map_sphereTriangle_two :
    ((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3)))).app (op ⦋0⦌) sphereTriangle =
      lowerMember := by
  rw [sphereTriangle, lowerMember, map_signMap_app, map_signMap_app]
  refine congrArg _ (map_slicedSphere _ _ _ (fun β ↦ ?_) (fun i x ↦ ?_)
    (shearedSphere_reindex_lowerMaps (abs_halfShear_lt 0)))
  · exact ((eqToHom_spec cubeCell_eq_cell).1 β).symm
  · refine Eq.trans ?_ ((eqToHom_spec cubeCell_eq_cell).2 i x).symm
    fin_cases i <;> fin_cases x <;> rfl

/-- **The upper short side is the upper side.** -/
theorem map_sphereTriangle_zero :
    ((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌) sphereTriangle =
      upperMember := by
  rw [sphereTriangle, upperMember, map_signMap_app, map_signMap_app]
  refine congrArg _ (map_slicedSphere _ _ _ (fun β ↦ ?_) (fun i x ↦ ?_)
    (shearedSphere_reindex_upperMaps (abs_halfShear_lt 0)))
  · exact ((eqToHom_spec cubeCell_eq_cell).1 β).symm
  · refine Eq.trans ?_
      (congrArg (collarLen 1 i.castSucc - 1 + ·) ((eqToHom_spec cubeCell_eq_cell).2 i x)).symm
    fin_cases i <;> fin_cases x <;> rfl

end FusionFieldTheory.Extension
