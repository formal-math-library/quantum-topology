import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.EdgeArr
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare

/-!
# Cells of paths of pinned edges

A path of pinned edges between two 1-morphisms over some labels gives an invertible cell, and
only one. Maps of labels send it to the cell of the image path.

## Main definitions and results

* `FusionFieldTheory.Boundary.IsPathCell`: the cell of a path of pinned edges.
* `FusionFieldTheory.Boundary.exists_isPathCell`, `FusionFieldTheory.Boundary.IsPathCell.eq`: it
  exists and is the only one.
* `FusionFieldTheory.Boundary.IsPathCell.labelHom`: its images under maps of labels.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

universe u

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- A path in the space of pinned edges over some labels. -/
abbrev EdgePath (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) (k : SegalGamma) : Type u :=
  Δ[1] ⟶ (pinned ((C.obj k).cells 1) _⦋1⦌) _⦋0⦌

/-- The image of a path under a map of labels. -/
abbrev EdgePath.map {k k' : SegalGamma} (P : EdgePath C k) (g : k ⟶ k') : EdgePath C k' :=
  P ≫ ((pinnedMap (cellsMap 1 (C.map g))).app (op ⦋1⦌)).app (op ⦋0⦌)

/-- A cell of the labels is the cell of a path when their arrows agree. -/
def IsPathCell {k : SegalGamma} {x y : LabelBicat hC k} {f f' : x ⟶ y} (η : f ⟶ f')
    (P : EdgePath C k) : Prop :=
  cellArrowOf hC η = (pathArrow P).map (constMap (pinned ((C.obj k).cells 1) _⦋1⦌))

/-- A path between the edges of two 1-morphisms has a cell, which is invertible. -/
theorem exists_isPathCell {k : SegalGamma} {x y : LabelBicat hC k} {f f' : x ⟶ y}
    (P : EdgePath C k) (h₀ : pathEnd P 0 = f.edge) (h₁ : pathEnd P 1 = f'.edge) :
    ∃ η : f ⟶ f', IsIso η ∧ IsPathCell η P := by
  have := ((isMarked_label hC k).isPinned.segal 1).1 0
  obtain ⟨w, hw, hpath⟩ := HoPoint.exists_isPath (hZ := (isMarked_label hC k).isPinned.segal 1)
    (pathArrow P) (p := MarkedArr.point f) (q := MarkedArr.point f') h₀ h₁
  obtain ⟨v, -, hv₁, hv₂⟩ := hpath.exists_inverse
  have : IsIso w := ⟨v, hv₁, hv₂⟩
  exact ⟨w, (isoOfCell (asIso w)).isIso_hom, hw⟩

/-- Maps of labels send the cell of a path to the cell of its image. -/
theorem IsPathCell.labelHom {k k' : SegalGamma} {g : k ⟶ k'} {x y : LabelBicat hC k}
    {a b : LabelBicat hC k'} {hx : (labelMap hC g).obj x = a} {hy : (labelMap hC g).obj y = b}
    {f f' : x ⟶ y} {η : f ⟶ f'} {P : EdgePath C k} (h : IsPathCell η P) :
    IsPathCell ((labelHom hC g hx hy).map η) (P.map g) := by
  rw [IsPathCell, cellArrowOf_labelHom, h, HoArrow.map_map, ← constMap_naturality,
    ← HoArrow.map_map, pathArrow_map]

/-- A path has at most one cell between two 1-morphisms. -/
theorem IsPathCell.eq {k : SegalGamma} {x y : LabelBicat hC k} {f f' : x ⟶ y} {η η' : f ⟶ f'}
    {P : EdgePath C k} (h : IsPathCell η P) (h' : IsPathCell η' P) : η = η' :=
  eq_of_heq (heq_of_cellArrowOf_eq hC η η' rfl rfl (h.trans h'.symm))

end FusionFieldTheory.Boundary

end
