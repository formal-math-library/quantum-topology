import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitSlab
import Canon.CobordismLow.Powers.Proofs.Completeness

/-!
# The old data of a cancelling pair with a unit

A map out of the data outside the upper left box of a configuration is a unit configuration when
its lower slab carries the unit of an adjunction between the last two edges of the middle level
and its upper right box is invertible.  The chosen components of the old data are those of unit
configurations.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.IsUnitConfiguration`, with `IsUnitConfiguration.postcomp`.
* `CobordismLow.Local.adjunctionClasses`: the chosen components.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

/-- A face with given vertices avoids a box when it misses one of its vertices. -/
theorem pairFace_mem_avoiding {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} {s : Finset (Fin 4)}
    {t : Finset (Fin 3)}
    (h : (∃ x ∈ s, ∀ q, α.toOrderHom q ≠ x) ∨ ∃ x ∈ t, ∀ q, β.toOrderHom q ≠ x) :
    Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈
      Local.avoiding (k := Local.pairIndex) s t := by
  rintro ⟨-, hs, ht⟩
  obtain ⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩ := h
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hs hx)
    exact hx' q hq
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (ht hx)
    exact hx' q hq

/-- A face of the configuration lies in the data outside the upper left box when it misses a
vertex of that box, of the long box and of the long box of the upper slab. -/
theorem pairFace_mem_old {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.pairRegion)
    (h₁ : (∃ x ∈ ({0, 3} : Finset (Fin 4)), ∀ q, α.toOrderHom q ≠ x) ∨
      ∃ x ∈ ({1, 2} : Finset (Fin 3)), ∀ q, β.toOrderHom q ≠ x)
    (h₂ : (∃ x ∈ ({0, 3} : Finset (Fin 4)), ∀ q, α.toOrderHom q ≠ x) ∨
      ∃ x ∈ ({0, 2} : Finset (Fin 3)), ∀ q, β.toOrderHom q ≠ x)
    (h₃ : (∃ x ∈ ({0, 2} : Finset (Fin 4)), ∀ q, α.toOrderHom q ≠ x) ∨
      ∃ x ∈ ({1, 2} : Finset (Fin 3)), ∀ q, β.toOrderHom q ≠ x) :
    Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.pairOld :=
  ⟨⟨⟨h, pairFace_mem_avoiding h₁⟩, pairFace_mem_avoiding h₂⟩, pairFace_mem_avoiding h₃⟩

section Values

variable {Z Z' : Local.Diagram 2} (y : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌)

/-- The lower slab of a map out of the old data. -/
noncomputable def oldLowerSlab : (((diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide))
    (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))

/-- The middle level of a map out of the old data. -/
noncomputable def oldMiddle : levelPoint (diagramCells Z) 3 :=
  cellValue y (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))

/-- The upper right box of a map out of the old data. -/
noncomputable def oldRightBox : HoArrow ((diagramCells Z) _⦋1⦌) :=
  HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (0 : Fin 3))
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))

variable (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- The lower slab carries the unit of an adjunction between the last two edges of the middle
level, its first side being invertible, and the upper right box is invertible. -/
def IsUnitConfiguration : Prop :=
  IsUnitSlab (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
    (oldLowerSlab y) (oldMiddle y) ∧ (oldRightBox y).IsIso

/-- The map of cells of a map of diagrams. -/
noncomputable abbrev diagramCellsMap (φ : Z ⟶ Z') : diagramCells Z ⟶ diagramCells Z' :=
  cellsMap 1 ((Functor.curry.map φ).app (1 : ℕ))

variable {y hZ}

/-- Maps of diagrams keep unit configurations. -/
theorem IsUnitConfiguration.postcomp (h : IsUnitConfiguration y hZ) (φ : Z ⟶ Z')
    (hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')) :
    IsUnitConfiguration ((mapSpace.postcomp _ φ).app _ y) hZ' := by
  refine ⟨?_, ?_⟩
  · have := h.1.map (diagramCellsMap φ) (isSegalSpace_cells_row hZ' (1 : ℕ))
      (isSegalSpace_cells_column hZ' (1 : ℕ))
    exact this
  · have := h.2.map ((diagramCellsMap φ).app (op ⦋1⦌))
    rw [oldRightBox, HoArrow.map_ofEdge] at this
    exact this

end Values

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Local

open DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The components of maps out of the old data of a pair with a unit configuration among their
maps. -/
def adjunctionClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (part pairOld).toDiagram (model C))) :=
  {c | ∃ o, SSet.π₀.mk o = c ∧ IsUnitConfiguration o (isSymmetricMonoidalComplete_curry_model hC)}

end CobordismLow.Local
