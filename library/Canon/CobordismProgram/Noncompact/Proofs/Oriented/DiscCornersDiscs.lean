import Canon.CobordismProgram.CalabiYau
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersShape
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OneDimensionalReversed
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.StructureTransfer

/-!
# The indices of round discs and cuts in the corner

Read backwards in the last time, a round disc is a square and a cut of its circle is a triangle
on the upper side of it.  These are their indices among those of the corner.

## Main definitions

* `CobordismProgram.Oriented.boxIndexHom`, `topIndexHom`: a disc as a square, a cut as a triangle.

## Main results

* `CobordismProgram.Oriented.discFace_apply`: the circle of a disc.
-/

open CategoryTheory Simplicial Opposite Bundle
open Canon.Bordism
open HigherCat hiding cellIndex
open HigherBord
open CobordismLow
open CobordismLow.Local (Index)
open CobordismLow.DimensionTwo.DualPart (cellIndex)

noncomputable section

namespace CobordismProgram.Oriented

/-- The top of the shape of a 2-morphism as the index of a square. -/
def boxIndexHom : cellTop ⟶ Index.mk 1 (cellIndex 1 1) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋1⦌)

/-- A cut edge in one direction as the index of a triangle. -/
def topIndexHom : lowIndex.obj ((1 : ℕ), op fun _ ↦ ⦋2⦌) ⟶ Index.mk 1 (cellIndex 2 0) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 ⦋2⦌
    | 1 => 𝟙 ⦋0⦌)

/-- An edge in one direction as the index of an edge. -/
def edgeIndexHom : lowIndex.obj ((1 : ℕ), op fun _ ↦ ⦋1⦌) ⟶ Index.mk 1 (cellIndex 1 0) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋0⦌)

/-- Natural transformations of diagrams commute with maps. -/
theorem app_map_apply {A B : Local.Diagram 2} (η : A ⟶ B) {d d' : Index 2} (u : d ⟶ d')
    {L : SimplexCategoryᵒᵖ} (x : (A.obj d).obj L) :
    (η.app d').app L ((A.map u).app L x) = (B.map u).app L ((η.app d).app L x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality u) L) x

/-- Equal composites of indices act equally. -/
theorem map_map_of_eq (F : Local.Diagram 2) {d d₁ d₂ d' : Index 2} {f : d ⟶ d₁} {g : d₁ ⟶ d'}
    {f' : d ⟶ d₂} {g' : d₂ ⟶ d'} (h : f ≫ g = f' ≫ g') {L : SimplexCategoryᵒᵖ}
    (x : (F.obj d).obj L) :
    (F.map g).app L ((F.map f).app L x) = (F.map g').app L ((F.map f').app L x) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← F.map_comp, ← F.map_comp, h]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {L : SimplexCategoryᵒᵖ}

/-- The circle of a disc is its face at the lower height. -/
theorem discFace_apply (k : (roundDiscs E : SSet.{0}).obj L) :
    ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app L k =
      ((Functor.uncurry.obj (ncPart E)).map
        (topHom (some 0, ⟨(1, none), Or.inl rfl⟩))).app L k.1 := by
  show ((Functor.uncurry.obj (ncPart E)).map (𝟙 _)).app L _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

end CobordismProgram.Oriented

end
