import Canon.CobordismLurie.HomotopyBicategory.Proofs.DiagramHomEquivalence
import Canon.CobordismLurie.HomotopyBicategory.Proofs.DiagramUnits
import Canon.CobordismLurie.HomotopyBicategory.Proofs.EdgeImage
import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedPseudofunctor
import Canon.CobordismLurie.HomotopyBicategory.Proofs.SimplexRealisation

/-!
# The homotopy 2-category and the bicategory of the pinned cells

The homotopy 2-category of an n-fold Segal space is biequivalent to the homotopy bicategory of
the pinned space of its cells of 1- and 2-morphisms: the comparison pseudofunctor is an
equivalence on every category of morphisms and bijective on objects up to marks. For a complete
space a 1-morphism then has an adjoint in the homotopy 2-category exactly when the 1-morphism
under it has one given by a 4-simplex.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.cellsReading`, `cellsComparison`
* `CobordismLurie.HomotopyBicategory.isEquivalence_hom_cellsComparison`
* `CobordismLurie.HomotopyBicategory.exists_leftAdjoint_iff_isAdjointPair`,
  `exists_rightAdjoint_iff_isAdjointPair`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

include hX in
/-- The pinned space of the cells of 1- and 2-morphisms is marked by the objects. -/
theorem isMarked_pinnedCells : IsMarked (pinnedMark (X.cells 1)) :=
  isMarked_pinned (isSegalSpace_cellsOne_row hX) (isSegalSpace_cellsOne_column hX)

/-- The diagram of simplices over objects, read in the pinned cells. -/
noncomputable def cellsReading :
    DiagramReading (simplexDiagram hX).toFunctor (isMarked_pinnedCells hX) where
  mark a := ⟨cellMark X a⟩
  real s := simplexReal (hrows := isSegalSpace_cellsOne_row hX)
    (hcols := isSegalSpace_cellsOne_column hX) X s (isSegalSpace_simplexSpace hX s.vert)
  natural f := simplexReal_map X f (isSegalSpace_simplexSpace hX _)
    (isSegalSpace_simplexSpace hX _)
  marks s x i := markAt_simplexReal (hrows := isSegalSpace_cellsOne_row hX)
    (hcols := isSegalSpace_cellsOne_column hX) X s (isSegalSpace_simplexSpace hX s.vert) x i

/-- The comparison of the homotopy 2-category with the bicategory of the pinned cells. -/
noncomputable def cellsComparison :
    MarkedComparison (HomotopyBicategory X hX) (isMarked_pinnedCells hX) where
  obj a := (cellsReading hX).mark a.obj
  hom a b := (cellsReading hX).hom a.obj b.obj
  unit a := (cellsReading hX).unit (basePoint hX) a.obj
  comp f g := (cellsReading hX).comp (isSegalDiagram_simplexDiagram hX) f g
  comp_left f _ _ ψ := (cellsReading hX).comp_left (isSegalDiagram_simplexDiagram hX) f ψ
  comp_right φ g := (cellsReading hX).comp_right (isSegalDiagram_simplexDiagram hX) φ g
  associator f g k := by
    obtain ⟨ω, A, B, C, θ, h, h₁, h₂⟩ :=
      (cellsReading hX).exists_bracket_assocIso (isSegalDiagram_simplexDiagram hX) f g k
    exact ⟨3, ω, 0, 1, 2, 3, by decide, by decide, by decide, A, B, C, θ, h, h₁, h₂⟩
  leftUnitor f :=
    (cellsReading hX).exists_bracket_leftIso (isSegalDiagram_simplexDiagram hX) (basePoint hX) f
  rightUnitor f :=
    (cellsReading hX).exists_bracket_rightIso (isSegalDiagram_simplexDiagram hX) (basePoint hX) f

/-- The comparison is an equivalence on every category of morphisms. -/
theorem isEquivalence_hom_cellsComparison (a b : HomotopyBicategory X hX) :
    ((cellsComparison hX).hom a b).IsEquivalence :=
  DiagramReading.isEquivalence_hom_simplexDiagram (cellsReading hX) (fun _ => rfl) a.obj b.obj rfl

/-- The edge of the image of a 1-morphism lies over the 1-morphism under it. -/
theorem mapPoint_pinnedι_cellsComparison {a b : HomotopyBicategory X hX} (f : a ⟶ b) :
    mapPoint (pinnedι (X.cells 1))
        (MarkedArr.edge (((cellsComparison hX).hom a b).obj f)) = edge f :=
  mapPoint_pinnedι_simplexToPinned_edge f

/-- Every mark is the image of an object. -/
theorem surjective_obj_cellsComparison : Function.Surjective (cellsComparison hX).obj := by
  rintro ⟨m⟩
  obtain ⟨x, rfl⟩ : ∃ x, cellMark X x = m := (cellMark_bijective X).2 m
  exact ⟨⟨x⟩, rfl⟩

variable (hc : IsCompleteNFoldSegal X)
include hc

/-- A 1-morphism of the homotopy 2-category of a complete space has a left adjoint exactly when
the 1-morphism under it has one given by a 4-simplex. -/
theorem exists_leftAdjoint_iff_isAdjointPair {a b : HomotopyBicategory X hX} (f : a ⟶ b) :
    (∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g f)) ↔
      ∃ l, AdmitsAdjoints.IsAdjointPair (X.cells 1) l (edge f) :=
  have := isEquivalence_hom_cellsComparison hX
  (MarkedComparison.exists_isAdjointPair_left_of_π₀_iff (hrows := isSegalSpace_cellsOne_row hX)
    (hcols := isSegalSpace_cellsOne_column hX) (cellsComparison hX)
    (isCompleteSegalSpace_cellsOne_row hc _) (isCompleteSegalSpace_cellsOne_row hc _) f
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_cellsComparison hX f).symm)).symm

/-- A 1-morphism of the homotopy 2-category of a complete space has a right adjoint exactly when
the 1-morphism under it has one given by a 4-simplex. -/
theorem exists_rightAdjoint_iff_isAdjointPair {a b : HomotopyBicategory X hX} (f : a ⟶ b) :
    (∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g)) ↔
      ∃ r, AdmitsAdjoints.IsAdjointPair (X.cells 1) (edge f) r :=
  have := isEquivalence_hom_cellsComparison hX
  (MarkedComparison.exists_isAdjointPair_right_of_π₀_iff (hrows := isSegalSpace_cellsOne_row hX)
    (hcols := isSegalSpace_cellsOne_column hX) (cellsComparison hX)
    (isCompleteSegalSpace_cellsOne_row hc _) (isCompleteSegalSpace_cellsOne_row hc _) f
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_cellsComparison hX f).symm)).symm

end CobordismLurie.HomotopyBicategory
