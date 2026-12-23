/-
Planar diagrams of the square without folds.
-/
import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Framed
import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples

/-!
# Planar diagrams without folds

A word of signs gives an oriented planar diagram of the square `I²`: nothing is drawn in the square,
and one sheet of the given sign lies over it for every letter of the word.

## Main definitions

* `ComplementaryLemmas.Constant.diagram`: the oriented planar diagram of a word of signs.
* `ComplementaryLemmas.Constant.sheetEquiv`: its sheets are the letters of the word.

## Main results

* `ComplementaryLemmas.Constant.isBoundaryAdapted`: it is adapted to the boundary of the square.
* `ComplementaryLemmas.Constant.sign_eq`: the sign of a sheet is its letter.
* `ComplementaryLemmas.Constant.isBoundaryAdapted_swapCharts`: the diagram with two charts and exchanged
  sheets is adapted to the boundary of the square too.
-/

open Set GenericMap

noncomputable section

namespace ComplementaryLemmas.Constant

/-- The square without the empty graphic is connected. -/
theorem preconnectedSpace_square :
    PreconnectedSpace ↥(Icc (0 : Fin 2 → ℝ) 1 \ SwapCharts.graphic.locus) :=
  Subtype.preconnectedSpace (by
    rw [SwapCharts.graphic_locus, sdiff_empty]
    exact (convex_Icc 0 1).isPreconnected)

/-- The sheet data with `n` sheets and no fold. -/
def sheets (n : ℕ) : FoldsSheetData 0 := { S := Fin n, T := Fin.elim0, card_T := fun k => k.elim0 }

/-- The sheet data of the square as its one chart, with `n` sheets. -/
def sheetData2D (n : ℕ) :
    SheetData2D SwapCharts.graphic (fun _ : Unit => Icc (0 : Fin 2 → ℝ) 1) where
  loc _ := .folds (sheets n)
  kind_loc _ := (SwapCharts.graphic_kindIn _).symm
  region _ := SwapCharts.sheetData.region true
  glue _ _ _ := Equiv.refl _
  cocycle _ _ _ _ _ := rfl
  isOpen _ := SwapCharts.sheetData2D.isOpen true
  iUnion_eq := iUnion_const _
  no_quadruple e := absurd (Fintype.card_le_of_embedding e) (by simp)
  triple e := absurd (Fintype.card_le_of_embedding e) (by simp)
  double i j h := absurd (Subsingleton.elim i j) h
  contractible _ := SwapCharts.sheetData2D.contractible true
  model _ := SwapCharts.sheetData2D.model true
  arcs :=
    { wall := fun _ a => Empty.elim a
      lower_side := fun _ a => Empty.elim a
      upper_side := fun _ a => Empty.elim a
      glue_incl := fun _ _ a => Empty.elim a
      wall_injOn := fun _ x => x.1.elim }

variable (w : List ℤˣ)

/-- **The oriented planar diagram of a word of signs**: nothing is drawn in the square, and the
sheets over it are the letters of the word, with their signs. -/
def diagram : OrientedPlanarDiagram (Icc (0 : Fin 2 → ℝ) 1) where
  graphic := SwapCharts.graphic
  chambering := emptyChambering SwapCharts.graphic
  ι := Unit
  cover _ := Icc 0 1
  sheetData := sheetData2D w.length
  isConstantOn :=
    have h : (emptyChambering SwapCharts.graphic).IsSubordinate
        (fun _ : Unit => Icc (0 : Fin 2 → ℝ) 1) := by
      rintro C ⟨x, -, rfl⟩
      exact ⟨(), (connectedComponentIn_subset _ _).trans sdiff_subset⟩
    h.isConstantOn _
  isBounded := by
    rw [SwapCharts.graphic_locus]
    exact Bornology.isBounded_empty
  sign _ _ := Sum.elim w.get fun t => t.1.1.elim0
  sign_glue _ _ _ _ := rfl
  sign_incl _ v _ := v.1.elim0
  sign_fold _ v := v.1.elim0

/-- All regions of the square are equal. -/
instance : Subsingleton (ConnectedComponents
    ↥(Icc (0 : Fin 2 → ℝ) 1 \ (diagram w).graphic.locus)) :=
  have := preconnectedSpace_square
  inferInstanceAs (Subsingleton (ConnectedComponents
    ↥(Icc (0 : Fin 2 → ℝ) 1 \ SwapCharts.graphic.locus)))

/-- The sheets over the square are the letters of the word. -/
def sheetEquiv (i : (diagram w).ι) (r : ((diagram w).sheetData.loc i).Region) :
    ((diagram w).sheetData.loc i).Sheets r ≃ Fin w.length where
  toFun := Sum.elim id fun t => t.1.1.elim0
  invFun := Sum.inl
  left_inv s := by
    rcases s with s | t
    · rfl
    · exact t.1.1.elim0
  right_inv _ := rfl

/-- The sign of a sheet is its letter. -/
theorem sign_eq (i : (diagram w).ι) (r : ((diagram w).sheetData.loc i).Region)
    (s : ((diagram w).sheetData.loc i).Sheets r) :
    (diagram w).sign i r s = w.get (sheetEquiv w i r s) := by
  rcases s with s | t
  · rfl
  · exact t.1.1.elim0

/-- A planar diagram with the empty graphic and the empty chambering graph is adapted to the
boundary of the square. -/
theorem isBoundaryAdapted_of_eq {P : PlanarDiagram (Icc (0 : Fin 2 → ℝ) 1)}
    (hg : P.graphic = SwapCharts.graphic) (hc : P.chambering.skeleton 1 = ∅) :
    P.IsBoundaryAdapted := by
  refine ⟨⟨fun _ => ∅, ⟨SwapCharts.graphic, fun ε => ?_, ?_, fun c => c.elim, fun c => c.elim,
    fun _ p hp => (Finset.notMem_empty p hp).elim⟩, hg.symm⟩, ?_⟩
  · simp [Graphic2D.foldLocus, SwapCharts.graphic]
  · simp [SwapCharts.graphic]
  · rw [hc, hg, union_empty]
    exact disjoint_left.2 fun y hy => (mem_iUnion.1 hy).choose.elim

/-- The diagram of a word of signs is adapted to the boundary of the square. -/
theorem isBoundaryAdapted : (diagram w).IsBoundaryAdapted := isBoundaryAdapted_of_eq rfl rfl

/-- The diagram with two charts that name the two sheets in opposite orders is adapted to the
boundary of the square. -/
theorem isBoundaryAdapted_swapCharts : SwapCharts.diagram.IsBoundaryAdapted :=
  isBoundaryAdapted_of_eq rfl rfl

end ComplementaryLemmas.Constant
