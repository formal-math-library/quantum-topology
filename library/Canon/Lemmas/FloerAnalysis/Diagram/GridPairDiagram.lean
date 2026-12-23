/-
The two families of the two-by-two grid on the torus as a multi-diagram, and a rectangle in it.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.Grid.RectangleClass

/-!
# The two-by-two grid as a diagram of two families

The grid of the unknot with the `O`s on the diagonal, its two families of circles taken in either
order.  The square `(0, 1)` is a rectangle between the two generators that avoids the basepoints.

## Main results

* `FloerAnalysis.GridPairDiagram.diagram`: the diagram.
* `FloerAnalysis.GridPairDiagram.exists_rectangleClass`: the class of the rectangle.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.GridPairDiagram

open _root_.FloerAnalysis.Grid

/-- The grid of the unknot with the `O`s on the diagonal. -/
def grid : _root_.Grid.Diagram 2 where
  O := 1
  X := Equiv.swap 0 1
  O_ne_X := by decide

/-- The horizontal and the vertical circles. -/
def circles : Fin 2 → Fin 2 → Circle → AngleTorus := ![horizontal 2, vertical 2]

/-- The two families in the order `σ`, with the basepoints of the grid. -/
abbrev diagram (σ : Equiv.Perm (Fin 2)) : MultiDiagram 2 where
  two_le := le_rfl
  genus := 1
  k := 2
  d := 2
  d_add_one := rfl
  d_pos := two_pos
  Surface := AngleTorus
  isOfType := isOfType_angleTorus
  curve := circles ∘ σ
  w := whitePoint grid
  curve_isSmoothEmbedding := fun i m => by
    show Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circles (σ i) m)
    generalize σ i = i
    fin_cases i
    · exact (torusDiagram grid two_ne_zero).lower_isSmoothEmbedding m
    · exact (torusDiagram grid two_ne_zero).upper_isSmoothEmbedding m
  curve_disjoint := fun i => by
    show Pairwise fun m m' =>
      Disjoint (range (circles (σ i) m)) (range (circles (σ i) m'))
    generalize σ i = i
    fin_cases i
    · exact pairwise_disjoint_horizontal
    · exact pairwise_disjoint_vertical
  transverse := fun i j hij m m' s t => by
    show circles (σ i) m s = circles (σ j) m' t → _
    have h := σ.injective.ne hij
    show _ → ((starRingEnd ℂ) (velocity (circles (σ i) m) s) *
      velocity (circles (σ j) m') t).im ≠ 0
    generalize σ i = i, σ j = j at h ⊢
    fin_cases i <;> fin_cases j <;> simp at h <;>
      simp [circles, velocity_horizontal, velocity_vertical]
  no_triple_point := fun i j l hij hjl hil => by omega
  w_injective := (torusDiagram grid two_ne_zero).w_injective
  w_notMem := fun m i h => (torusDiagram grid two_ne_zero).w_notMem m <| by
    revert h
    show whitePoint grid m ∈ ⋃ c, range (circles (σ i) c) → _
    generalize σ i = i
    fin_cases i
    · exact fun h => Or.inl h
    · exact fun h => Or.inr h
  component := fun i => by
    show ∀ p ∉ ⋃ c, range (circles (σ i) c), ∃! m,
      whitePoint grid m ∈ connectedComponentIn (⋃ c, range (circles (σ i) c))ᶜ p
    generalize σ i = i
    fin_cases i
    · exact (torusDiagram grid two_ne_zero).lower_component
    · exact (torusDiagram grid two_ne_zero).upper_component

/-- The rectangle on the square `(0, 1)`. -/
def rectangle : _root_.Grid.EmptyRectB 2 where
  src := Equiv.swap 0 1
  tgt := 1
  rect := ⟨0, 1, 1, 0, by decide, by decide⟩
  src_left := by decide
  src_right := by decide
  tgt_left := by decide
  tgt_right := by decide
  agree := by decide
  empty := by decide

/-- A class of discs between two different generators avoids the basepoints and has multiplicity
one at the centre of the square `(0, 1)`. -/
theorem exists_rectangleClass {a b : Fin 2 → Set AngleTorus} (ha : a = range ∘ circles 0)
    (hb : b = range ∘ circles 1) :
    ∃ x y : ↥(torus a ∩ torus b), x ≠ y ∧ ∃ φ : WhitneyClass (torus a) (torus b) x.1 y.1,
      IsWFree a b (whitePoint grid) φ ∧ IsClassMultiplicity a b (squareCentre 2 0 1) φ 1 := by
  subst ha hb
  obtain ⟨φ, hφ⟩ := exists_class_cellValue_eq_chain rectangle
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hne : gridGenerators 2 rectangle.src ≠ gridGenerators 2 rectangle.tgt :=
    (gridGenerators 2).injective.ne (by decide)
  refine ⟨_, _, hne, φ, (hf.isWFree_iff fun i => squareCentre_notMem i (grid.O i)).2 fun i => ?_,
    (hf _ (squareCentre_notMem 0 1) 1).2 ?_⟩
  · show cellValue 2 f (i, grid.O i) = 0
    rw [hφ f hf]
    revert i
    decide
  · show 1 = cellValue 2 f (0, 1)
    rw [hφ f hf]
    decide

end FloerAnalysis.GridPairDiagram

end
