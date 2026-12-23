/-
The numbered torus diagram of a grid diagram and its gradings.
-/
import Canon.Lemmas.FloerAnalysis.Grid.DomainGrading
import Canon.Lemmas.FloerAnalysis.Grid.RectangleDiskCount
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain

/-!
# The torus diagram of a grid with numbered pairs

On the torus the columns of a grid diagram number the pairs of basepoints: `w i` is the centre of
the square of the `O` and `z i` of the `X` of the column `i`.  When the pair `i` is put on the
component of the column `i`, the Maslov and Alexander functions of the grid are relative gradings
of this diagram (Manolescu, Ozsváth, Szabó and Thurston, Section 2).

## Main definitions and results

* `FloerAnalysis.Link.gridPointed`: the numbered diagram.
* `FloerAnalysis.Link.gridMaslov`, `FloerAnalysis.Link.gridAlexander`: its gradings.
* `FloerAnalysis.Link.isRelativeGrading_gridPointed`: they are relative gradings.
-/

noncomputable section

namespace FloerAnalysis.Link

open Set HeegaardFloer
open FloerAnalysis.Grid (squareCentre squareCentre_inj squareCentre_notMem torusDiagram whitePoint
  gridGenerators GridClass)
open _root_.Grid (State Diagram)
open scoped Manifold ContDiff

variable {n r : ℕ}

/-- The numbered torus diagram of a grid diagram. -/
abbrev gridPointed (G : Diagram n) (hn : n ≠ 0) : LinkPointed n where
  D := torusDiagram G hn
  w := whitePoint G
  z i := squareCentre n i (G.X i)
  w_injective _ _ h := (squareCentre_inj h).1
  range_w := rfl

/-- The Maslov function of the grid on the points of the two tori. -/
def gridMaslov (G : Diagram n) :
    ↥(torus (range ∘ Grid.horizontal n) ∩ torus (range ∘ Grid.vertical n)) → ℤ :=
  fun s => G.maslov ((gridGenerators n).symm s)

/-- The Alexander function of the grid, by numbered components. -/
def gridAlexander (G : Diagram n) (e : G.Component ≃ Fin r) :
    ↥(torus (range ∘ Grid.horizontal n) ∩ torus (range ∘ Grid.vertical n)) → Fin r → ℚ :=
  fun s j => G.alexander ((gridGenerators n).symm s) (e.symm j)

/-- **The gradings of the grid are relative gradings of its torus diagram**, given the index
formula. -/
theorem isRelativeGrading_gridPointed (G : Diagram n) (hn : n ≠ 0)
    (hindex : ∀ (x y : State n) (φ : GridClass n x y) (μ : ℤ) (f : AngleTorus → ℤ),
      IsMaslovIndex (range ∘ Grid.horizontal n) (range ∘ Grid.vertical n) φ μ →
      IsDomain (range ∘ Grid.horizontal n) (range ∘ Grid.vertical n) φ f →
        (μ : ℚ) = eulerMeasure (range ∘ Grid.horizontal n) (range ∘ Grid.vertical n) f +
          pointMeasure (range ∘ Grid.horizontal n) (range ∘ Grid.vertical n) f
            (SymmetricProductSpace.mk (Grid.stateTuple n x)) +
          pointMeasure (range ∘ Grid.horizontal n) (range ∘ Grid.vertical n) f
            (SymmetricProductSpace.mk (Grid.stateTuple n y)))
    (e : G.Component ≃ Fin r) :
    (gridPointed G hn).IsRelativeGrading (fun i => e (G.comp i)) (gridMaslov G)
      (gridAlexander G e) := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra hlt
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X 0 (Subsingleton.elim _ _)
  refine ⟨fun s t φ μ nw hμ hnw => ?_, fun s t φ j nw nz hw hz => ?_⟩
  all_goals
    obtain ⟨x, rfl⟩ := (gridGenerators n).surjective s
    obtain ⟨y, rfl⟩ := (gridGenerators n).surjective t
    let ψ : GridClass n x y := φ
    obtain ⟨f, hf⟩ := exists_isDomain ψ
  · have h4 := Grid.index_eq_pointSum hn2 hindex (φ := ψ) hμ hf
    have hM := Grid.maslov_sub_maslov G (Grid.cornerDiff_cellValue_eq hf)
    have hO : ∀ i, Grid.cellValue n f (i, G.O i) = nw i := fun i =>
      (hf _ (squareCentre_notMem i (G.O i)) (nw i)).1 (hnw i) |>.symm
    simp only [hO] at hM
    show G.maslov ((gridGenerators n).symm (gridGenerators n x)) -
      G.maslov ((gridGenerators n).symm (gridGenerators n y)) = μ - 2 * ∑ i : Fin n, nw i
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    linarith
  · obtain ⟨c, rfl⟩ := e.surjective j
    show G.alexander ((gridGenerators n).symm (gridGenerators n x)) (e.symm (e c)) -
      G.alexander ((gridGenerators n).symm (gridGenerators n y)) (e.symm (e c)) =
        ∑ i ∈ Finset.univ.filter (fun i => e (G.comp i) = e c), ((nz i : ℚ) - nw i)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Grid.alexander_sub_alexander G (Grid.cornerDiff_cellValue_eq hf) c]
    push_cast
    refine Finset.sum_congr (Finset.ext fun i => by simp [G.mem_columns]) fun i hi => ?_
    have hi' : e (G.comp i) = e c := (Finset.mem_filter.1 hi).2
    rw [show Grid.cellValue n f (i, G.X i) = nz i from
        (hf _ (squareCentre_notMem i (G.X i)) _).1 (hz i hi') |>.symm,
      show Grid.cellValue n f (i, G.O i) = nw i from
        (hf _ (squareCentre_notMem i (G.O i)) _).1 (hw i hi') |>.symm]

end FloerAnalysis.Link
