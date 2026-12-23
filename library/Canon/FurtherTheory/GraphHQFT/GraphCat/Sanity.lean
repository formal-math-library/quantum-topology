/-
Tests of the category of coloured G-graphs in the strip.
-/
import Canon.FurtherTheory.GraphHQFT.GraphCat
import Canon.FurtherTheory.GraphHQFT.GraphDiagram.Sanity
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphCat.Pivotal

/-!
# Tests for the category of coloured `G`-graphs

* Morphisms are the isotopy classes of diagrams, composed from the source line to the target line and
  put side by side from left to right.
* Moves: opposite crossings cancel, a graph slides behind a row into its conjugate, zigzags are
  straightened, and closed graphs pass each other.  Traces are closures.
* Graphs coloured by lines: the order of the strands in a row, the framing, the signs of the crossings
  and the windings of two strands round each other count.
-/

namespace FurtherTheory.GraphHQFT.GraphCatSanity

open CategoryTheory MonoidalCategory TensorCat CrossedRibbon GraphDiagramSanity
open Equiv (swap)
open GraphCat (homMk)
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

/-! ### Morphisms -/

/-- Every morphism has a diagram. -/
theorem exists_homMk {X Y : GraphCat S} (f : X ⟶ Y) : ∃ D : GraphDiagram S X Y, homMk D = f :=
  GraphCat.exists_homMk f

/-- Two diagrams give the same morphism exactly when they are isotopic. -/
theorem homMk_eq_iff {X Y : GraphCat S} (D D' : GraphDiagram S X Y) :
    homMk D = homMk D' ↔ D.Isotopic D' :=
  GraphCat.homMk_eq_iff

/-- The identity of a row consists of parallel strands, and in a composite the second graph is glued
to the target line of the first one. -/
theorem homMk_comp {X Y Z : GraphCat S} (D : GraphDiagram S X Y) (D' : GraphDiagram S Y Z) :
    homMk (.id X) = 𝟙 X ∧ homMk (D.comp D') = homMk D ≫ homMk D' :=
  ⟨rfl, rfl⟩

/-- The second factor of a tensor product of graphs stands on the right. -/
theorem homMk_tensor {X : GraphCat S} (D D' : GraphDiagram S X X) :
    homMk (D.tensor D') = homMk D ⊗ₘ homMk D' :=
  rfl

/-- The degrees of rows are multiplied in the order of the rows. -/
theorem rowDegree_tensorObj (X Y : GraphCat S) :
    rowDegree (X ⊗ Y : GraphCat S) = rowDegree X * rowDegree Y ∧ rowDegree (𝟙_ (GraphCat S)) = 1 :=
  ⟨rfl, rfl⟩

/-! ### Moves -/

/-- Opposite crossings cancel. -/
theorem crossing_comp_crossingInv (X Y : GraphCat S) :
    homMk (.crossing X Y _ rfl) ≫ homMk (.crossingInv X Y _ rfl) = 𝟙 (X ⊗ Y) :=
  (GraphCat.crossing X Y _ rfl).hom_inv_id

/-- A graph slides behind a row into its conjugate by the degree of the row. -/
theorem whiskerLeft_comp_crossing (X : GraphCat S) {Y Y' : GraphCat S} (D : GraphDiagram S Y Y') :
    X ◁ homMk D ≫ homMk (.crossing X Y' _ rfl) =
      homMk (.crossing X Y _ rfl) ≫ homMk (D.conj (rowDegree X)) ▷ X :=
  GraphCat.homMk_eq_iff.2 (.crossing_naturality_right X D)

/-- A zigzag of a cup and a cap is straightened. -/
theorem cup_comp_cap (X : GraphCat S) :
    homMk (.cup X _ rfl) ▷ X ≫ (α_ X (dualRow X : GraphCat S) X).hom ≫ X ◁ homMk (.cap X _ rfl) =
      (λ_ X).hom ≫ (ρ_ X).inv :=
  (GraphCat.pairing (X := X) rfl).evaluation_coevaluation

/-- With cups and caps the category is pivotal, and the trace of a graph is its closure. -/
theorem leftTrace_homMk {X : GraphCat S} (D : GraphDiagram S X X) :
    PivotalCategoryB.leftTrace (homMk D) = homMk D.closure := by
  have h := congrArg (fun p : ExactPairing (Xᘁ : GraphCat S) X => p.coevaluation')
    (GraphCat.leftDualPairing_eq X)
  have h' : PivotalCategoryB.leftTrace (homMk D) =
      (PivotalCategoryB.leftDualPairing X).coevaluation' ≫ (Xᘁ : GraphCat S) ◁ homMk D ≫
        ε_ X Xᘁ := by
    unfold PivotalCategoryB.leftTrace
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc]
    rfl
  rw [h', h]
  rfl

/-- Closed graphs pass each other. -/
theorem closed_comm (f g : 𝟙_ (GraphCat S) ⟶ 𝟙_ (GraphCat S)) : f ≫ g = g ≫ f := by
  rw [← cancel_epi (ρ_ (𝟙_ (GraphCat S))).hom, ← rightUnitor_naturality_assoc, ← unitors_equal,
    ← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality,
    ← unitors_equal, leftUnitor_naturality_assoc]

end General

/-! ### Graphs coloured by lines -/

section Lines

attribute [local instance] chargePivotal

/-- A row of one strand, as an object of the category. -/
def line (g a : S₃) (n : ℤ) : GraphCat lines :=
  strand g a n

/-- The strands of degree `(0 1)` and `(1 2)` side by side have the degree `(0 1) (1 2)`, and not the
other product. -/
theorem rowDegree_strands :
    rowDegree (line 1 (swap 0 1) 1 ⊗ line 1 (swap 1 2) 1 : GraphCat lines) =
        swap 0 1 * swap 1 2 ∧
      rowDegree (line 1 (swap 0 1) 1 ⊗ line 1 (swap 1 2) 1 : GraphCat lines) ≠
        swap 1 2 * swap 0 1 := by
  decide

/-- The framing counts: a curl is not a strand. -/
theorem homMk_curl_ne :
    homMk (GraphDiagram.curl (colour 1 1 1) (colour 1 1 1) rfl) ≠ 𝟙 (line 1 1 1) :=
  fun h => not_isotopic_curl (GraphCat.homMk_eq_iff.1 h)

/-- The sign of a crossing counts. -/
theorem homMk_cross_ne : homMk (cross 1 1 1 1 1 1 1 (by simp)) ≠
    homMk (.crossingInv (strand 1 1 1) (strand 1 1 1) (strand 1 1 1) rfl) :=
  fun h => not_isotopic_cross (GraphCat.homMk_eq_iff.1 h)

/-- The Hopf link does not come apart. -/
theorem homMk_hopf_ne : homMk (fullTwist 1 1).closure ≠
    homMk (GraphDiagram.id (strand 1 1 1)).closure ≫
      homMk (GraphDiagram.id (strand 1 1 1)).closure :=
  fun h => not_isotopic_hopf (GraphCat.homMk_eq_iff.1 h)

end Lines

end

end FurtherTheory.GraphHQFT.GraphCatSanity
