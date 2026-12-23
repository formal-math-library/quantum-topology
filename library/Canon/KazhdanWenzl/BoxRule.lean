/-
Categories whose simple objects are labelled by Young diagrams and in which tensoring with the
object of the one-box diagram adds or removes a box: the tensor product rules of orthogonal
and symplectic type.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# The one-box rule of Tuba and Wenzl

In the braided categories of orthogonal and symplectic type the simple objects are labelled by
a set of Young diagrams, and the tensor product of a simple object with the simple object of
the one-box diagram is the direct sum of the simple objects of all diagrams of the label set
that arise by adding or removing one box.

* `TubaWenzl.orthogonalLabels N M`, `TubaWenzl.orthoSymplecticLabels N M`,
  `TubaWenzl.symplecticLabels N M`: the three families of finite sets of diagrams.
* `TubaWenzl.completedLabels N M`: the labels of the orthogonal fusion category, one more than
  `orthogonalLabels N M` has.
* `TubaWenzl.IsBoxRuleLabelling S X`: the family `X` of objects labels the simple objects of
  a monoidal category by the set `S` of Young diagrams, with the unit object at the empty
  diagram, and the one-box rule holds.

Young diagrams are Mathlib's `YoungDiagram`: a cell `(i, j)` lies in row `i` and column `j`,
`μ.rowLen i` is the number of boxes in row `i` and `μ.colLen j` the number in column `j`.
-/

open CategoryTheory MonoidalCategory Limits

namespace TubaWenzl

/-- The Young diagrams within the bounds of the **orthogonal fusion category** with parameters `N`
and `M`: at most `N` boxes in the first two columns and at most `M` boxes in the first two rows.

This is an auxiliary set. For `N` and `M` at least `3` no fusion category has exactly these labels:
the orthogonal one has one simple object more, and its label set is `completedLabels N M`.

Convention: an auxiliary set, as list (a) of 6.2 is incomplete: it leaves out the label of the product of the object of [M] with the determinant, which `completedLabels` adds.

See more: tuba-wenzl-braided p.15 -/
def orthogonalLabels (N M : ℕ) : Set YoungDiagram :=
  {μ | μ.colLen 0 + μ.colLen 1 ≤ N ∧ μ.rowLen 0 + μ.rowLen 1 ≤ M}

/-- The label set of the orthogonal fusion category with parameters `N` and `M`, both at least `3`:
the diagrams of `orthogonalLabels N M` and the diagram `[M - 1, 2, 1, …, 1]` with `N - 1` rows. That
diagram stands for the product of the object of the row `[M]` with the determinant: the one-box rule
joins it to `[M - 1, 1, …, 1]` alone. For a smaller `N` or `M` no diagram is added. -/
def completedLabels (N M : ℕ) : Set YoungDiagram :=
  orthogonalLabels N M ∪
    {μ | μ.colLen 0 = N - 1 ∧ μ.colLen 1 = 2 ∧ μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 2}

/-- The label set of the **ortho-symplectic fusion category** with parameters `N` and `M`: the
Young diagrams with at most `N` boxes in the first two columns and at most `M` boxes in the
first row, that is with at most `M` columns.

See more: tuba-wenzl-braided p.15 -/
def orthoSymplecticLabels (N M : ℕ) : Set YoungDiagram :=
  {μ | μ.colLen 0 + μ.colLen 1 ≤ N ∧ μ.rowLen 0 ≤ M}

/-- The label set of the **symplectic fusion category** with parameters `N` and `M`: the Young
diagrams with at most `N` boxes in the first column and at most `M` boxes in the first row,
that is with at most `N` rows and at most `M` columns.

See more: tuba-wenzl-braided p.15 -/
def symplecticLabels (N M : ℕ) : Set YoungDiagram :=
  {μ | μ.colLen 0 ≤ N ∧ μ.rowLen 0 ≤ M}

/-- The Young diagram `ν` arises from `μ` by adding one box or by removing one box. -/
def Adjacent (μ ν : YoungDiagram) : Prop :=
  (μ ≤ ν ∧ ν.card = μ.card + 1) ∨ (ν ≤ μ ∧ μ.card = ν.card + 1)

/-- The family `X` of objects of a monoidal category **labels the simple objects by the set `S`
of Young diagrams and obeys the one-box rule**: the empty diagram and the one-box diagram
belong to `S`, the unit object is isomorphic to the object `X ⊥` of the empty diagram, the
object `X μ` is simple for every `μ` in `S`, every simple object is isomorphic to `X μ` for
exactly one `μ` in `S`, and for every `μ` in `S` the tensor product of `X μ` with the object of
the one-box diagram is the direct sum of the objects `X ν` over all `ν` in `S` that arise from
`μ` by adding or removing one box.

In the source `S` is the set of permissible diagrams of an orthogonal or a symplectic group,
with the trivial representation at the empty diagram and the vector representation at the
one-box diagram, or one of the three finite label sets of the fusion categories; in each case
only the diagrams of `S` are kept in the direct sum.

Convention: the unit object is labelled by the empty diagram, as the trivial representation is; the label set `S` is a parameter; the direct sum is a biproduct over the diagrams of `S` one box away, which is required to exist; values of `X` outside `S` play no role.

See more: tuba-wenzl-braided p.14
See more: tuba-wenzl-braided p.15 -/
def IsBoxRuleLabelling {C : Type*} [Category C] [HasZeroMorphisms C] [MonoidalCategory C]
    (S : Set YoungDiagram) (X : YoungDiagram → C) : Prop :=
  ⊥ ∈ S ∧ YoungDiagram.ofRowLens [1] (by decide) ∈ S ∧ Nonempty (𝟙_ C ≅ X ⊥) ∧
    (∀ μ ∈ S, Simple (X μ)) ∧ (∀ Z : C, Simple Z → ∃! μ, μ ∈ S ∧ Nonempty (Z ≅ X μ)) ∧
    ∀ μ ∈ S, ∃ _ : HasBiproduct fun ν : {ν // ν ∈ S ∧ Adjacent μ ν} => X ν,
      Nonempty (X μ ⊗ X (YoungDiagram.ofRowLens [1] (by decide)) ≅
        ⨁ fun ν : {ν // ν ∈ S ∧ Adjacent μ ν} => X ν)

end TubaWenzl
