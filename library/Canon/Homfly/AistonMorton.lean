/-
The quasi-idempotent of Aiston and Morton in the Hecke algebra.
-/
import Canon.Braid.Perm
import Canon.Combinatorics.Young.Diagram
import Canon.Hecke.JonesWenzl
import Canon.Homfly.SkeinAlgebra

/-!
# The elements of Aiston and Morton

For a Young diagram with `n` cells, numbered along its rows, the element puts a symmetriser on
the strands of every row and an antisymmetriser on the strands of every column, the two being
joined by the positive permutation braid between the orders of reading along rows and along
columns.

## Main definitions

* `Homfly.aistonMortonElement x s μ`: the element `e_μ = A β B β⁻¹`.
-/

noncomputable section

namespace Homfly

open scoped Classical

variable {R : Type*} [CommRing R]

/-- The sum `∑ c^ℓ(π) ω_π` over the permutations that preserve the rows of `μ`, whose cells are
numbered along the rows; it is the side by side product of the sums for the single rows. -/
def rowSum (c : R) (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    MonoidAlgebra R (Braid.BraidGroup n) :=
  ∑ π ∈ Finset.univ.filter (fun π => π ∈ μ.rowStabilizer h),
    MonoidAlgebra.single (Hecke.positivePermBraid π) (c ^ Garside.Perm.invCount π)

/-- The combination `β⁻¹ B β A` of braids whose class is the element of Aiston and Morton. -/
def aistonMortonSum (x s : Rˣ) (μ : YoungDiagram) :
    MonoidAlgebra R (Braid.BraidGroup μ.cells.card) :=
  MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading rfl))⁻¹ 1 *
    rowSum (-(↑(x * s)⁻¹ : R)) μ.transpose (YoungDiagram.card_cells_transpose μ) *
    MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading rfl)) 1 *
    rowSum ((↑(x⁻¹ * s) : R)) μ (rfl : μ.cells.card = μ.cells.card)

/-- The element `e_μ = A β B β⁻¹` of Aiston and Morton in the Hecke algebra `H_n`, for a Young
diagram `μ` with `n` cells, the parameter `z` being `s - s⁻¹`. The strands are numbered by the
cells in row-reading order, `A` is the sum `∑ (x⁻¹s)^ℓ(π) ω_π` over the permutations within rows,
`B` is the sum `∑ (-x⁻¹s⁻¹)^ℓ(π) ω_π` over those within columns, the cells being numbered down
the columns, and `β` is the positive permutation braid from the column number of each cell to its
row number. So `x⁻¹σ_i` acts as `s` on each factor of `A` and as `-s⁻¹` on each one of `B`.

See more: aiston-morton-idempotents-hecke p.12
See more: lukac-idempotents-hecke-algebra p.3
Convention: a product `xy` has `x` on top of `y`; strands run upwards as in Lukac (reversing all arrows of Aiston and Morton's downward pictures keeps crossing signs), so in the braid group, whose words are run through from the first letter, it is `y * x` and e_μ is β⁻¹ * B * β * A. -/
def aistonMortonElement (x s : Rˣ) (μ : YoungDiagram) :
    SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card :=
  RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card)
    (aistonMortonSum x s μ)

end Homfly
