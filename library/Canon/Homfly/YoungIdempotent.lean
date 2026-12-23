/-
Quantum antisymmetrisers and Young idempotents in a linear braided category.
-/
import Canon.BraidRep.Basic
import Canon.Homfly.AistonMorton
import Canon.QuantumGroup.QNumber
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Young idempotents on the tensor powers of an object

In a linear braided category an object `X` on whose square `x⁻¹ c_{X,X}` satisfies the Hecke
relation with parameter `s` carries, on its tensor powers, the quantum antisymmetrisers and the
Young idempotents of Blanchet.

* `Homfly.antisymmetriser x s X n`: the element `g_n` on `n` factors.
* `Homfly.youngRows`, `Homfly.youngColumns`: the elements `F_μ` and `G_μ`.
* `Homfly.youngMorphism x s X μ`: the element `y_μ = [hl(μ)]⁻¹ F_μ G_μ` on `|μ|` factors.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Homfly

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The braid group acting on a tensor power by endomorphisms. -/
def braidEnd (X : C) (n : ℕ) : Braid.BraidGroup n →* End (BraidRep.tensorPow X n) where
  toFun w := (BraidRep.rep X n w).hom
  map_one' := by simp; rfl
  map_mul' v w := by simp; rfl

variable (k) in
/-- A combination of braids acting on a tensor power. -/
def braidSumEnd (X : C) (n : ℕ) :
    MonoidAlgebra k (Braid.BraidGroup n) →ₐ[k] End (BraidRep.tensorPow X n) :=
  MonoidAlgebra.lift k (End (BraidRep.tensorPow X n)) (Braid.BraidGroup n) (braidEnd X n)

/-- The quantum antisymmetriser `g_n` on the `n`-th tensor power of an object:
`([n]!)⁻¹ s^(n(n-1)/2) ∑ (-x s)^(-l(π)) w_π`, the sum over all permutations `π`, with `l(π)`
the number of inversions and `w_π` the positive permutation braid, acting by the braiding.

Convention: where `[n]!` is zero, outside the source's domain, the value is zero. A sound generalisation: the formula needs only the braids on `X`, so `X` is any object of a linear braided category; the source's `g_n` is the case of the point `Homfly.SkeinCategory.obj a v (s - s⁻¹) δ [false]` with `x = a`, where the crossing relation makes it the idempotent of the source's proposition.

See more: blanchet-hecke-algebras-modular p.6 -/
def antisymmetriser (x s : kˣ) (X : C) (n : ℕ) : End (BraidRep.tensorPow X n) :=
  ((QuantumGroup.qFactorial s n)⁻¹ * (s : k) ^ n.choose 2) •
    braidSumEnd k X n (∑ π : Equiv.Perm (Fin n),
      MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((-(↑(x * s)⁻¹ : k)) ^ Garside.Perm.invCount π))

/-- The product of the quantum hook lengths of the cells of `μ`. -/
def hookProduct (s : kˣ) (μ : YoungDiagram) : k :=
  ∏ c ∈ μ.cells, QuantumGroup.qInt s (μ.hookLength c : ℤ)

/-- The element `F_μ` on one factor for each cell of `μ`, the cells in row reading order, in which
every row is a run of neighbouring factors: on a row of length `r` the multiple `[r]! f_r` of the
quantum symmetriser, that is `s^(-r(r-1)/2) ∑ (x⁻¹ s)^(l(π)) w_π` over the permutations of that
row; all rows at once give one sum over the permutations that preserve every row. -/
def youngRows (x s : kˣ) (X : C) (μ : YoungDiagram) :
    End (BraidRep.tensorPow X μ.cells.card) :=
  ((s ^ (-∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i).choose 2 : ℤ)) : kˣ) : k) •
    braidSumEnd k X μ.cells.card (rowSum (↑(x⁻¹ * s) : k) μ rfl)

/-- The element `G_μ` on the same factors: on a column of length `c` the multiple `[c]! g_c` of
the quantum antisymmetriser, that is `s^(c(c-1)/2) ∑ (-x s)^(-l(π)) w_π` over the permutations of
that column.  The positive permutation braid of `YoungDiagram.transposeReading` moves the factor
of every cell to the place of the cell in column reading order, where a column is a run of
neighbouring factors, and its inverse moves the factors back. -/
def youngColumns (x s : kˣ) (X : C) (μ : YoungDiagram) :
    End (BraidRep.tensorPow X μ.cells.card) :=
  let β := BraidRep.rep X μ.cells.card (Hecke.positivePermBraid (μ.transposeReading rfl))
  ((s ^ (∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j).choose 2 : ℤ)) : kˣ) : k) •
    (β.hom ≫ braidSumEnd k X μ.cells.card
      (rowSum (-(↑(x * s)⁻¹ : k)) μ.transpose (YoungDiagram.card_cells_transpose μ)) ≫ β.inv)

/-- The Young idempotent `y_μ = [hl(μ)]⁻¹ F_μ G_μ`, with `[hl(μ)]` the product of the quantum hook
lengths of the cells, `F_μ` the symmetrisers along the rows and `G_μ` the antisymmetrisers along
the columns.  As in the source `fg` is `f` followed by `g`, so `F_μ G_μ` is written
`youngRows ≫ youngColumns`.

The formula needs only the braids on `X`; at the source's point the skein relations make it
idempotent.

Convention: `fg` is f then g, as in the source; zero if the hook product is zero; the disk's points are sheared to row reading order, so columns are reached by the positive permutation braid; any object `X` and scalar `x`: a generalisation, the source's is the skein category's point, `x = a`, `z = s - s⁻¹`.

See more: blanchet-hecke-algebras-modular p.7
See more: andersen-ueno-rt-from-cft p.11 -/
def youngMorphism (x s : kˣ) (X : C) (μ : YoungDiagram) :
    End (BraidRep.tensorPow X μ.cells.card) :=
  (hookProduct s μ)⁻¹ • (youngRows x s X μ ≫ youngColumns x s X μ)

end Homfly

end
