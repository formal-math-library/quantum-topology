/-
Statements about the bigraded grid homology groups.
-/
import Canon.Grid.Homology
import Canon.Grid.TensorV
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The tilde version of grid homology is determined by the hat version (Proposition 2.15 of
Manolescu, Ozsváth, Szabó and Thurston), with coefficients in the field with two elements.

Let `u` choose one `O`, given by its column, on every component of the link of the grid diagram
`G`; the hat version sets the variables of the chosen columns to zero and the tilde version sets
all variables to zero.  The statement is that, for every Maslov grading `d` and Alexander
multi-grading `s`, the tilde homology in bidegree `(d, s)` is isomorphic to the summand of
bidegree `(d, s)` of the tensor product `G.hatTensorV` of the hat homology with `n_c - 1` factors
`V_c` for every component `c`, where `n_c` is the number `G.numO c` of the `O`s on `c`.  In
particular the two have the same dimension in every bidegree: the multi-graded Poincaré
polynomial of the tilde homology is that of the hat homology multiplied by the Poincaré
polynomials of the factors.

Convention: u picks the column of one O on each component, whose variables the hat version sets to zero; coefficients in the field with two elements, the sign function taken constant 1; the equality of Poincaré polynomials is stated as the equality of the dimensions in every bidegree (d, s).
Catalogue: qt-prop-tilde-grid-homology-from-hat
First proved or stated (we believe): Manolescu, Ozsváth, Sarkar (2006), A combinatorial description of knot Floer homology (via holomorphic theory); Manolescu, Ozsváth, Szabó, Thurston (2006), On combinatorial link Floer homology (combinatorial proof). -/
theorem gridHomology_univ_equiv_tensorV_gridHomology_image (G : Diagram n)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
        G.hatTensorV (ZMod 2) (fun _ => 1) u hu d s) ∧
      Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s) =
        Module.finrank (ZMod 2) (G.hatTensorV (ZMod 2) (fun _ => 1) u hu d s) := sorry

end Diagram

end Grid
