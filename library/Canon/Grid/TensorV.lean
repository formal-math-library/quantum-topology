/-
The hat grid homology tensored with the two-dimensional bigraded modules attached to the
components of the link of a grid diagram.
-/
import Canon.Grid.Homology
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Sigma

/-!
# The hat grid homology tensored with the modules `V_c`

For a component `c` of the link of a grid diagram, `V_c` is the bigraded module with two
generators, of Maslov grading `0` and Alexander multi-grading `0`, and of Maslov grading `-1` and
Alexander multi-grading minus the basis vector of `c`.  The tilde version of grid homology is the
hat version tensored with `n_c - 1` copies of `V_c` for every component `c`, where `n_c` is the
number of `O`s on `c`.

## Main definitions

* `Grid.Diagram.hatTensorV`: the summand of a given bidegree in the tensor product of the hat
  homology of a grid diagram with `n_c - 1` copies of the module `V_c` for every component `c`.
* `Grid.Diagram.tensorV`: the general form beneath it, the tensor product of any bigraded module
  with a given number of copies of `V_c` for every component `c`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- The summand of bidegree `(d, s)` of the tensor product of a bigraded module `H` with `m c`
copies of the module `V_c` for every component `c` of the link of `G`.

Here `H d s` is the summand of `H` of Maslov grading `d` and Alexander multi-grading `s`, and
`V_c` is the bigraded `k`-module that is free on two generators: one of Maslov grading `0` and
Alexander multi-grading `0`, the other of Maslov grading `-1` and Alexander multi-grading minus
the basis vector of `c`.  The gradings of a tensor product are the sums of the gradings.

The factors are the pairs `(c, j)` with `j < m c`.  A product of generators is given by the set
`T` of the factors in which the generator of Maslov grading `-1` is taken; it has Maslov grading
`-|T|` and Alexander multi-grading minus the sum of the basis vectors of the components of the
factors in `T`.  So the summand is the direct sum, over the sets `T`, of the summands of `H` of
Maslov grading `d + |T|` and Alexander multi-grading `s` plus that sum of basis vectors. -/
noncomputable def tensorV (k : Type*) [CommRing k] (H : ℤ → (G.Component → ℚ) → ModuleCat k)
    (m : G.Component → ℕ) (d : ℤ) (s : G.Component → ℚ) : ModuleCat k :=
  ModuleCat.of k ((T : Finset (Σ c : G.Component, Fin (m c))) →
    H (d + T.card) (s + ∑ x ∈ T, Pi.single x.1 1))

/-- The summand of bidegree `(d, s)` of the tensor product of the hat homology of the grid
diagram `G` with `n_c - 1` copies of the module `V_c` for every component `c` of the link of
`G`, where `n_c` is the number of `O`s on `c`.

The hat homology is the grid homology in which the variable of one `O` on every component is set
to zero; `u` chooses these `O`s by their columns, `u c` being a column on the component `c`.
The module `V_c` is the bigraded `k`-module that is free on two generators: one of Maslov grading
`0` and Alexander multi-grading `0`, the other of Maslov grading `-1` and Alexander multi-grading
minus the basis vector of `c`.  The gradings of a tensor product are the sums of the gradings;
`Grid.Diagram.tensorV` writes the summand out on the products of generators of the factors.

See more: most-combinatorial-link-floer p.11
Convention: bidegree (d, s) of the tensor product on the basis of products of generators of the V_c, T the set of factors taking the generator of Maslov grading -1; u picks the column of one O on each component, set to zero in the hat version; any commutative ring k and signs S, as in gridHomology. -/
noncomputable def hatTensorV (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (u : G.Component → Fin n) (_hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    ModuleCat k :=
  G.tensorV k (G.gridHomology k S (Finset.univ.image u)) (fun c => G.numO c - 1) d s

end Diagram

end Grid
