/-
The grid complex as a complex over the polynomial ring in the variables of chosen `O`s.
-/
import Canon.Grid.Complex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The grid complex over the variables of chosen `O`s

The grid complex `C⁻(G)` of a grid diagram `G` of grid number `n` is a complex over the
polynomial ring in `n` variables. To compare diagrams of different grid numbers that present one
link with `l` components, one `O` is chosen on every component and `C⁻(G)` is regarded as a
complex over the polynomial ring in the `l` variables of the chosen `O`s, the components being
numbered along.

## Main definitions

* `Grid.markedGridModule`: the free module on the grid states, over the variables of chosen `O`s.
* `Grid.Diagram.markedGridComplex`: the grid complex over those variables, as the triple of its
  differential, its Maslov grading and its Alexander filtration indexed by the numbers of the
  components.
-/

namespace Grid

variable {n l : ℕ}

/-- The module of the grid complex over the variables of chosen `O`s: the free module over
`k[U_1, …, U_n]` with basis the grid states of grid number `n`, regarded as a module over
`k[U_1, …, U_l]`, the variable number `i` acting as multiplication by the variable of the column
`marked i`.

See more: most-combinatorial-link-floer p.3
See more: most-combinatorial-link-floer p.4
Convention: the chosen `O`s are named by their columns `marked i`; any columns may be chosen, the source's case being one `O` on each component; `k` is any commutative ring. -/
noncomputable def markedGridModule (k : Type*) [CommRing k] (marked : Fin l → Fin n) :
    ModuleCat (MvPolynomial (Fin l) k) :=
  (ModuleCat.restrictScalars (MvPolynomial.rename (R := k) marked).toRingHom).obj
    (ModuleCat.of (MvPolynomial (Fin n) k) (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))

namespace Diagram

/-- The grid complex `C⁻(G)` as a complex over `k[U_1, …, U_l]`, for chosen columns `marked` and
a numbering `e` of the components of the link of `G`: the triple of its differential, which is
that of the grid complex with signs `S` and is linear over the smaller ring, its Maslov grading,
given by the subgroup of each degree, and its Alexander filtration, whose level `s`, a family of
rational numbers indexed by the numbers of the components, is the level of the grid complex that
gives to the component `c` the number `s (e c)`.

See more: most-combinatorial-link-floer p.4
See more: most-combinatorial-link-floer p.5
See more: most-combinatorial-link-floer p.26
Convention: signs as for `Grid.Diagram.gridDifferential`; the numbering `e` is part of the data, in the source the one that gives the component of the `i`-th chosen `O` the number `i`; levels are indexed by the families of rationals with the coordinatewise order. -/
noncomputable def markedGridComplex (G : Diagram n) (k : Type*) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (marked : Fin l → Fin n) (e : G.Component ≃ Fin l) :
    Module.End (MvPolynomial (Fin l) k) (markedGridModule k marked) ×
      (ℤ → AddSubgroup (markedGridModule k marked)) ×
        ((Fin l → ℚ) → Submodule (MvPolynomial (Fin l) k) (markedGridModule k marked)) :=
  (((ModuleCat.restrictScalars (MvPolynomial.rename (R := k) marked).toRingHom).map
      (ModuleCat.ofHom (G.gridDifferential k S))).hom,
    fun d => (G.maslovPiece k d).toAddSubgroup,
    fun s =>
      { carrier := (↑(G.alexanderFiltration k fun c => s (e c)) :
            Set (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun p _ ha =>
          Submodule.smul_mem (G.alexanderFiltration k fun c => s (e c))
            (MvPolynomial.rename marked p) ha })

end Diagram

end Grid
