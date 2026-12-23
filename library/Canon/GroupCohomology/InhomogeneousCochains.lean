/-
The inhomogeneous cochains of a group with values in a module, their differential, cocycles and
coboundaries.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel

/-!
# Inhomogeneous cochains of a group

Let `G` be a group and `M` a `G`-module: a commutative group, written additively, on which `G`
acts by additive automorphisms.  An inhomogeneous cochain of degree `r` of `G` with values in
`M` is a function of `r` elements of the group with values in `M`, here a function on
`Fin r → G`; these functions form a commutative group under pointwise addition.

## Main definitions

* `groupCohomology.inhomogeneousDifferential G M r`: the differential from the cochains of degree
  `r` to the cochains of degree `r + 1`.
* `groupCohomology.inhomogeneousCocycles G M r`: the group of the cocycles of degree `r`, the
  kernel of the differential.
* `groupCohomology.inhomogeneousCoboundaries G M r`: the group of the coboundaries of degree `r`,
  the image of the differential from degree `r - 1`, and zero in degree `0`.
-/

namespace groupCohomology

/-- The differential `d^r` of the inhomogeneous cochains of the group `G` with values in the
`G`-module `M`: the homomorphism from the group of the functions `φ` of `r` elements of `G` with
values in `M` to the group of such functions of `r + 1` elements given by

`(d^r φ) (g₁, …, g_(r+1)) = g₁ • φ (g₂, …, g_(r+1))
  + ∑_(1 ≤ j ≤ r) (-1)^j φ (g₁, …, g_(j-1), g_j * g_(j+1), g_(j+2), …, g_(r+1))
  + (-1)^(r+1) φ (g₁, …, g_r)`.

Original citation: Milne (2020), Class Field Theory, p.73.
See more: Snowden, Math 776: Group cohomology; Sharifi, Group and Galois Cohomology, Definitions 1.2.1,
1.2.4
Convention: a cochain of degree `r` is a function on the tuples `Fin r → G`, indexed from `0`, so that the entry `g_j` of the usual formula is `g (j - 1)` and a cochain of degree `0` is a function on the one-point type `Fin 0 → G`; `Fin.contractNth j (· * ·) g` is the tuple `g` with its entries `j` and `j + 1` replaced by their product; the `G`-module structure is a `DistribMulAction`. -/
def inhomogeneousDifferential (G : Type*) [Group G] (M : Type*) [AddCommGroup M]
    [DistribMulAction G M] (r : ℕ) : ((Fin r → G) → M) →+ ((Fin (r + 1) → G) → M) where
  toFun φ g := g 0 • φ (Fin.tail g) +
    ∑ j : Fin r, (-1 : ℤ) ^ ((j : ℕ) + 1) • φ (Fin.contractNth j.castSucc (· * ·) g) +
    (-1 : ℤ) ^ (r + 1) • φ (Fin.init g)
  map_zero' := by
    funext g
    simp
  map_add' φ ψ := by
    funext g
    simp only [Pi.add_apply, smul_add, zsmul_add, Finset.sum_add_distrib]
    abel

/-- The group `Z^r(G, M)` of the inhomogeneous cocycles of degree `r` of the group `G` with
values in the `G`-module `M`: the kernel of the differential `d^r`, a subgroup of the group of
the cochains of degree `r`.

Original citation: Milne (2020), Class Field Theory, p.73.
See more: Sharifi, Group and Galois Cohomology, Definitions 1.2.1, 1.2.4; Snowden, Math 776: Group
cohomology -/
def inhomogeneousCocycles (G : Type*) [Group G] (M : Type*) [AddCommGroup M]
    [DistribMulAction G M] (r : ℕ) : AddSubgroup ((Fin r → G) → M) :=
  (inhomogeneousDifferential G M r).ker

/-- The group `B^r(G, M)` of the inhomogeneous coboundaries of degree `r` of the group `G` with
values in the `G`-module `M`: for `r ≥ 1` the image of the differential `d^(r-1)`, and the zero
subgroup for `r = 0`, where there is no differential into degree `0`.

Original citation: Milne (2020), Class Field Theory, p.73.
See more: Sharifi, Group and Galois Cohomology, Definitions 1.2.1, 1.2.4; Snowden, Math 776: Group
cohomology
Convention: the group of the coboundaries of degree `0` is the zero subgroup, there being no differential into degree `0`. -/
def inhomogeneousCoboundaries (G : Type*) [Group G] (M : Type*) [AddCommGroup M]
    [DistribMulAction G M] : (r : ℕ) → AddSubgroup ((Fin r → G) → M)
  | 0 => ⊥
  | r + 1 => (inhomogeneousDifferential G M r).range

end groupCohomology
