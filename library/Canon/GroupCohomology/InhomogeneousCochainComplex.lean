/-
The inhomogeneous cochain complex of a group with values in a module.
-/
import Canon.Lemmas.GroupCohomology.InhomogeneousDifferential
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The inhomogeneous cochain complex of a group

Let `G` be a group and `M` a `G`-module: a commutative group, written additively, on which `G`
acts by additive automorphisms.  The inhomogeneous cochains of degree `r` of `G` with values in
`M` are the functions of `r` elements of the group with values in `M`; they form a commutative
group under pointwise addition, and the differentials
`groupCohomology.inhomogeneousDifferential G M r` make these groups a cochain complex.  Its
cocycles and coboundaries are the groups `groupCohomology.inhomogeneousCocycles G M r` and
`groupCohomology.inhomogeneousCoboundaries G M r`.

## Main definitions

* `groupCohomology.inhomogeneousCochainComplex G M`: the inhomogeneous cochain complex of `G`
  with values in `M`, a cochain complex of commutative groups indexed by the natural numbers.
-/

namespace groupCohomology

/-- The *inhomogeneous cochain complex* of the group `G` with values in the `G`-module `M`: the
cochain complex of commutative groups whose group `C^r(G, M)` of degree `r ≥ 0` consists of all
the functions of `r` elements of `G` with values in `M`, with pointwise addition, and whose
differential from degree `r` to degree `r + 1` is `groupCohomology.inhomogeneousDifferential`,

`(d^r φ) (g₁, …, g_(r+1)) = g₁ • φ (g₂, …, g_(r+1))
  + ∑_(1 ≤ j ≤ r) (-1)^j φ (g₁, …, g_(j-1), g_j * g_(j+1), g_(j+2), …, g_(r+1))
  + (-1)^(r+1) φ (g₁, …, g_r)`.

Original citation: Milne (2020), Class Field Theory, p.73.
See more: Sharifi, Group and Galois Cohomology, Definition 1.2.1, Remark 1.2.3; Snowden, Math 776: Group
cohomology; Stacks Project, chapter Étale Cohomology
Convention: the groups `Z^r` of cocycles and `B^r` of coboundaries are the cycles and the boundaries that this complex has as any complex does: the kernel of its differential from degree `r` and the image of its differential into degree `r`, zero for `r = 0`; a cochain of degree `r` is a function on the tuples `Fin r → G`, and one of degree `0`, a function on the one-point type `Fin 0 → G`, stands for an element of `M`; the `G`-module structure is a `DistribMulAction`. -/
def inhomogeneousCochainComplex (G : Type) [Group G] (M : Type) [AddCommGroup M]
    [DistribMulAction G M] : CochainComplex AddCommGrpCat ℕ :=
  CochainComplex.of (fun r => AddCommGrpCat.of ((Fin r → G) → M))
    (fun r => AddCommGrpCat.ofHom (inhomogeneousDifferential G M r))
    (fun r => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ =>
      inhomogeneousDifferential_inhomogeneousDifferential G M r φ))

end groupCohomology
