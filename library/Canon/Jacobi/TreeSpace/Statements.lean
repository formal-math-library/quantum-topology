/-
Trees modulo AS and IHX and the kernel of the bracket map: statement.
-/
import Canon.Jacobi.TreeSpace
import Canon.Jacobi.TreeMap
import Canon.Algebra.Lie.BracketKernel
import Mathlib.Algebra.Algebra.Rat

/-!
# Trees and the kernel of the bracket map

* `Jacobi.exists_linearEquiv_treeSpace_bracketKernel`: over `ℚ` the trees with `k` trivalent
  vertices modulo AS and IHX are the kernel `D_k(H)` of the bracket map.
-/

namespace Jacobi

/-- **Rational isomorphism between tree diagrams and `D_k(H)`.**  Let `m ≥ 1` and `k ≥ 1`, and
let `T_k(m)` be the rational space of trees with `k` trivalent vertices and legs of `m` colours,
modulo AS and IHX.  The map `η(T) = ∑_v a_{c(v)} ⊗ T_v`, in which a vertex whose half-edges are
`(e, e₁, e₂)` in their cyclic order, `e` towards the root, gives the bracket `[X₁, X₂]`, is well
defined on `T_k(m)`, takes its values in the kernel `D_k(H)` of `H ⊗ L_{k+1}(H) → L_{k+2}(H)` and
is a linear isomorphism onto it.

At every vertex `Jacobi.treeMap` takes the bracket in the other order, `[X₂, X₁]`, so on a tree
with `k` vertices `η` is `(-1) ^ k` times `Jacobi.treeMap`.

Catalogue: qt-thm-w-rational-isomorphism-between-tree-jacobi-diagram
Convention: `D_k(H)` of the text is `FreeLieAlgebra.bracketKernelB` of index `k + 1`, the bracket length, a submodule of `H ⊗ L(H)`.
First proved or stated (we believe): Habegger, Masbaum (2000), The Kontsevich integral and Milnor's invariants; Garoufalidis, Levine (1999), Tree-level invariants of three-manifolds, Massey products and the Johnson homomorphism [preprint, describes result as well known]; Levine (2002), Addendum and correction to: Homology cylinders: an enlargement of the mapping class group. -/
theorem exists_linearEquiv_treeSpace_bracketKernel {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ η : treeSpace ℚ m k ≃ₗ[ℚ] FreeLieAlgebra.bracketKernelB ℚ (Fin m) (k + 1),
      ∀ x : treeSpace ℚ m k, (η x).1 = (-1 : ℚ) ^ k • treeMap ℚ m x.1 :=
  sorry

end Jacobi
