/-
The root vectors of a longest word generate the positive half.
-/
import Canon.QuantumGroup.RootVector
import Canon.QuantumGroup.Triangular
import Canon.RootSystem.Basic
import Canon.RootSystem.ReducedWord

/-!
# Root vectors generate the positive half
-/

namespace Export

open QuantumGroup

/-- For a Cartan datum `C` of finite type, the quantum group over a field `k` at a parameter `q`
that is no root of unity, and a reduced word `(i_1, …, i_N)` of the longest element of the Weyl
group, the root vectors `T_(i_1) ⋯ T_(i_(j-1)) (E_(i_j))` generate the positive half `U⁺` as a
`k`-algebra.

Catalogue: qt-thm-w-export-wordbasis-adjoin-eq-top
Convention: the parameter is no root of unity, without which the divided powers in the braid automorphisms are not defined; the `T_i` are Lusztig's `T''_(i,1)` and the torus of the quantum group is the root lattice. -/
theorem adjoin_posRootVector_eq_posPart {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {k : Type*} [Field k] (q : kˣ)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (hw : C.IsLongestWord w) :
    Algebra.adjoin k (Set.range (Uq.posRootVector k q C w)) =
      Uq.posPart k q (RootDatum.rootLattice C) :=
  sorry

end Export
