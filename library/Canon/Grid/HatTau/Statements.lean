/-
The grid τ-invariant agrees with the Ozsváth–Szabó τ-invariant (statement).
-/
import Canon.Grid.HatTau
import Canon.Grid.Link
import Canon.KnotFloer.Tau

/-!
# The grid τ-invariant is the Ozsváth–Szabó τ-invariant: statement

* `Grid.Diagram.exists_isHatTau_and_isTau_iff`: a grid presentation `G` of a knot `K` in the
  three-sphere has a grid `τ`-invariant, and an integer is the invariant `τ(K)` of Ozsváth and
  Szabó exactly when it is the grid `τ`-invariant of `G`.
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- The grid `τ`-invariant agrees with the Ozsváth–Szabó `τ`-invariant.  Let `K` be an oriented
knot in the three-sphere and `G` a grid presentation of `K`, with grid number `n`.  Then `G`
has a grid `τ`-invariant, the least `m` such that the inclusion of the subcomplex `F̂(K, m)`
into `Ĉ(G) = C⁻(G) / U C⁻(G)` is non-zero on homology, for the variable `U` of the first
column, and this integer is the invariant `τ(K)`: the least `m` such that the inclusion of the
level `m` of the Alexander filtration of the hat Heegaard Floer complex of the sphere, given by
a doubly pointed Heegaard diagram of `K`, is non-zero on homology.  So both invariants exist,
each is a single integer, and they are equal.

Catalogue: qt-thm-newst-057

Convention: a knot is a one-component link in the unit sphere of ℝ⁴; τ(K) is read on a doubly pointed Heegaard diagram, with the holomorphic disks of a generic path of almost complex structures; white dots are numbered by columns, so the variable set to zero on the grid side is that of the first column.
First proved or stated (we believe): Manolescu, Ozsváth, Sarkar (2006), A combinatorial description of knot Floer homology. -/
theorem exists_isHatTau_and_isTau_iff {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (G : Diagram n) (hG : G.Presents K) :
    (∃ m : ℤ, G.IsHatTau m) ∧ ∀ m : ℤ, KnotFloer.IsTau K m ↔ G.IsHatTau m :=
  sorry

end Diagram

end Grid
