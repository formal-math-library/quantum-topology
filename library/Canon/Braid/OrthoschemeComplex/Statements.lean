import Canon.Braid.OrthoschemeComplex
import Canon.Combinatorics.NoncrossingPartition
import Canon.Geometry.Metric.CATZero
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Order.Bounds.Basic

/-!
# Braid groups as CAT(0) groups

The conjecture that all braid groups are CAT(0) groups, and the theorems for few strands: the
orthoscheme complex of the dual Garside structure is CAT(0) for at most five strands
(Brady–McCammond), for six (Haettel–Kielak–Schwer) and for seven (Jeong).
-/

namespace Braid

/-- The conjecture that every braid group is a CAT(0) group: for `n ≥ 1` the braid group on `n`
strands acts geometrically on a non-empty complete CAT(0) space.

Catalogue: qt-thm-w-braid-group-cat-0-conjecture
Convention: the space is complete, as on the page; this loses nothing, as a space with a proper cocompact action by isometries is complete.
First proved or stated (we believe): Brady, McCammond (2010), Braids, posets and orthoschemes. -/
theorem braidGroup_isCATZeroGroup_of_one_le :
    ∀ n : ℕ, 1 ≤ n → EMetric.IsCATZeroGroup (BraidGroup n) := sorry

/-- The theorem of Brady and McCammond. For `2 ≤ n ≤ 5` the orthoscheme complex of the dual
structure of the braid group on `n` strands is a complete CAT(0) space and the braid group acts
geometrically on it by left multiplication, so that it is a CAT(0) group; the simple elements,
ordered by left division, form a copy of the lattice of noncrossing partitions.

Catalogue: qt-thm-w-bradymccammond-braid-groups-on-at-most-five-stra
First proved or stated (we believe): Brady (2000), Artin groups of finite type with three generators [four strands]; Brady, McCammond (2010), Braids, posets and orthoschemes [five strands, also Krammer, unpublished]. -/
theorem orthoschemeComplex_isCATZero_of_le_five :
    ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
      ((∀ p q : NoncrossingPartition n, (∃ m, IsLUB {p, q} m) ∧ ∃ m, IsGLB {p, q} m) ∧
        ∃ e : Garside.simples (bandGenerators n) (dualGarside n) ≃ NoncrossingPartition n,
          ∀ s t, e s ≤ e t ↔ dualPrefixLE (s : BraidGroup n) t) ∧
      CompleteSpace (OrthoschemeComplex n) ∧
      EMetric.IsCATZero (OrthoschemeComplex n) ∧
      EMetric.IsGeometricAction (BraidGroup n) (OrthoschemeComplex n) ∧
      EMetric.IsCATZeroGroup (BraidGroup n) := sorry

/-- The theorem of Haettel, Kielak and Schwer. The orthoscheme complex of the dual structure of
the braid group on six strands is a complete CAT(0) space, and the braid group acts on it
geometrically, with only finitely many elements moving a given compact set to a set meeting it;
so it is a CAT(0) group. The simple elements contain the band generators and form a copy of the
lattice of noncrossing partitions of six points.

Catalogue: qt-thm-w-the-braid-group-on-six-strands-is-cat-0-haettelk
First proved or stated (we believe): Haettel, Kielak, Schwer (2016), The 6-strand braid group is CAT(0). -/
theorem orthoschemeComplex_isCATZero_six :
    (bandGenerators 6 ⊆ Garside.simples (bandGenerators 6) (dualGarside 6) ∧
      (∀ p q : NoncrossingPartition 6, (∃ m, IsLUB {p, q} m) ∧ ∃ m, IsGLB {p, q} m) ∧
        ∃ e : Garside.simples (bandGenerators 6) (dualGarside 6) ≃ NoncrossingPartition 6,
          ∀ s t, e s ≤ e t ↔ dualPrefixLE (s : BraidGroup 6) t) ∧
    CompleteSpace (OrthoschemeComplex 6) ∧
    EMetric.IsCATZero (OrthoschemeComplex 6) ∧
    EMetric.IsGeometricAction (BraidGroup 6) (OrthoschemeComplex 6) ∧
    ProperlyDiscontinuousSMul (BraidGroup 6) (OrthoschemeComplex 6) ∧
    EMetric.IsCATZeroGroup (BraidGroup 6) := sorry

/-- The theorem of Jeong. The prefix order of the dual structure on the braid group on seven
strands is a partial order, and the orthoscheme complex is a complete geodesic metric space,
which is CAT(0). The braid group acts on it by left multiplication by isometries, properly
discontinuously and cocompactly, so it is a CAT(0) group.

Catalogue: qt-thm-w-jeong-s-theorem-the-seven-strand-braid-group-is
First proved or stated (we believe): Jeong (2023), The seven-strand braid group is CAT(0). -/
theorem orthoschemeComplex_isCATZero_seven :
    IsPartialOrder (BraidGroup 7) dualPrefixLE ∧
    CompleteSpace (OrthoschemeComplex 7) ∧
    EMetric.IsCATZero (OrthoschemeComplex 7) ∧
    EMetric.IsGeometricAction (BraidGroup 7) (OrthoschemeComplex 7) ∧
    ProperlyDiscontinuousSMul (BraidGroup 7) (OrthoschemeComplex 7) ∧
    EMetric.IsCATZeroGroup (BraidGroup 7) := sorry

end Braid
