/-
The Y-filtration of the monoid of homology cylinders.
-/
import Canon.GroupTheory.Congruence.Filtration
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence

/-!
# The Y-filtration of homology cylinders

The monoid `C` of homology cylinders over `F_g` is filtered by the sets `C[k]` of the classes
that are `Y_k`-equivalent to the product `F_g × [-1, 1]`.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.yTerm g k`: the set `C[k]`.
* `FiniteTypeFoundations.CylinderLie.IsYFiltration T`: the congruences of `T` are the
  `Y_k`-equivalences, so that `T.AssociatedGraded` is `Gr^Y C`.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

/-- The `k`-th term `C[k]` of the Y-filtration: the set of the classes of homology cylinders over
`F_g` which are `Y_k`-equivalent to the product `F_g × [-1, 1]`.  The first term `C[1]` is the whole
monoid, which is part of `exists_rationalGr_equiv_connected`.

See more: chm-functorial-lmo-invariant p.47
Convention: for k = 0, outside the source's range, it is the unit alone, as Y₀-equivalence is equality. -/
def yTerm (g k : ℕ) : Set (Cylinder g) :=
  {x | YEquivalent k x 1}

/-- `T` is the **Y-filtration** of the monoid `C` of homology cylinders over `F_g`, its filtration
by the sequence of `Y_k`-equivalences, `k ≥ 1`: classes are congruent of order `k` in `T` when they
are `Y_k`-equivalent.  So those congruent to the product are the submonoid `C[k]`, and the laws of a
congruence filtration say that `C[k]/Y_l` is a group and that `[C[i], C[j]]` lies in `C[i+j]`.
There is exactly one such `T`: its existence, after Goussarov and Habiro, is part of
`exists_rationalGr_equiv_connected`.

See more: chm-functorial-lmo-invariant p.47 ; habiro-claspers p.78
Convention: the congruence of index 0, outside the source's range, is the total one, so that T is determined. That T exists is proved in the theorem on its graded Lie algebra. -/
def IsYFiltration {g : ℕ} (T : CongruenceFiltration (Cylinder g)) : Prop :=
  T.rel 0 = ⊤ ∧ ∀ (k : ℕ+) x y, T.rel k x y ↔ YEquivalent k x y

end FiniteTypeFoundations.CylinderLie

end
