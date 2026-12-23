/-
Y_k-equivalence of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.FiniteTypeFoundations.FiniteType.YSurgery

/-!
# `Y_k`-equivalence of homology cylinders

Surgeries along connected graph claspers with `k` nodes generate the `Y_k`-equivalence of classes
of cobordisms; here it is restricted to the classes of homology cylinders.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.YEquivalent k`: the relation on `C`.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

/-- Two homology cylinders over `F_g` are **`Y_k`-equivalent** when their classes are joined by
a finite chain of surgeries, in either direction, along connected graph claspers with `k` nodes.

See more: chm-functorial-lmo-invariant p.47
See more: habiro-claspers p.77
Convention: the chain is taken among all cobordisms from F_g to itself; it stays among the homology cylinders, as such a surgery keeps the homology of both ends. For k = 0, outside the source's range, it is equality. -/
def YEquivalent {g : ℕ} (k : ℕ) (x y : Cylinder g) : Prop :=
  YkEquivalent k x.1 y.1

end FiniteTypeFoundations.CylinderLie

end
