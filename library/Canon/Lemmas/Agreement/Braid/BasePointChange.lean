/-
Triviality of homotopy groups does not depend on the base point within a path component.
-/
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint

/-!
# Trivial homotopy groups along paths

Change of base point along a path is a bijection of homotopy groups
(`DeltaGeneratedQuillen.transportEquiv`), so the triviality of a homotopy group passes from one
point to every point joined to it, in every degree, degree zero included.

## Main results

* `RefAgreement.Braid.subsingleton_homotopyGroup_of_joined`: triviality moves along paths.
-/

open scoped Topology

namespace RefAgreement.Braid

universe u

variable {X : Type u} [TopologicalSpace X]

/-- If `π_n X` has at most one element at `x`, then so it has at every point joined to `x`. -/
theorem subsingleton_homotopyGroup_of_joined {x y : X} (h : Joined x y) {n : ℕ}
    (hx : Subsingleton (π_ n X x)) : Subsingleton (π_ n X y) :=
  (DeltaGeneratedQuillen.transportEquiv h.somePath n).subsingleton

end RefAgreement.Braid
