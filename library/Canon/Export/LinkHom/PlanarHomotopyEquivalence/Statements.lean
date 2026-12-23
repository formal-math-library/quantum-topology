import Canon.Export.LinkHom.PlanarOver
import Mathlib.Algebra.Homology.Homotopy

/-!
# Planar composition of homotopy equivalent complexes

Planar composition of complexes of cobordisms over a commutative ring preserves chain homotopy
equivalence.
-/

open CategoryTheory BarNatan

namespace Export

/-- **Planar composition preserves homotopy equivalence.**  Let `D` be a planar arc diagram with
`d` input discs, the `i`-th with `ks i` marked points and the output disc with `l`.  If, for every
`i`, the finite complexes `K i` and `L i` over the additive closure of the cobordism category for
`ks i` points are chain homotopy equivalent, then so are the complexes `D(K 1, …, K d)` and
`D(L 1, …, L d)`.

Catalogue: qt-thm-w-export-areequivalentindegreezero-tensorcomplex
Convention: degree zero of the chain maps is cohomological degree zero, as it is for every morphism of complexes; a complex with finitely many objects in total is a formal complex, whose chain objects are finite formal sums and are zero objects outside a bounded range. -/
theorem nonempty_homotopyEquiv_complexOverOp (R : Type) [CommRing R] {d l : ℕ} {ks : Fin d → ℕ}
    (D : PlanarArcDiagram (Fin d) ks l) (K L : ∀ i, Kom (Mat_ (Cob3lOver R (ks i))))
    (h : ∀ i, Nonempty (HomotopyEquiv (K i).obj (L i).obj)) :
    Nonempty (HomotopyEquiv (complexOverOp R D K).obj (complexOverOp R D L).obj) :=
  sorry

end Export
