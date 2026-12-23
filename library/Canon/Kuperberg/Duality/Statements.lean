/-
Kuperberg's invariant and duality of Hopf algebras: statement.
-/
import Canon.Hopf.DualHopfAlgCat
import Canon.Kuperberg.Invariant
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Kuperberg's invariant of the dual Hopf algebra

Kuperberg's invariant of a closed oriented 3-manifold does not change when the involutory Hopf
algebra is replaced by its dual.
-/

open scoped Manifold ContDiff

namespace Kuperberg

/-- Let `F` be an algebraically closed field and `A` a finite-dimensional involutory Hopf
algebra over `F` whose dimension is not zero in `F`. Then the dual Hopf algebra
`Hopf.dualHopfAlgebra F A` is involutory, it has the dimension of `A`, and for every closed
3-manifold `M` with an orientation `o` the dual Hopf algebra has the same values of Kuperberg's
invariant on `(M, o)` as `A`.

Catalogue: qt-thm-kuperberg-invariant-is-invariant-under-hopf-algebra-duality
First proved or stated (we believe): Kuperberg (1991), Involutory Hopf algebras and 3-manifold invariants.
See more: kuperberg-noninvolutory-hopf p.3
Convention: closed 3-manifolds are the oriented ones, where the invariant is defined (Kuperberg's sources differ: p.3 takes M oriented, p.1 unoriented; Müger's Theorem 7.1 takes M orientable): crossing signs need an orientation, and each orientation of an orientable M is allowed. -/
theorem isValue_dual_iff (F A : Type*) [Field F] [IsAlgClosed F] [Ring A] [HopfAlgebra F A]
    [FiniteDimensional F A] (hS : Hopf.IsInvolutory F A) (hdim : (Module.finrank F A : F) ≠ 0)
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    Hopf.IsInvolutory F (Hopf.dualHopfAlgebra F A) ∧
      Module.finrank F (Hopf.dualHopfAlgebra F A) = Module.finrank F A ∧
      ∀ z : F, IsValue F (Hopf.dualHopfAlgebra F A) o z ↔ IsValue F A o z :=
  sorry

end Kuperberg
