import Canon.DerivedGeometry.AmpleQuotient
import Canon.DerivedGeometry.PerfectStack
import Canon.DerivedGeometry.QuasiCompactScheme
import Mathlib.RingTheory.FiniteType

/-!
# Schemes and quotient stacks are perfect

Over a field of characteristic zero, quasi-compact derived schemes with affine diagonal are
perfect, and so are quotient stacks of quasi-compact derived schemes by affine algebraic groups
when a linearised line bundle is ample.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.Prestack

/-- Schemes and quotient stacks are perfect.  Over a field `k` of characteristic zero a
quasi-compact derived stack with affine diagonal and a cover by affine Zariski opens is perfect.
For an affine algebraic group `G = Spec H` and a quasi-compact derived scheme `X` with an action
of `G` and a linearised line bundle that is ample on the classical truncation, the quotient stack
`Z` is perfect.

Catalogue: qt-thm-w-gl-perfect-stacks
First proved or stated (we believe): Neeman (1996), The Grothendieck duality theorem via Bousfield's techniques and Brown representability [classical schemes]; Thomason, Trobaugh (1990), Higher algebraic K-theory of schemes and of derived categories [ideas extended by Neeman]; Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry [derived schemes and quotient stacks].
See more: ben-zvi-francis-nadler-integral-transforms p.23
See more: ben-zvi-francis-nadler-integral-transforms p.24
Convention: a quasi-compact derived scheme is a derived stack covered by finitely many affine Zariski opens; a G-linearised line bundle is a line bundle on X/G, whose pullback to X is the bundle that is linearised. -/
theorem schemes_and_quotient_stacks_are_perfect (k : Type u) [Field k] [CharZero k] :
    (∀ X : Prestack k, IsQuasiCompactScheme X → IsDiagonalAffine X → IsPerfectStack X) ∧
    ∀ (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] (X Z : Prestack k),
      IsQuasiCompactScheme X → IsAmpleQuotientStack k H X Z → IsPerfectStack Z := sorry

end DerivedGeometry.Prestack
