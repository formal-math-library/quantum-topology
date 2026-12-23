import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The integral group ring

The group ring `ℤ[π]` of a group `π`, as a name for Mathlib's `MonoidAlgebra ℤ π`.
-/

/-- The group ring `ℤπ = ℤ[π]` of a group `π`: the free abelian group on the elements of `π`,
with the product that extends the multiplication of `π` bilinearly. Its unit is the basis element
of the identity of `π`. This is Mathlib's `MonoidAlgebra ℤ π`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.109.
See more: Sharifi, Abstract Algebra, Lemma 5.9.15 and Definition 5.9.17; Löh, Group Cohomology & Bounded
Cohomology, Definition 1.2.1
Original citation: Milne (2020), Class Field Theory, p.66.
See more: Sharifi, Group and Galois Cohomology, Definition 1.1.1; Löh, Group Cohomology & Bounded
Cohomology, Definition 1.2.1 -/
abbrev IntegralGroupRing (π : Type*) [Group π] : Type _ := MonoidAlgebra ℤ π
