import Mathlib.Algebra.BigOperators.Finprod

/-!
# Push-forward along a map with finite fibres

For functions with values in an additive commutative monoid, the push-forward along a map sums a
function over each fibre. On locally constant functions along a finite covering this is the
degree-zero umkehr map of ordinary cohomology. The umkehr map of a bundle whose fibres have positive
dimension, or in another cohomology theory, is not defined here.
-/

/-- The push-forward of `f` along `π`: the value at `s` is the sum of `f` over the fibre of `π`
over `s`. It is the intended one where that fibre meets the support of `f` in a finite set, for
instance for a finite covering; otherwise the finite sum is zero by convention.

This is less than the umkehr map of topology. That one goes from the cohomology of the total space
of a bundle with closed, oriented `n`-dimensional fibres to that of the base, in any multiplicative
cohomology theory, and lowers the degree by `n`; it is made from a Thom class and a collapse map.
Here there are only the case `n = 0`, ordinary cohomology and its degree zero. -/
noncomputable def umkehrMap {E S A : Type*} [AddCommMonoid A] (π : E → S) (f : E → A) (s : S) : A :=
  ∑ᶠ e ∈ π ⁻¹' {s}, f e
