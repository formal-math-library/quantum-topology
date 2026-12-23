import Mathlib.Algebra.Lie.Subalgebra

/-!
# Lie subalgebras as submodules closed under the bracket

`Submodule.IsLieSubalgebra h` says that a submodule `h` of a Lie algebra is closed under the Lie
bracket.  The submodules with this property are exactly the underlying submodules of Mathlib's
bundled `LieSubalgebra`, which carries the restricted bracket and its Lie algebra structure.
-/

/-- A submodule `h` of a Lie algebra `L` over a commutative ring `R` is a Lie subalgebra when it
is closed under the bracket: `⁅x, y⁆ ∈ h` for all `x, y ∈ h`.

See more: standard textbooks -/
def Submodule.IsLieSubalgebra {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h : Submodule R L) : Prop :=
  ∀ x ∈ h, ∀ y ∈ h, ⁅x, y⁆ ∈ h
