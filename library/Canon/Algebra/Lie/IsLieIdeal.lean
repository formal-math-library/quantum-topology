import Mathlib.Algebra.Lie.Ideal

/-!
# Lie ideals as submodules stable under the bracket with the whole algebra

`Submodule.IsLieIdeal h` says that a submodule `h` of a Lie algebra `L` absorbs the bracket:
bracketing an element of `h` with any element of `L` gives an element of `h`.  The submodules
with this property are exactly the underlying submodules of Mathlib's bundled `LieIdeal`.
-/

/-- A submodule `h` of a Lie algebra `L` over a commutative ring `R` is a Lie ideal when
`⁅x, y⁆ ∈ h` for every `x : L` and every `y ∈ h`.

See more: cdm-vassiliev-book p.463 -/
def Submodule.IsLieIdeal {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h : Submodule R L) : Prop :=
  ∀ x : L, ∀ y ∈ h, ⁅x, y⁆ ∈ h
