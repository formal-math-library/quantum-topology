import Mathlib.Algebra.Module.Submodule.Basic

/-!
# The degree shift of a graded vector space

A grading of a vector space `W` by the integers is given by its homogeneous components, a family
`m ↦ Wₘ` of subspaces. The degree shift `W{l}` has the same underlying space and the components
`W{l}ₘ = W_{m - l}`: what was homogeneous of degree `j` is homogeneous of degree `j + l`.
-/

/-- The degree shift `W{l}` of a vector space `W` graded by the integers, where `𝒜 m` is the
homogeneous component of `W` in degree `m` and `l` is an integer: the same space `W`, with
homogeneous component of degree `m` equal to `𝒜 (m - l)`, the old component of degree `m - l`.
So a vector that is homogeneous of degree `j` in `W` is homogeneous of degree `j + l` in `W{l}`.
The family `𝒜` may be any family of submodules of a module over a semiring; no direct sum
condition is used.
See more: bar-natan-khovanov-2002 p.4
See more: bar-natan-khovanov-2002 p.34 -/
def Submodule.degreeShift {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (𝒜 : ℤ → Submodule R M) (l : ℤ) : ℤ → Submodule R M :=
  fun m => 𝒜 (m - l)
