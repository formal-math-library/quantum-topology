import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Homogeneous elements and maps of free graded modules

A free module with a basis whose vectors carry integer degrees, over a ring with a family `𝒜` of
pieces indexed by the integers, has homogeneous elements and homogeneous linear maps.

* `Module.Basis.IsHomogeneous`: an element is homogeneous of a given degree.
* `LinearMap.IsHomogeneous`: a linear map raises degrees by a given integer.
-/

universe u

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] (𝒜 : ℤ → σ)
  {ι M κ N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- `x` is homogeneous of degree `n` in the free graded module with homogeneous basis `b`,
`deg (b i) = deg i`: every coordinate `b.repr x i` lies in `𝒜 (n - deg i)`.

See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: `𝒜` is the grading of `R`, for instance that of a `GradedRing`; this is not a hypothesis: for any other family of pieces the same condition is a stated default, outside the source's domain, which is read only when `𝒜` grades `R`. -/
def Module.Basis.IsHomogeneous (b : Module.Basis ι R M) (deg : ι → ℤ) (n : ℤ) (x : M) : Prop :=
  ∀ i, b.repr x i ∈ 𝒜 (n - deg i)

/-- A linear map of free graded modules is homogeneous of degree `k`: it sends elements of degree
`n` to elements of degree `n + k`.

See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: `𝒜` is the grading of `R`, for instance that of a `GradedRing`; this is not a hypothesis: for any other family of pieces the same condition is a stated default, outside the source's domain, which is read only when `𝒜` grades `R`. -/
def LinearMap.IsHomogeneous (b : Module.Basis ι R M) (deg : ι → ℤ) (c : Module.Basis κ R N)
    (deg' : κ → ℤ) (k : ℤ) (f : M →ₗ[R] N) : Prop :=
  ∀ n x, b.IsHomogeneous 𝒜 deg n x → c.IsHomogeneous 𝒜 deg' (n + k) (f x)
