/-
2-cocycles on a group with values in hermitian lines.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# 2-cocycles with values in hermitian lines

A 2-cocycle on a group `G` with values in hermitian lines is a family of hermitian lines
`K x y`, one for each pair of elements of `G`, together with an isometry
`θ x y z : K y z ⊗ (K (x * y) z)⁻¹ ⊗ K x (y * z) ⊗ (K x y)⁻¹ → ℂ` for each triple, subject to a
cocycle condition for each quadruple.  For a finite group these data, up to isomorphism, are the
classes of `H⁴(BG; ℤ)`, or of `H³(BG; 𝕋)`: on unit vectors of the lines the isometries take
values of modulus one, and these values form a 3-cocycle in the sense of
`groupCohomology.IsMulCocycle₃B`.

## Main definitions

* `groupCohomology.HermitianLineCocycle G`: 2-cocycles on `G` with values in hermitian lines.
* `groupCohomology.HermitianLineCocycle.Frame`: a unit vector in every line.
* `groupCohomology.HermitianLineCocycle.frameValue`: the values of the isometries on a frame, a
  function of three elements of `G` with values in the units of `ℂ`.
-/

namespace groupCohomology

/-- A *2-cocycle on the group `G` with values in hermitian lines*: a hermitian line `K x y` for
each pair `(x, y)` of elements of `G` and, for each triple `(x, y, z)`, an isometry
`θ x y z : K y z ⊗ (K (x * y) z)⁻¹ ⊗ K x (y * z) ⊗ (K x y)⁻¹ → ℂ`, such that
`θ y z w * (θ (x * y) z w)⁻¹ * θ x (y * z) w * (θ x y (z * w))⁻¹ * θ x y z = 1`
for all `x`, `y`, `z`, `w`.

A hermitian line is a complex inner product space of dimension one.  The map `θ x y z` takes four
vectors `a`, `b`, `c`, `d` of the lines `K y z`, `K (x * y) z`, `K x (y * z)`, `K x y`; it is
linear in `a` and `c`, conjugate-linear in `b` and `d`, and
`‖θ x y z a b c d‖ = ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖`.  The cocycle condition is that for every family `u` of
unit vectors, one in each line, the five complex numbers which the maps `θ` take on them have the
product `1`, the second and the fourth number being inverted.

See more: fhlt-tqft-compact-lie-groups p.13
Convention: the line bundle is the family of its fibres; the inverse of a hermitian line is its conjugate, so θ is a map of four vectors, conjugate-linear in those of the inverted lines, that multiplies norms; (4.3) is evaluated on unit vectors, on which its value does not depend; G is any group. -/
structure HermitianLineCocycle (G : Type*) [Group G] where
  /-- The hermitian line over the pair `(x, y)`. -/
  K : G → G → Type
  /-- Each line is a normed group. -/
  [normedAddCommGroup : ∀ x y, NormedAddCommGroup (K x y)]
  /-- Each line is a complex inner product space. -/
  [innerProductSpace : ∀ x y, InnerProductSpace ℂ (K x y)]
  /-- Each line has dimension one. -/
  finrank_eq_one : ∀ x y, Module.finrank ℂ (K x y) = 1
  /-- The isometry of the triple `(x, y, z)`, as a map of four vectors. -/
  θ : ∀ x y z, K y z →ₗ[ℂ] K (x * y) z →ₗ⋆[ℂ] K x (y * z) →ₗ[ℂ] K x y →ₗ⋆[ℂ] ℂ
  /-- The maps `θ x y z` multiply norms. -/
  norm_θ : ∀ x y z a b c d, ‖θ x y z a b c d‖ = ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖
  /-- The cocycle condition, on a family of unit vectors. -/
  cocycle : ∀ u : ∀ x y, K x y, (∀ x y, ‖u x y‖ = 1) → ∀ x y z w : G,
    θ y z w (u z w) (u (y * z) w) (u y (z * w)) (u y z) *
      (θ (x * y) z w (u z w) (u (x * y * z) w) (u (x * y) (z * w)) (u (x * y) z))⁻¹ *
      θ x (y * z) w (u (y * z) w) (u (x * (y * z)) w) (u x (y * z * w)) (u x (y * z)) *
      (θ x y (z * w) (u y (z * w)) (u (x * y) (z * w)) (u x (y * (z * w))) (u x y))⁻¹ *
      θ x y z (u y z) (u (x * y) z) (u x (y * z)) (u x y) = 1

namespace HermitianLineCocycle

variable {G : Type*} [Group G] (τ : HermitianLineCocycle G)

instance (x y : G) : NormedAddCommGroup (τ.K x y) := τ.normedAddCommGroup x y

instance (x y : G) : InnerProductSpace ℂ (τ.K x y) := τ.innerProductSpace x y

/-- A frame of a 2-cocycle with values in hermitian lines: a vector of norm one in each of its
lines. -/
def Frame : Type _ :=
  {k : ∀ x y, τ.K x y // ∀ x y, ‖k x y‖ = 1}

/-- The value of `θ x y z` on the four vectors `k y z`, `k (x * y) z`, `k x (y * z)`, `k x y` of
a frame `k`, a unit of `ℂ`. -/
noncomputable def frameValue (k : τ.Frame) (x y z : G) : ℂˣ :=
  Units.mk0 (τ.θ x y z (k.1 y z) (k.1 (x * y) z) (k.1 x (y * z)) (k.1 x y)) (by
    rw [← norm_ne_zero_iff, τ.norm_θ, k.2, k.2, k.2, k.2]
    norm_num)

end HermitianLineCocycle

end groupCohomology
