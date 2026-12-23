import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants of maps between two-term complexes of free modules

A complex of finite free modules `R^n₀ → R^n₁` in degrees `0` and `1` has the determinant line
`det R^n₀ ⊗ (det R^n₁)⁻¹`, with a standard generator. A quasi-isomorphism of two such complexes
sends generator to a multiple of generator; this file defines that multiple.
-/

universe u

open Matrix

namespace Matrix

variable {R : Type u} [CommRing R] {n₀ n₁ m₀ m₁ : ℕ}

/-- The square matrix on `R^n₀ ⊕ R^m₁ → R^m₀ ⊕ R^n₁` made of a map `f₀` in degree `0`, the
differential `d` of the source and two further blocks `u`, `v`, numbered lexicographically. -/
def coneBlock (f₀ : Matrix (Fin m₀) (Fin n₀) R) (d : Matrix (Fin n₁) (Fin n₀) R)
    (u : Matrix (Fin m₀) (Fin m₁) R) (v : Matrix (Fin n₁) (Fin m₁) R)
    (h : m₀ + n₁ = n₀ + m₁) : Matrix (Fin (m₀ + n₁)) (Fin (m₀ + n₁)) R :=
  (fromBlocks f₀ u d v).submatrix finSumFinEquiv.symm (finSumFinEquiv.symm ∘ Fin.cast h)

/-- `δ` is the determinant of the map `(f₀, f₁)` from the complex `d : R^n₀ → R^n₁` to the complex
`d' : R^m₀ → R^m₁`, both in degrees `0` and `1`: the scalar by which the induced map
`det R^n₀ ⊗ (det R^n₁)⁻¹ → det R^m₀ ⊗ (det R^m₁)⁻¹` multiplies standard generators. It is
computed from the cone `R^n₀ → R^m₀ ⊕ R^n₁ → R^m₁` of the map: for a section `(u, v)` of the
last map, the determinant of the block matrix `((f₀, u), (d, v))` times `(-1) ^ (n₁ (m₁ + 1))`,
required to be a unit, which says that the cone is exact. The pair `(f₀, f₁)` is required to be a
map of complexes, so that `δ` does not depend on the section.

See more: Knudsen–Mumford, The projectivity of the moduli space of stable curves I, Theorem 1
Convention: the sign makes the determinant of a composite the product of the determinants and that of an isomorphism `det f₀ / det f₁`. -/
def IsTwoTermDet (d : Matrix (Fin n₁) (Fin n₀) R) (d' : Matrix (Fin m₁) (Fin m₀) R)
    (f₀ : Matrix (Fin m₀) (Fin n₀) R) (f₁ : Matrix (Fin m₁) (Fin n₁) R) (δ : R) : Prop :=
  d' * f₀ = f₁ * d ∧
  ∃ (h : m₀ + n₁ = n₀ + m₁) (u : Matrix (Fin m₀) (Fin m₁) R) (v : Matrix (Fin n₁) (Fin m₁) R),
    f₁ * v - d' * u = 1 ∧ IsUnit δ ∧
      δ = (-1) ^ (n₁ * (m₁ + 1)) * (coneBlock f₀ d u v h).det

end Matrix
