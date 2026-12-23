/-
The framed HOMFLYPT skein algebra of the torus and its elements along slopes.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.Homfly.FramedSkein.TorusPlacement
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The framed HOMFLYPT skein algebra of the torus

The torus is `Circle × Circle`, the point `(z, w)` standing for the class in `ℝ²/ℤ²` of a pair of
arguments divided by `2π`; a matrix `γ ∈ SL₂(ℤ)` acts by monomials.

## Main definitions

* `Homfly.TorusAlgebra v s`: the algebra `H`, the skein of the thickened torus.
* `Homfly.TorusAlgebra.mappingClassMap a z δ γ`: the map of `H` induced by `γ`.
* `Homfly.TorusAlgebra.decorate a z δ γ`: decoration of the curve of class `γ (1, 0)`.
* `Homfly.TorusAlgebra.IsSlopePowerSum v s x P`: the element `P` is `P_x`.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Matrix

variable {K : Type*} [Field K]

/-- The skein algebra `H = H(T²)` of the torus over `K`: the framed HOMFLYPT skein of the thickened
torus at `a = v⁻¹`, `z = s - s⁻¹`, `δ = (v⁻¹ - v) / (s - s⁻¹)`.  Its product is
`Homfly.FramedSkeinAlgebra.mul`, a link placed above another, and its unit is the empty link.

See more: morton-samuelson-homflypt-skein-algebra p.9
See more: morton-samuelson-homflypt-skein-algebra p.18
Convention: any field and units v, s for the source's ring R, δ being 0 where s = s⁻¹; the interval is the whole line; a small unknot is δ times the empty link (ev(P₁)·1), which the two printed relations leave open; `*` stacks the first link above; Circle × Circle is oriented first factor first. -/
abbrev TorusAlgebra (v s : Kˣ) : AlgCat K :=
  AlgCat.of K (FramedSkein (Skein.thickenedOrientation Surface.torusOrientation) (↑v⁻¹ : K)
    ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)))

namespace TorusAlgebra

open TorusPlacement

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The map of the skein of the torus induced by the diffeomorphism of the torus given by the
matrix `γ ∈ SL₂(ℤ)`, times the identity of the interval.

See more: morton-samuelson-homflypt-skein-algebra p.9
Convention: γ acts on column vectors; on Circle × Circle it is (z, w) ↦ (z^γ₀₀ w^γ₀₁, z^γ₁₀ w^γ₁₁). -/
def mappingClassMap (γ : SpecialLinearGroup (Fin 2) ℤ) :
    FramedSkein (Skein.thickenedOrientation Surface.torusOrientation) a z δ →ₗ[R]
      FramedSkein (Skein.thickenedOrientation Surface.torusOrientation) a z δ :=
  FramedSkein.map (o := Skein.thickenedOrientation Surface.torusOrientation)
    (o' := Skein.thickenedOrientation Surface.torusOrientation) (j := thickMatrix γ)
    a z δ (contMDiff_thickMatrix γ) (injective_thickMatrix γ) (preserves_thickMatrix γ)

/-- Decoration of the framed curve of class `γ (1, 0)` on the middle torus: the map of skeins
induced by the embedding of the thickened annulus which takes the core, run counterclockwise, to
this curve and the annulus into the torus.

See more: morton-samuelson-homflypt-skein-algebra p.11
Convention: the neighbourhood of the curve is the image under γ of the annulus of the points (z, exp (i arctan y)). -/
def decorate (γ : SpecialLinearGroup (Fin 2) ℤ) :
    FramedSkein (Skein.thickenedOrientation Skein.annulusOrientation) a z δ →ₗ[R]
      FramedSkein (Skein.thickenedOrientation Surface.torusOrientation) a z δ :=
  FramedSkein.map (o := Skein.thickenedOrientation Skein.annulusOrientation)
    (o' := Skein.thickenedOrientation Surface.torusOrientation) (j := slopeEmbedding γ)
    a z δ (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ) (preserves_slopeEmbedding γ)

variable (v s : Kˣ)

/-- The element `P` is `P_x`: the vector `x` is `k x₀` with `x₀` primitive and `k > 0`, and `P`
is the curve of class `x₀` on the torus decorated by the power sum `P_k`, the parameter `s` being
such that `s^j - s^(-j)` is invertible for `1 ≤ j ≤ k`.

See more: morton-samuelson-homflypt-skein-algebra p.10
Convention: the source's ring inverts every s^j - s^(-j), and only j ≤ k is asked here; the curve is the image of the first axis under a matrix γ of SL₂(ℤ) with first column x₀, so that P is a relation in x; the choice of γ is immaterial and P is unique. -/
def IsSlopePowerSum (x : ℤ × ℤ) (P : TorusAlgebra v s) : Prop :=
  (∀ j : ℕ, 0 < j → j ≤ Int.gcd x.1 x.2 → (s : K) ^ (2 * j) ≠ 1) ∧
    ∃ (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), 0 < k ∧
      x = ((k : ℤ) * γ 0 0, (k : ℤ) * γ 1 0) ∧ P = decorate _ _ _ γ (FramedAnnulus.powerSum v s k)

end TorusAlgebra

end Homfly
