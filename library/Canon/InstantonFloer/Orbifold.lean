/-
The orbifold metric of the 3-sphere along a link, its Hodge star, the extended Hessian of a
connection, and the smooth orbifold forms.
-/
import Canon.InstantonFloer.ArcLink
import Canon.InstantonFloer.Frame
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The orbifold metric along a link and the extended Hessian

Singular instantons along a link `K` in the 3-sphere are studied with a Riemannian metric that has
a cone singularity of angle `π` along `K`, so that the sphere becomes an orbifold with the group of
order two at the points of `K`.  Here the metric is built from a complex function `ζ` on the sphere
that vanishes exactly on `K` and is a submersion there: it is `g + Re(dζ ⊗ dζ̄) / (4 |ζ|)`, where
`g` is the round metric; in the local branched double cover with coordinate `w`, `w² = ζ`, the
second term is `|dw|²`.

A Riemannian metric is given by its Gram matrix `G` in the left-invariant frame of
`Canon.InstantonFloer.Frame`; forms are given by their components in that frame.

## Main definitions

* `SingularInstanton.IsDefiningFunction`, `SingularInstanton.coneMetric`: defining functions of a
  link, and the Gram matrix of the cone metric of a function.
* `SingularInstanton.starOne`, `SingularInstanton.starTwo`: the Hodge star on 1-forms and on
  2-forms.
* `SingularInstanton.extendedHessian`: the extended Hessian
  `(γ, b) ↦ (-d_A^* b, * d_A b - d_A γ)` of a connection.
* `SingularInstanton.pairNorm`: the pointwise norm of a pair of a 0-form and a 1-form.
* `SingularInstanton.IsOrbifoldSmooth`: the smooth orbifold sections among the pairs of forms on
  the complement of the link and the arc.
-/

open scoped Quaternion ContDiff RealInnerProductSpace ComplexConjugate
open Metric

noncomputable section

namespace SingularInstanton

variable {n : ℕ}

/-- A defining function of the link of `Γ`: a complex function on the unit quaternions that is
smooth on the sphere, vanishes on the sphere exactly at the points of the link, and whose
differential at each point of the link is onto (two of its derivatives along the left-invariant
frame are linearly independent over the reals). -/
def IsDefiningFunction (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ζ : ℍ[ℝ] → ℂ) : Prop :=
  SmoothOn ζ (sphere 0 1) ∧
    (∀ x : ℍ[ℝ], ‖x‖ = 1 → (ζ x = 0 ↔ ∃ i t, x = toQuaternion (Γ.link i t))) ∧
    ∀ i t, ∃ a b, (frameDeriv a ζ (toQuaternion (Γ.link i t)) *
      conj (frameDeriv b ζ (toQuaternion (Γ.link i t)))).im ≠ 0

/-- The Gram matrix, in the left-invariant frame of the 3-sphere, of the metric
`ǧ = g + Re(dζ ⊗ dζ̄) / (4 |ζ|)`, where `g` is the round metric and `ζ` a complex function:
`G_{ab} = δ_{ab} + Re(e_a(ζ) conj(e_b(ζ))) / (4 |ζ|)`.  When `ζ` is a defining function of a link
this is an orbifold metric with cone angle `π` along the link: in the branched double cover
`w² = ζ` it is the smooth metric `g + |dw|²`.  Where `ζ` vanishes the Gram matrix is the
identity. -/
def coneMetric (ζ : ℍ[ℝ] → ℂ) : Gram := fun x =>
  1 + Matrix.of fun a b => (frameDeriv a ζ x * conj (frameDeriv b ζ x)).re / (4 * ‖ζ x‖)

/-- The covariant derivative `d_A γ` of a Lie algebra valued function `γ`: the 1-form with
components `e_a(γ) + [A_a, γ]`. -/
def covDeriv (A : Form) (γ : ℍ[ℝ] → ℍ[ℝ]) (a : Fin 3) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  frameDeriv a γ x + ⁅A a x, γ x⁆

/-- The covariant exterior derivative `d_A b` of a Lie algebra valued 1-form `b`: the 2-form with
components `e_{a+1}(b_{a+2}) - e_{a+2}(b_{a+1}) - 2 b_a + [A_{a+1}, b_{a+2}] - [A_{a+2}, b_{a+1}]`
on `(e_{a+1}, e_{a+2})`. -/
def covCurl (A b : Form) (a : Fin 3) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  frameDeriv (a + 1) (b (a + 2)) x - frameDeriv (a + 2) (b (a + 1)) x - (2 : ℝ) • b a x +
    ⁅A (a + 1) x, b (a + 2) x⁆ - ⁅A (a + 2) x, b (a + 1) x⁆

/-- The covariant exterior derivative `d_A β` of a Lie algebra valued 2-form `β`, given by its
components on `(e_{a+1}, e_{a+2})`: the coefficient `∑ₐ (e_a(β_a) + [A_a, β_a])` of the 3-form
on `(e₁, e₂, e₃)`. -/
def covDiv (A β : Form) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ a, (frameDeriv a (β a) x + ⁅A a x, β a x⁆)

/-- The Hodge star of a 1-form `b` for the metric with Gram matrix `G`: the 2-form with
components `√(det G) ∑_d (G⁻¹)_{ad} b_d` on `(e_{a+1}, e_{a+2})`. -/
def starOne (G : Gram) (b : Form) (a : Fin 3) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  Real.sqrt (G x).det • ∑ d, (G x)⁻¹ a d • b d x

/-- The Hodge star of a 2-form `β`, given by its components on `(e_{a+1}, e_{a+2})`, for the
metric with Gram matrix `G`: the 1-form with components `(det G)^(-1/2) ∑_d G_{ad} β_d`. -/
def starTwo (G : Gram) (β : Form) (a : Fin 3) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  (Real.sqrt (G x).det)⁻¹ • ∑ d, G x a d • β d x

/-- The extended Hessian of the connection `d + A` for the metric with Gram matrix `G`, acting on
pairs `(γ, b)` of a Lie algebra valued function and a Lie algebra valued 1-form:
`(γ, b) ↦ (-d_A^* b, * d_A b - d_A γ)`, where `-d_A^* b = * d_A * b`.  This is the extended
Hessian of the Chern-Simons functional; the term of a perturbation is added separately. -/
def extendedHessian (G : Gram) (A : Form) (u : Pair) : Pair :=
  (fun x => (Real.sqrt (G x).det)⁻¹ • covDiv A (starOne G u.2) x,
    fun a x => starTwo G (covCurl A u.2) a x - covDeriv A u.1 a x)

/-- The pointwise norm of a pair `(γ, b)` of a function and a 1-form for the metric with Gram
matrix `G`: the square root of `|γ|² + ∑_{a,d} (G⁻¹)_{ad} ⟨b_a, b_d⟩`. -/
def pairNorm (G : Gram) (u : Pair) (x : ℍ[ℝ]) : ℝ :=
  Real.sqrt (‖u.1 x‖ ^ 2 + ∑ a, ∑ d, (G x)⁻¹ a d * ⟪u.2 a x, u.2 d x⟫)

/-- A pair `(γ, b)` of a function and a 1-form on the complement `V` of the link and the arc is a
smooth orbifold section of the adjoint bundle, for the metric with Gram matrix `G` and the model
connection `d + A`: its components are smooth on `V` with values in the imaginary quaternions,
and every iterate of the extended Hessian of `A` on it is bounded on `V` in the pointwise norm
of `G`.  By elliptic regularity in the local branched double covers, these are the sections that
extend smoothly over the orbifold. -/
def IsOrbifoldSmooth (V : Set ℍ[ℝ]) (G : Gram) (A : Form) (u : Pair) : Prop :=
  SmoothOn u.1 V ∧ (∀ a, SmoothOn (u.2 a) V) ∧
    (∀ x ∈ V, (u.1 x).re = 0 ∧ ∀ a, (u.2 a x).re = 0) ∧
    ∀ l : ℕ, ∃ C : ℝ, ∀ x ∈ V, pairNorm G ((extendedHessian G A)^[l] u) x ≤ C

end SingularInstanton
