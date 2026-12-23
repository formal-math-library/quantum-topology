/-
Connections on the trivial bundle over a domain in a Euclidean space: gauge equivalence, the
Coulomb gauge condition, and the integral norms of the curvature and of the connection form.
-/
import Canon.Gauge.Connection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Connections on a domain in Euclidean space

The trivial bundle over a subset `s` of a normed space, such as an open or a closed ball, carries
the connections `d + a`, where `a` is a one-form on `s`, smooth up to the edge of `s`, with values
in the Lie algebra of the structure group.  On a Euclidean space one has the Coulomb gauge
condition `d* a = 0` and the integral norms `‖F‖_{L²}` and `‖a‖_{L²_1}`.

## Main definitions

* `Gauge.DomainConnection G s`: connections on the trivial bundle over `s`.
* `Gauge.DomainConnection.GaugeEquivalentOn`: gauge equivalence over a smaller domain.
* `Gauge.DomainConnection.IsCoulombGauge`: the condition `d* a = 0`.
* `Gauge.DomainConnection.curvatureL2Norm`: the `L²` norm of the curvature.
* `Gauge.DomainConnection.sobolevNorm`: the `L²_1` norm of the connection form.
-/

open Set MeasureTheory
open scoped ContDiff ENNReal Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A connection `d + a` on the trivial `G`-bundle over the subset `s` of the normed space `E`,
for a group `G` of matrices: a one-form `a` on `s`, smooth within `s`, with values in the Lie
algebra of `G`.

See more: standard textbooks
Convention: `s` has unique derivatives at all its points, as an open set or a convex body has, and smooth on `s` means smooth up to its edge; a connection is a form on `s` alone, extended by the fixed default `0` outside `s`; `s` is measurable wherever a norm is taken. -/
structure DomainConnection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Submonoid 𝔸) (s : Set E) where
  /-- The connection form. -/
  form : E → E →L[ℝ] 𝔸
  /-- The domain has unique derivatives. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- The form is smooth on the domain. -/
  smoothOn : ContDiffOn ℝ ∞ form s
  /-- The form takes its values in the Lie algebra. -/
  mem_lieAlgebra : ∀ x ∈ s, ∀ v, form x v ∈ lieAlgebra G
  /-- The form is zero outside the domain. -/
  form_eq_zero : ∀ x ∉ s, form x = 0

namespace DomainConnection

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Submonoid 𝔸} {s t : Set E}

/-- The derivative `∂ᵤ (a v)` of the component `a v` of the connection form along `u`, taken
within the domain. -/
def partialDeriv (A : DomainConnection G s) (x u v : E) : 𝔸 :=
  fderivWithin ℝ A.form s x u v

/-- The curvature `F = da + a ∧ a` on two vectors:
`F (u, v) = ∂ᵤ (a v) - ∂ᵥ (a u) + a u * a v - a v * a u`. -/
def curvature (A : DomainConnection G s) (x u v : E) : 𝔸 :=
  A.partialDeriv x u v - A.partialDeriv x v u +
    (A.form x u * A.form x v - A.form x v * A.form x u)

/-- The connection `d + a` on `s` is gauge equivalent over `t ⊆ s` to the connection `d + a'` on
`t`: there is a smooth map `g` on `t` with values in `G`, invertible with inverse in `G`, such
that `a' = g⁻¹ a g + g⁻¹ dg` on `t`.

See more: standard textbooks
Convention: gauge transformations act by `g⁻¹ a g + g⁻¹ dg`, as in `Gauge.GaugeTransformation.Carries`; inverses are `Ring.inverse`, taken only at invertible values; `t` may be smaller than `s`, and nothing is asked at the points outside `t`. -/
def GaugeEquivalentOn (A : DomainConnection G s) (A' : DomainConnection G t) : Prop :=
  t ⊆ s ∧ ∃ g : E → 𝔸, ContDiffOn ℝ ∞ g t ∧
    (∀ x ∈ t, g x ∈ G ∧ IsUnit (g x) ∧ Ring.inverse (g x) ∈ G) ∧
    ∀ x ∈ t, ∀ v, A'.form x v =
      Ring.inverse (g x) * A.form x v * g x + Ring.inverse (g x) * fderivWithin ℝ g t x v

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The connection form satisfies the Coulomb gauge condition `d* a = 0` on its domain: for an
orthonormal basis `e` of the Euclidean space, `∑ i, ∂ᵢ (a eᵢ) = 0` at every point.

See more: standard textbooks
Convention: the codifferential of the trivial connection is meant, with no boundary condition; the sign of `d*` does not matter here, and the sum is the same for every orthonormal basis. -/
def IsCoulombGauge {G : Submonoid 𝔸} {s : Set E} (A : DomainConnection G s) : Prop :=
  ∀ x ∈ s, ∑ i, A.partialDeriv x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) = 0

variable [MeasurableSpace E] [BorelSpace E] {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
  [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)] {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)}
  {s : Set E}

/-- The `L²` norm `(∫ₛ |F|²)^(1/2)` of the curvature, an element of `[0, ∞]`.

See more: standard textbooks
Convention: `|F|²` is the sum of the squared absolute values of the entries of `F (eᵢ, eⱼ)` over the pairs `i < j` of an orthonormal basis, that is, the invariant norm `-tr X²` on skew-Hermitian matrices; the measure is Lebesgue measure. -/
def curvatureL2Norm (A : DomainConnection G s) : ℝ≥0∞ :=
  (∫⁻ x in s, ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j, ∑ p, ∑ q,
    ‖A.curvature x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j) p q‖ ^ 2)) ^
      (1 / 2 : ℝ)

/-- The Sobolev norm `(∫ₛ |a|² + |∇a|²)^(1/2)` of class `L²_1` of the connection form, an element
of `[0, ∞]`.

See more: standard textbooks
Convention: the sums run over the components `a eᵢ` in an orthonormal basis and their partial derivatives, the squared norm of a matrix being the sum of the squared absolute values of its entries; for the smooth forms considered weak derivatives are the partial derivatives; only the class `L²_1` is meant, that is, square integrability and one derivative, and its norm is taken in the Hilbert form, which is equivalent to the sum of the `L²` norms of `a` and of `∇a`: it is at most that sum, and at least the sum divided by `√2`. -/
def sobolevNorm (A : DomainConnection G s) : ℝ≥0∞ :=
  (∫⁻ x in s, ENNReal.ofReal ((∑ i, ∑ p, ∑ q, ‖A.form x (stdOrthonormalBasis ℝ E i) p q‖ ^ 2) +
    ∑ i, ∑ j, ∑ p, ∑ q, ‖A.partialDeriv x (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E j) p q‖ ^ 2)) ^ (1 / 2 : ℝ)

end DomainConnection

end Gauge
