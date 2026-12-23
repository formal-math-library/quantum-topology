/-
Gauge transformations of the trivial principal bundle for a matrix group, their action on
connections, and gauge equivalence of connections.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Canon.Gauge.Connection

/-!
# Gauge transformations and gauge equivalence

Let `M` be a smooth manifold and `G` a group of matrices, given as a multiplicative submonoid of a
real normed algebra `𝔸`.  A gauge transformation of the trivial principal `G`-bundle over `M` is a
smooth map `g : M → G` whose values are invertible with inverse in `G`.  It acts on connections by
`g · A = g⁻¹ A g + g⁻¹ dg`, and two connections are gauge equivalent when a gauge transformation
carries one to the other.

## Main definitions

* `Gauge.GaugeTransformation I M G`: smooth maps from `M` to `𝔸` with values in `G` that are
  invertible with inverse in `G`.
* `Gauge.GaugeTransformation.Carries g A A'`: the connection `A'` is `g⁻¹ A g + g⁻¹ dg`.
* `Gauge.GaugeEquivalent A A'`: some gauge transformation carries `A` to `A'`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A gauge transformation of the trivial principal `G`-bundle over the manifold `M`, where `G` is
a group of matrices, given as a submonoid of the normed algebra `𝔸`: a smooth map `g` from `M` to
`𝔸` all of whose values lie in `G`, are invertible in `𝔸` and have their inverses in `G`.

See more: freed-remarks-chern-simons p.6
Convention: inverses are Mathlib's `Ring.inverse`, whose default zero at elements that are not invertible is never reached, the values being invertible; `G` is a submonoid of `𝔸`, as Mathlib gives `SU(n)`; gauge transformations are the smooth maps into its group of invertible elements. -/
structure GaugeTransformation [IsManifold I ∞ M] (G : Submonoid 𝔸) where
  /-- The underlying map to the algebra `𝔸`. -/
  toFun : M → 𝔸
  /-- The map is smooth. -/
  smooth' : ContMDiff I 𝓘(ℝ, 𝔸) ∞ toFun
  /-- The map takes its values in `G`. -/
  mem' : ∀ x : M, toFun x ∈ G
  /-- The values of the map are invertible in `𝔸`. -/
  isUnit' : ∀ x : M, IsUnit (toFun x)
  /-- The inverses of the values of the map lie in `G`. -/
  inverse_mem' : ∀ x : M, Ring.inverse (toFun x) ∈ G

variable {I M}
variable {G : Submonoid 𝔸}

instance : CoeFun (GaugeTransformation I M G) fun _ => M → 𝔸 :=
  ⟨GaugeTransformation.toFun⟩

/-- The gauge transformation `g` carries the connection `A` to the connection `A'`: one has
`A' = g⁻¹ A g + g⁻¹ dg`, that is, for every point `x` and tangent vector `v` at `x`,
`A' v = (g x)⁻¹ * A v * g x + (g x)⁻¹ * dg v`, where `dg v` is the derivative of `g` at `x` along
`v`, an element of `𝔸`.  The inverse is taken in `𝔸`, with `Ring.inverse`; every value of `g` is
invertible, so this is the inverse of `g x`. -/
def GaugeTransformation.Carries (g : GaugeTransformation I M G) (A A' : Connection I M G) : Prop :=
  ∀ (x : M) (v : TangentSpace I x),
    A' x ![v] = Ring.inverse (g x) * A x ![v] * g x +
      Ring.inverse (g x) * NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v)

/-- Two connections `A` and `A'` on the trivial principal `G`-bundle over `M` are gauge equivalent
when some gauge transformation `g` carries `A` to `A'`, that is, `A' = g⁻¹ A g + g⁻¹ dg`.

See more: freed-remarks-chern-simons p.6 ; ohtsuki-problems-invariants p.103
Convention: the inverse `g⁻¹` is taken in the algebra `𝔸` with Mathlib's `Ring.inverse`; the values of a gauge transformation are invertible, so its default value on elements that are not invertible is never reached. -/
def GaugeEquivalent (A A' : Connection I M G) : Prop :=
  ∃ g : GaugeTransformation I M G, g.Carries A A'

end Gauge
