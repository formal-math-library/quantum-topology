/-
Gauge equivalence of fields on the interior of a four-manifold with boundary.
-/
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.Gauge.NahmPole

/-!
# Gauge equivalence of fields

A gauge transformation of the fields of the Kapustin–Witten equations is an automorphism of the
bundle over the interior of the manifold.  With the Nahm pole boundary condition it is the identity
at the boundary.

## Main definition

* `FurtherNotions.NahmPole.IsGaugeEquivalent F F'`: such a transformation turns `F` into `F'`.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Topology

noncomputable section

universe w

namespace FurtherNotions.NahmPole

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- The fields `F' = (A', Φ')` are **gauge equivalent** to the fields `F = (A, Φ)` under the gauge
transformations of the Nahm pole boundary condition: there is an automorphism `h` of the bundle over
the interior that is the identity at `y = 0`, with `A' = h⁻¹ A h + h⁻¹ dh` and `Φ' = h⁻¹ Φ h`.

At every boundary point `h` tends to the identity and `y dh` to zero.  So `h⁻¹ dh` is less singular
than `1 / y`, as `A` is by the boundary condition, which `h` keeps. Between fields with Nahm poles
the condition on `y dh` follows from the other one, so there the gauge transformations are those
that are trivial at `y = 0` (`FurtherNotions.NahmPole.isGaugeEquivalent_iff_of_isNahmPole`).

See more: mazzeo-witten-nahm-pole-boundary p.11
Convention: gauge transformations are smooth for `y > 0`, and trivial at `y = 0` means that they tend to the identity there, and `y` times their first derivatives to zero; they need not be smooth up to `y = 0`, where the fields are singular. -/
def IsGaugeEquivalent (F F' : Fields P) : Prop :=
  ∃ h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ,
    (∀ i, ∀ x ∈ (interiorBundle P).baseSet i,
      F'.connection.form i x = h.pullbackForm F.connection i i x ∧
      ∀ v, F'.higgs.1 i x v = Ring.inverse (h.toFun i i x) * F.higgs.1 i x v * h.toFun i i x) ∧
    ∀ i, ∀ x ∈ P.baseSet i ∩ (𝓡∂ 4).boundary W,
      Tendsto (h.toFun i i) (comap Subtype.val (𝓝 x)) (𝓝 1) ∧
      ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, x ∈ φ.source → ∀ μ,
        Tendsto (fun y : interiorOpens W =>
            coords φ y 3 • mvfderiv (𝓡∂ 4) (h.toFun i i) y (frame φ (coords φ y) μ))
          (comap Subtype.val (𝓝 x)) (𝓝 0)

end FurtherNotions.NahmPole

end
