/-
Polyhomogeneity of fields in the charts of an atlas.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Gauge.NahmPole.Polyhomogeneous

/-!
# Polyhomogeneous fields

Fields on a four-manifold with boundary are polyhomogeneous at `y = 0` in a chart of an atlas when
their components there are, on the core with its boundary part.  For a pair of adjoint one-forms
given up to null sets this is asked of some representative.

## Main definitions

* `KapustinWitten.Fields.IsPolyhomogeneousIn F 𝒰 c`: `A` and `Φ` are polyhomogeneous in the chart
  `c`.
* `KapustinWitten.Atlas.IsPolyhomogeneousIn 𝒰 c ψ`: `ψ` is, up to a null set.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Bundle

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- The core of a chart of the atlas in its coordinates, with its part in `y = 0`. -/
def Atlas.coreDomain (𝒰 : Atlas P o) (c : Fin 𝒰.size) : Set Coord :=
  domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' 𝒰.core c

/-- The fields `(A, Φ)` are **polyhomogeneous at the boundary in the chart** `c` of the atlas:
in its coordinates and trivialisation the components of the connection and of the one-form are
polyhomogeneous at `y = 0` on the core with its boundary part.

See more: mazzeo-witten-nahm-pole-boundary p.40
Convention: componentwise, in the given trivialisation, so it depends on the gauge; leading terms with negative exponents, such as the pole, are allowed. -/
def Fields.IsPolyhomogeneousIn (F : Fields P) (𝒰 : Atlas P o) (c : Fin 𝒰.size) : Prop :=
  IsPolyhomogeneousOn (𝒰.coreDomain c) (F.connectionIn (𝒰.chart c) (𝒰.triv c)) ∧
    IsPolyhomogeneousOn (𝒰.coreDomain c) (F.higgsIn (𝒰.chart c) (𝒰.triv c))

/-- The pair of adjoint one-forms with the components `ψ` in the chart `c` of the atlas, given up
to null sets, is **polyhomogeneous at the boundary** in that chart: for `y > 0` in the core it is
almost everywhere a function that is polyhomogeneous at `y = 0` there.

See more: mazzeo-witten-nahm-pole-boundary p.40
Convention: square integrable fields are classes up to null sets, so a representative is meant. -/
def Atlas.IsPolyhomogeneousIn (𝒰 : Atlas P o) (c : Fin 𝒰.size)
    (ψ : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) : Prop :=
  ∃ f, ψ =ᵐ[volume.restrict (𝒰.region c)] f ∧ IsPolyhomogeneousOn (𝒰.coreDomain c) f

end KapustinWitten

end
