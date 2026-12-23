/-
Solutions of the linearised equations in a doubly weighted space along a link.
-/
import Canon.Gauge.NahmPole.KernelElement
import Canon.Gauge.NahmPole.Knot.WeightedSpaces

/-!
# Solutions of the linearised equations in `R^μ s^ν L²`

Along a link in the boundary the weights are powers of the distance `R` to the link and of
`s = y / R`.  As `R` is bounded and `y` is at most a multiple of it, `R^μ s^ν L²` lies in `y^λ L²`
for some `λ`, where solutions of the gauge-fixed linearised equations are defined.

## Main definition

* `FurtherNotions.NahmPole.IsKnotKernelElement g F 𝒰 hρ mu nu ψ`: a solution in `R^μ s^ν L²`.
-/

open MeasureTheory KapustinWitten
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherNotions.NahmPole

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- The pair of adjoint one-forms with components `ψ c` in the charts of the atlas is a **solution
of `L (a, ϕ) = 0` in `R^μ s^ν L²`**, `L` the gauge-fixed linearisation at `(A, Φ)`, `R = ρ` a
distance to a link in the boundary and `s = y / R`: it is a solution in some `y^λ L²`, and in every
chart `R^{-μ} s^{-ν} ψ c` is square integrable for `dx dy`.  Here `λ` may be any number that is at
most `μ` and `ν`: `FurtherNotions.NahmPole.isKnotKernelElement_iff_isKernelElement`.

See more: standard textbooks
Convention: `R^{-μ} s^{-ν} = R^{ν-μ} y^{-ν}`; that `λ` exists is no restriction, as `R^μ s^ν L²` lies in `y^λ L²` for `λ` at most `μ` and `ν`; `R` is any distance to the link up to bounded factors. -/
def IsKnotKernelElement (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (𝒰 : Atlas P o) {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}
    (_hρ : IsKnotDistance K ρ) (mu nu : ℝ)
    (ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) : Prop :=
  (∃ lam, IsKernelElement g F 𝒰 lam ψ) ∧
    ∀ c, MemLp (fun z => 𝒰.radialPower ρ (nu - mu) c z • z 3 ^ (-nu) • ψ c z) 2
      (volume.restrict (𝒰.region c))

end FurtherNotions.NahmPole

end
