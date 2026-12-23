/-
Solutions of the linearised equations in a weighted space.
-/
import Canon.Gauge.NahmPole.EdgeSobolev

/-!
# Solutions of the linearised equations in `y^λ L²`

A pair of adjoint one-forms in `y^λ L²` solves the gauge-fixed linearised equations in the weak
sense when, in every chart, it is annihilated by the formal transpose of the operator applied to
every test section of the dual bundle with compact support in the interior.

## Main definitions

* `KapustinWitten.transposedLinearization g F φ i η z`: the formal transpose `Lᵗ η` at `z`, a
  covector on the values of `(a, ϕ)`.
* `KapustinWitten.IsKernelElement g F 𝒰 lam ψ`: a weak solution in `y^λ L²`.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- The **formal transpose** `Lᵗ η` of the linearisation `L = ∑ S^μ ∂_μ + B` in the chart `φ` and
the trivialisation `i`, applied to a section `η` of the dual of the bundle in which `L` takes its
values: at the point `z` it is the covector `p ↦ η (B p) - ∑ ∂_μ (η (S^μ p))` on the values `p` of
`(a, ϕ)`. -/
def transposedLinearization (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (η : Coord → Target 𝔸 →L[ℝ] ℝ) (z : Coord) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) : ℝ :=
  η z (linearization g F φ i z ((p.1, 0), (p.2, 0))) -
    ∑ μ, fderiv ℝ
      (fun v => η v (linearization g F φ i v ((0, Pi.single μ p.1), (0, Pi.single μ p.2)))) z
      (Pi.single μ 1)

/-- The pair of adjoint one-forms with components `ψ c` in the charts of the atlas is a
**solution of `L (a, ϕ) = 0` in `y^λ L²`**, `L` the gauge-fixed linearisation at `(A, Φ)`: in
every chart `y^{-λ} ψ c` is square integrable for `dx dy` with values in the Lie algebra, on
overlaps the components agree, and it is a weak solution in the interior: for every smooth section
`η` with compact support there of the dual of the bundle in which `L` takes its values the
integral of the pairing of `Lᵗ η` with `ψ c` vanishes.

See more: mazzeo-witten-nahm-pole-boundary p.42
See more: mazzeo-witten-nahm-pole-boundary p.43
Convention: the source's `L Ψ = f`, `Ψ ∈ y^(λ₀+1/2) L²`, at `f = 0`, read distributionally: derivatives move to test sections of the dual bundle in the chart; components are functions up to null sets; weight `y^λ`, `λ = λ₀ + 1/2`, `y` each chart's normal coordinate; `𝔸` is complete. -/
structure IsKernelElement [CompleteSpace 𝔸]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (𝒰 : Atlas P o) (lam : ℝ)
    (ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) : Prop where
  /-- In each chart `y^{-λ} ψ` is square integrable. -/
  memLp : ∀ c, MemLp (fun z => z 3 ^ (-lam) • ψ c z) 2 (volume.restrict (𝒰.region c))
  /-- The values lie in the Lie algebra. -/
  mem_fieldValues : ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c), ψ c z ∈ fieldValues G
  /-- On overlaps the components are those of one pair of adjoint one-forms. -/
  change_eq : ∀ c d, ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d → ∀ μ,
    (ψ c z).1 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z ((ψ d (𝒰.change c d z)).1 ν) ∧
      (ψ c z).2 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z ((ψ d (𝒰.change c d z)).2 ν)
  /-- The equation holds weakly in the interior: `∫ ⟨Lᵗ η, ψ⟩ = 0` for all test sections `η`. -/
  integral_eq_zero : ∀ c, ∀ η : Coord → Target 𝔸 →L[ℝ] ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ 𝒰.region c →
      ∫ z in 𝒰.region c,
        transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z (ψ c z) = 0

end KapustinWitten

end
