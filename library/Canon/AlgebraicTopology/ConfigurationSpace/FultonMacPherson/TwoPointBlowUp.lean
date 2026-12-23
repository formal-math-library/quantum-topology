import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson

open Set Filter Metric Topology Manifold
open scoped ContDiff ENNReal

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)

attribute [local instance] Manifold.RealBlowUp.topologicalSpace Manifold.RealBlowUp.chartedSpace

namespace SphereConfigurationSpace

variable {d n : ℕ}

/-- `C̄_2(S^d, ∞) = Bℓ(Bℓ(S^d × S^d, Σ₀), cl(Σ₁ - Σ₀))`: a blow-up of `S^d × S^d` at `Σ₀`, a
blow-up of it along an embedded `d`-submanifold (a smooth manifold modelled on `K`, `dim F = d`,
included by a smooth topological embedding with injective differential) with image the closure of
the preimage of `Σ₁ - Σ₀`, whose boundary is its part on `∂Bℓ(S^d × S^d, Σ₀)` and meets it
transversally (at each boundary point some tangent vector goes strictly into the interior), and a
homeomorphism (only topological) to `C̄_2(S^d, ∞)` over `S^d × S^d`.
Not claimed: that the image has three components, as the source says of it.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§2.3, unnumbered.
Catalogue: ht-con-explicit-construction-of-c-2-s-d-via-iterated-real-blow-up. -/
structure TwoPointBlowUp (d : ℕ) {E₁ H₁ E₂ H₂ F G : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (K : ModelWithCorners ℝ F G) where
  /-- The blow-up `Bℓ(S^d × S^d, Σ₀)`. -/
  first : RealBlowUp.{0} ((𝓡 d).prod (𝓡 d)) I₁ 𝓘(ℝ, 𝔼 0)
    (fun _ : 𝔼 0 => (EuclideanSpace.northPole d, EuclideanSpace.northPole d))
  /-- The source of the second centre (three `d`-manifolds with boundary). -/
  centre : Type
  [centreTopology : TopologicalSpace centre]
  [centreCharted : ChartedSpace G centre]
  /-- The inclusion of the second centre. -/
  centreIncl : centre → first.carrier
  range_centreIncl : range centreIncl = closure (first.blowDown ⁻¹' (sigmaOne d \ sigmaZero d))
  /-- The second centre is a smooth manifold. -/
  [centreManifold : IsManifold K ∞ centre]
  /-- The second centre is `d`-dimensional. -/
  finrank_eq : Module.finrank ℝ F = d
  contMDiff_centreIncl : ContMDiff K I₁ ∞ centreIncl
  isEmbedding_centreIncl : IsEmbedding centreIncl
  injective_mfderiv_centreIncl : ∀ p, Function.Injective (mfderiv K I₁ centreIncl p)
  /-- The boundary of the second centre is its part on `∂Bℓ(S^d × S^d, Σ₀)`. -/
  preimage_boundary : centreIncl ⁻¹' I₁.boundary first.carrier = K.boundary centre
  /-- Transversality there: some tangent vector goes strictly into the interior. -/
  transverse_boundary : ∀ p ∈ K.boundary centre, ∃ v : TangentSpace K p,
    ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I₁ (centreIncl p) (centreIncl p) +
      t • (show E₁ from mfderiv K I₁ centreIncl p v) ∈ interior (range I₁)
  /-- The second blow-up. -/
  second : RealBlowUp.{0} I₁ I₂ K centreIncl
  /-- The identification with `C̄_2(S^d, ∞)`. -/
  homeomorph : second.carrier ≃ₜ FultonMacPherson d 2
  position_homeomorph : ∀ b, ((homeomorph b).1.1 (some 0), (homeomorph b).1.1 (some 1)) =
    first.blowDown (second.blowDown b)

end SphereConfigurationSpace
