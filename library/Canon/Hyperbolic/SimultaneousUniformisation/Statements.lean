/-
Simultaneous uniformisation of two marked complex structures by a quasi-Fuchsian representation.
-/
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Geometry.Manifold.SurfaceComplexStructure
import Canon.Hyperbolic.SimultaneousUniformisation
import Canon.Manifold.Orientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Simultaneous uniformisation

A complex structure on the surface `S` is a field `J` of endomorphisms of its tangent spaces
with `J² = -1`, marked by the identity map of `S`.  It induces the orientation in which every
basis `(v, J v)` is positive.

## Main statements

* `Hyperbolic.simultaneous_uniformisation`: the theorem of Bers.
-/

open scoped Manifold MatrixGroups ContDiff

namespace Hyperbolic

universe u

/-- Bers's simultaneous uniformisation.  Let `S` be a closed surface of genus at least two with
orientation `o`, let `X` be a complex structure on `S` inducing `o` and `Y` one inducing `-o`,
and let `s₀` be a base point.  Then some representation of `π₁(S, s₀)` in `PSL(2, ℂ)` uniformises
`X` and `Y` simultaneously, and the representations that do so are exactly its conjugates.

Catalogue: qt-thm-w-step-simultaneous-uniformisation
-/
theorem simultaneous_uniformisation {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    [Fact (Module.finrank ℝ ℂ = 2)]
    {genus : ℕ} (hgenus : Surface.HasGenus S genus) (hgenus_two : 2 ≤ genus)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (X Y : Surface.ComplexStructure ℂ S)
    (hX : ∀ (s : S) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s)),
      b 1 = X.J s (b 0) →
        (b.reindex (finCongr Complex.finrank_real_complex.symm)).orientation = o.toFun s)
    (hY : ∀ (s : S) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s)),
      b 1 = Y.J s (b 0) →
        (b.reindex (finCongr Complex.finrank_real_complex.symm)).orientation = -o.toFun s)
    (s₀ : S) :
    ∃ ρ₀ : FundamentalGroup S s₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      ∀ ρ : FundamentalGroup S s₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
        UniformisesPair X Y ρ ↔
          ∃ a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, ∀ γ, ρ γ = a * ρ₀ γ * a⁻¹ :=
  sorry

end Hyperbolic
