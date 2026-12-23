import Canon.Gauge.FramedFlatBundle
import Canon.Gauge.LoopContribution
import Canon.Manifold.GravitationalChernSimons
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Metric independence of perturbative Chern–Simons graph integrals

The theorem of Axelrod and Singer: around an acyclic flat connection the contributions of the
connected trivalent graphs, corrected by multiples of the gravitational Chern–Simons integral, are
invariants of the framed manifold with the gauge class of the connection.
-/

open scoped Manifold ContDiff

namespace Gauge

/-- **Axelrod–Singer invariance of perturbative Chern–Simons theory.** For a Lie algebra `𝔤` with
an inner product `B` there are constants `c l` such that, for every compact group `G` with this
Lie algebra for which `B` is invariant, there are numbers `F l X`, for the framed closed oriented
three-manifolds `X` with a flat connection on a principal `G`-bundle, with the following properties
whenever the connection of `X` is acyclic:

* `F l X` is unchanged under orientation-preserving diffeomorphisms that carry framing, bundle and
  connection along, the gauge transformations being the case of the identity of the manifold;
* for every metric the twisted Laplacian is invertible, the integral `CS_grav` is well defined, and
  `d* Δ⁻¹` has a kernel `L`, unique off the diagonal and equal to its smooth part on the diagonal;
* the form of every trivalent graph, made of a copy of `L` on each edge, also from a vertex to
  itself, and read in any orthonormal basis at any points of the fibres, extends smoothly to the
  compactified configurations;
* the contribution `I_l` of the connected trivalent graphs with `2l` vertices is well defined, and
  `I_l + c l • CS_grav = F l X`.

Catalogue: qt-thm-w-axelrodsinger-metric-independence-of-perturbativ
First proved or stated (we believe): Axelrod, Singer (1992), Chern–Simons perturbation theory; Axelrod, Singer (1994), Chern–Simons perturbation theory II.
See more: axelrod-singer-chern-simons-perturbation p.10
See more: axelrod-singer-chern-simons-perturbation p.26
See more: ohtsuki-problems-invariants p.104
Convention: `I_l` has the signs of the source, `(-1)^l` times those of configurations oriented by vertex orientations and edges; configurations are compactified by stratum charts; `CS_grav` has the factor `1/8π²`, `f` being made orthonormal. -/
theorem exists_loopContribution_anomaly {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [Module.Finite ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤) (hsymm : B.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ c : ℕ → ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤)
      (B₀ : LinearMap.BilinForm ℝ E),
      (∀ x y : E, B₀ x y = B (e x) (e y)) → IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B₀ →
      ∃ F : ℕ → FramedFlatBundle 𝓘(ℝ, E) G → ℝ, ∀ (X : FramedFlatBundle 𝓘(ℝ, E) G)
        (Θ : X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth), Θ.1 = X.form → IsAcyclic Θ →
        (∀ l Y, Y.IsCarriedTo X → F l Y = F l X) ∧
        ∀ g,
          (∀ (k : ℕ) (ψ : X.bundle.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
            IsAdjointForm Θ ψ → ∃! φ, IsAdjointForm Θ φ ∧
              IsTwistedLaplacian Θ g X.manifold.orientation φ ψ) ∧
          (∃! s, Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s) ∧
          ∃ L, IsPropagatorKernel Θ g X.manifold.orientation B₀ L ∧ HasDiagonalValue Θ L ∧
            (∀ L', IsPropagatorKernel Θ g X.manifold.orientation B₀ L' →
              ∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L' p q = L p q) ∧
            (∀ (m : ℕ) (D : Jacobi.Diagram (Fin m) Empty)
              (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
              (∀ i j, B₀ (b i) (b j) = if i = j then 1 else 0) →
              ∀ q : X.manifold.carrier → X.bundle.E, (∀ x, X.bundle.proj (q x) = x) →
                Manifold.ExtendsToCompactification (graphForm 𝓘(ℝ, E) D B₀ b L q)) ∧
            ∀ l, 1 ≤ l →
              (∃! r, IsLoopContribution Θ g X.manifold.orientation B₀ l r) ∧
              ∀ r s, IsLoopContribution Θ g X.manifold.orientation B₀ l r →
                Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s →
                  r + c l * s = F l X :=
  sorry

end Gauge
