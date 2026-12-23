/-
The theorem of Mandel and Qin: the quantum bracelets of a marked surface are the quantum theta
functions of the seed of a triangulation.
-/
import Canon.Cluster.QuantumSeedTorus
import Canon.Cluster.Scattering.BrokenLine
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.Cluster
import Canon.Skein.Muller.LocalizedBracelet
import Canon.Skein.Muller.SkeinAlgebra

/-!
# Bracelets bases are theta bases

Let `Σ` be a triangulated marked surface all of whose marked points lie on the boundary.  Muller
embeds the skein algebra of `Σ`, localized at the boundary arcs, into the quantum torus of the
seed of a triangulation: the arcs of the triangulation go to the cluster variables and the
frozen variables of the seed.  Mandel and Qin prove that this embedding carries the quantum
bracelets basis of the localized skein algebra onto the quantum theta basis, the set of the
quantum theta functions of the quantum scattering diagram of the seed.

* `Skein.MullerSkein.bracelets_eq_thetaFunctions`: the two bases are the same subset of the
  quantum torus of the seed, which lies in the skew field of fractions of the skein algebra and
  contains the localized skein algebra.
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u z

namespace Skein.MullerSkein

/-- **Theorem of Mandel and Qin**: bracelets bases are theta bases.  Let `S` be a compact
surface with non-empty boundary, with the structure `MS` of a marked surface on `S` and the
complement of an open set `U` as its set of marked points, at least one of them on every
component of the boundary, and let `Δ` be a triangulation of the marked surface.  Take the skein
algebra of the marked surface over the Laurent polynomials `ℤ[T;T⁻¹]`, with `v = T` in the part
of `q ^ (1 / 2)`.  Then the skein algebra has a skew field of fractions, and in every skew field
of fractions `K` of it, along `φ`, there are a quantum seed `Sd` of the triangulation, whose
cluster and frozen variables are the images of the classes of the edges of `Δ`, and the
localized skein algebra `L`, the skein algebra with the boundary arcs inverted, such that `L`
lies in the quantum upper cluster algebra of the seed, and so in the quantum torus `T_Δ` of the
seed, the seed has a quantum scattering diagram over `ℤ[T;T⁻¹]` and, for every quantum
scattering diagram `𝔇` of the seed and every generic point `Q` in the interior of its positive
chamber, the coordinates of `Q` being linearly independent over `ℚ`, every quantum theta
function `ϑ_{Q, m}` of `𝔇` has finitely many non-zero coefficients and the following two
subsets of the quantum torus `T_Δ` are equal.

* The quantum bracelets basis of the localized skein algebra: the quantum bracelets of `L`,
  with integer weights of any sign on the boundary arcs.  They lie in `T_Δ`, as `L` does.
* The quantum theta functions of `𝔇` with base point `Q`, one for each `m` in `ℤ ^ E`: the sum
  of the monomials `M a` of the seed with the coefficients `ϑ_{Q, m}(a)`, an element of `T_Δ`.

The quantum parameter of the scattering diagram and of its theta functions is `v ^ 4`: the
compatibility matrix `Λ` and the exchange matrix `B` of a triangulation satisfy
`Λ * B = 4 • (inclusion)` (Muller, Proposition 7.8), so that in the quantum torus of the seed
`M m * M (p*(n)) = v ^ (4 * ⟨n, m⟩) • M (m + p*(n))`.

Catalogue: qt-thm-newst-105
Convention: the ground ring is the ring of integer Laurent polynomials in `T`, with `T` for `q ^ (1 / 2)`; the theta functions are taken at a generic base point of the positive chamber of the seed; the quantum parameter of the diagram is `v ^ 4`, as a triangulation has `Λ * B = 4 • (inclusion)`.
First proved or stated (we believe): Mandel, Qin (2023), Bracelets bases are theta bases; Muller (2016), Skein algebras and cluster algebras of marked surfaces [the seed and the inclusions]. -/
theorem bracelets_eq_thetaFunctions
    {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (U : TopologicalSpace.Opens S) (MS : Skein.MarkedSurface S ((U : Set S)ᶜ))
    (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (h1 : ∀ s ∈ (𝓡∂ 2).boundary S,
      ((U : Set S)ᶜ ∩ connectedComponentIn ((𝓡∂ 2).boundary S) s).Nonempty)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : Surface.IdealTriangulation U F E)
    (v : ℤ[T;T⁻¹]ˣ) (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hΔ : IsTriangulation MS.orientation Δ) :
    (∃ (K : Type u) (_ : DivisionRing K) (_ : Algebra ℤ[T;T⁻¹] K)
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type z} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra ℤ[T;T⁻¹] K),
          IsTriangulationSeed MS.orientation v Δ φ Sd ∧
          IsLocalizedAlgebra MS.orientation v Δ φ L ∧ L ≤ Sd.upperClusterAlgebra ∧
          L ≤ Sd.quantumTorus ∧
          (∃ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹],
            𝔇.IsQuantumClusterDiagram (v ^ 4)) ∧
          ∀ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram (v ^ 4) →
            ∀ Q : E → ℝ, LinearIndependent ℚ Q →
              Q ∈ interior (Cluster.positiveChamber ex) →
              (∀ m : E → ℤ, (Function.support (𝔇.quantumTheta (v ^ 4) Q m)).Finite) ∧
              {y : Sd.quantumTorus | IsLocalizedBracelet MS.orientation v Δ φ L (y : K)} =
                {y : Sd.quantumTorus | ∃ m : E → ℤ,
                  (y : K) = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (v ^ 4) Q m a • Sd.M a} := sorry

end Skein.MullerSkein
