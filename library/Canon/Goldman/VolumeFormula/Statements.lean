/-
Witten's formula for the volume of the moduli space of flat connections: statement.
-/
import Canon.Goldman.CupPairing
import Canon.Goldman.LiouvilleMeasure
import Canon.Goldman.RepresentationSpace
import Canon.Goldman.TangentIdentification
import Canon.Manifold.FrameVolume
import Canon.RepresentationTheory.WittenZeta
import Canon.Surface.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Witten's volume formula

The fundamental group is `(FundamentalGroup S x)ᵐᵒᵖ`, in which a product of loops runs through
the first factor first.  The form `(1/4π²) ∫ ⟨a ∧ b⟩` on the first cohomology is the Goldman
pairing of a fundamental cycle with the inner product divided by `4π²`.  The volume of the group
is that of a left invariant frame which is orthonormal for the inner product at the identity.
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Goldman

/-- **Witten's volume formula.**  Let `G` be a compact, connected, simply connected Lie group
with an `Ad`-invariant inner product `B` on its Lie algebra and `e` an orthonormal basis of it,
and let `S` be a closed oriented surface of genus `g ≥ 2` with fundamental group `π`.  Let `U` be
the set of the representations of `π` in `G` with centraliser `Z(G)` and
`d = (2g - 2) dim G`.  Then:

* `Z(G)` is finite and the series `∑ (dim V) ^ (2 - 2g)` converges;
* the classes of `U` form a manifold of dimension `d`, the smooth quotient of `U` by conjugation,
  whose tangent space at the class of each `φ` in `U` is `H¹(π; 𝔤_φ)` through velocities of curves
  of representations, and this space has dimension `d`;
* there are fundamental cycles, and for each of them the form `ω = (1/4π²) ∫ ⟨a ∧ b⟩` has exactly
  one Liouville measure on the classes of `U`; its total mass is finite and equal to
  `#Z(G) · Vol(G) ^ (2g-2) · (2π) ^ (-d) · ∑ (dim V) ^ (2-2g)`.

As `B` is arbitrary, this holds for every normalisation of the inner product.

Catalogue: qt-thm-w-witten-s-volume-formula-for-moduli-of-flat-conne
Convention: the Liouville measure is extended by zero to the classes outside `U`; `Vol(G)` is the volume of the left invariant frame of `e`, the Riemannian volume of the invariant metric of `B`.
First proved or stated (we believe): Witten (1991), On quantum gauge theories in two dimensions; Liu (1997), Heat kernel and moduli spaces II. -/
theorem liouvilleMeasure_univ_eq_wittenZeta
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)
    (e : Fin (Module.finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    let π := (FundamentalGroup S x)ᵐᵒᵖ
    let U := centralLocus π G
    let d := (2 * g - 2) * Module.finrank ℝ E
    (Finite (Subgroup.center G) ∧ Representation.wittenZeta G (2 * g - 2) < ⊤) ∧
    ((∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M) (p : U → M),
        IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p ∧
          ∃ Θ : ∀ φ : U, groupCohomology.H1 (Rep.of
              ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ] TangentSpace (𝓡 d) (p φ),
            IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ) ∧
      ∀ φ ∈ U, Module.finrank ℝ (groupCohomology.H1
        (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = d) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∀ c, IsFundamentalGroupCycle oS x c →
      ∃ ν, IsLiouvilleMeasure 𝓘(ℝ, E) ((4 * Real.pi ^ 2)⁻¹ • B) c U ν ∧
        (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) ((4 * Real.pi ^ 2)⁻¹ • B) c U ν' → ν' = ν) ∧
        ν Set.univ < ⊤ ∧
        ν Set.univ = (Nat.card (Subgroup.center G) : ℝ≥0∞) *
          Manifold.frameVolume (I := 𝓘(ℝ, E)) (fun i => mulInvariantVectorField (e i)) Set.univ
            ^ (2 * g - 2) * (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ *
          Representation.wittenZeta G (2 * g - 2) :=
  sorry

end Goldman
