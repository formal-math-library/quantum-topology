/-
The setting of a surface that does not separate and its doubled split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CoherentDegree
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CoherentSurface
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSplit

/-!
# The setting of the longitude

What the case of a longitude asks of a surface that does not separate and of the split along two
copies of it: the surface is two-sided, connected and injective, a map to the circle in the class
winds once along its collar, the class takes on a slope of the torus the number of circles times
the distance, and the split is flat with the outside of the band as first piece and the band as
second, its surface two copies of the given one with neighbouring circles on different copies.

## Main definitions

* `CyclicSurgery.HasNoSmallSeparating`: small separating surfaces are boundary parallel.
* `CyclicSurgery.Split.IsDoubled`: the setting.

## Main results

* `CyclicSurgery.exists_isDoubled`: it arises from a class that kills the slope.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Manifold3.CyclicSurgery (slopeClass)
open Manifold3 (slopeDistance)

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The separating injective surfaces of slope `±r` with fewer than `2 n` circles on the torus `τ`
are boundary parallel. -/
def HasNoSmallSeparating (τ : Circle × Circle → M) (r : ℤ × ℤ) (n : ℕ) : Prop :=
  ∀ G : Set M, Canon.IsSmoothTwoSidedSurface G → IsConnected G → (G ∩ range τ).Nonempty →
    HasSlope τ r.1 r.2 G → Manifold3.IsPi1Injective G → ¬ IsPreconnected Gᶜ →
    Nat.card (ConnectedComponents (τ ⁻¹' G)) < 2 * n → Manifold3.IsBoundaryParallel G

/-- The split along two copies of a coherent surface of the slope `±r` on the torus `τ`, for a
class that kills the slope. -/
structure Split.IsDoubled (τ : C(Circle × Circle, M)) (r : ℤ × ℤ)
    (φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ) (E : Canon.TwoSidedCut M)
    (f : C(M, Circle)) (R : C(M, M)) (Ψ : Circle × Circle ≃ₜ Circle × Circle) (P : Split M) :
    Prop where
  smooth : Canon.IsSmoothTwoSidedSurface E.surface
  isPathConnected : IsPathConnected E.surface
  isPreconnected_compl : IsPreconnected E.surfaceᶜ
  isPi1Injective : Canon.IsPi1Injective E.surface
  hasSlope : HasSlope τ r.1 r.2 E.surface
  windingHom_eq : Canon.windingHom f (τ (1, 1)) = φ
  collar_eq : ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, f (E.collar (s, t)) = Circle.exp (Real.pi * t)
  ne_one : ∀ y ∉ E.surface, f y ≠ 1
  natAbs_slopeClass : ∀ t : ℤ × ℤ,
    (φ (FundamentalGroup.map τ (1, 1) (slopeClass t))).toAdd.natAbs = slopeDistance r t * P.num
  torus_eq : ∀ q, P.torus q = τ (Ψ q)
  coordinates :
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
        ⟨fun z => (z ^ r.1, z ^ r.2), by fun_prop⟩ ∨
      ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
        ⟨fun z => (z ^ (-r.1), z ^ (-r.2)), by fun_prop⟩
  pieceOne_eq : P.pieceOne = R ⁻¹' (collarBand E (Ioo (-1) 1))ᶜ
  pieceTwo_eq : P.pieceTwo = R ⁻¹' collarBand E (Icc (-1) 1)
  surface_eq : P.surface = R ⁻¹' collarBand E {-1, 1}
  apply_torus : ∀ q, R (τ q) = τ q
  homotopicRel : R.HomotopicRel (ContinuousMap.id M) (range τ)
  exists_section : ∃ e : C(M, M), ∀ y, R (e y) = y
  range_torus : range P.torus = TopManifold.boundary 3 M
  isPathConnected_pieceOne : IsPathConnected P.pieceOne
  isPathConnected_pieceTwo : IsPathConnected P.pieceTwo
  isPathConnected_half : ∀ c : ℝ, IsPathConnected (R ⁻¹' collarBand E {c})
  isPi1Injective_preimage : ∀ A : Set M, Manifold3.IsPi1Injective A →
    Manifold3.IsPi1Injective (R ⁻¹' A)
  circle_mem : ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
    ∀ l u, P.circle l u ∈ R ⁻¹' collarBand E {(-1) ^ l * sg}
  isPathConnected_tubedAt : ∀ l, IsPathConnected (P.tubedAt l)
  flat : ∀ y ∈ P.surface, y ∉ range P.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), y ∈ Φ.source ∧
      ∀ z ∈ Φ.source, (z ∈ P.pieceOne ↔ 0 ≤ (Φ z).2) ∧ (z ∈ P.pieceTwo ↔ (Φ z).2 ≤ 0)

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]

/-- **The setting exists.** A class onto the integers that kills a slope with cyclic filling and
not the torus has a coherent surface with its doubled split. -/
theorem exists_isDoubled (hirr : Manifold3.IsIrreducible M) (T : Manifold3.BoundaryTori M 1)
    {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r.1 r.2) W)
    (x : W) [IsCyclic (FundamentalGroup W x)]
    {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
    (hslope : φ (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1)
      (slopeClass r)) = 1)
    (hne : ∃ δ, φ (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) δ) ≠ 1) :
    ∃ (E : Canon.TwoSidedCut M) (f : C(M, Circle)) (R : C(M, M))
      (Ψ : Circle × Circle ≃ₜ Circle × Circle) (P : Split M)
      (ψ : (Circle × Circle) ≃ₜ (Circle × Circle)) (d : ℤ) (c : Circle),
      P.IsDoubled ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ r φ E f R Ψ ∧
      P.num = d.natAbs ∧ d ≠ 0 ∧ ∀ z u, T.torus 0 (ψ (z, u)) ∈ E.surface ↔ z ^ d = c := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let τ : C(Circle × Circle, M) := ⟨T.torus 0, (T.isEmbedding 0).continuous⟩
  obtain ⟨E, f, ψ, d, c, hd, hψ, hdeg, hsm, hpc, hcompl, hinj, hsl, htrace, hf, hcol, hne1, hsign⟩ :=
    Manifold3.CyclicSurgery.exists_coherentSurface hirr T hr hrank hW x hφ hslope hne
  have hbd : range τ = TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
    exact (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]; rfl).symm
  obtain ⟨h, ε, hcirc, hright, hleft⟩ := exists_coherent_of_levels E hd htrace hsign
  obtain ⟨P, R, Ψ, hnum, htor, hΨ, h₁, h₂, hs, hRτ, hR, hsec, hrange, hp₁, hp₂, hhalf, hpi, hsg,
      htube, hflat⟩ :=
    exists_split_of_coherent E hsm.isProperlyEmbeddedSurface.isProperSubmanifold
      TopManifold.IsTopologicalManifold.of_chartedSpace (T.isEmbedding 0) hbd hr hsl hpc hcompl
      (Int.natAbs_pos.2 hd) hcirc hright hleft
  refine ⟨E, f, R, Ψ, P, ψ, d, c, ⟨hsm, hpc, hcompl, hinj, hsl, hf, hcol, hne1, fun t => ?_,
    htor, hΨ, h₁, h₂, hs, hRτ, hR, hsec, hrange, hp₁, hp₂, hhalf, hpi, hsg, htube, hflat⟩,
    hnum, hd, htrace⟩
  rw [hnum]
  exact Manifold3.CyclicSurgery.natAbs_map_slopeClass_eq hr τ f hf hslope (hψ 1) (hdeg 1) t

end CyclicSurgery

end
