/-
The bound when a class with kernel not finitely generated kills the slope.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalvesExist
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSetting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.NotFibred
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.OneCircleCase
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PlanarCase
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PositiveCase
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.SmallCase
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.Step

/-!
# The case of a longitude

A class onto the integers that kills a slope with cyclic filling does not kill the torus, so it
has a coherent surface, with `n` circles, and the split along two copies of it.  Either a
separating injective surface of the slope with fewer than `2 n` circles is not boundary parallel,
or `n = 1`, or the two copies are planar and the class has finitely generated kernel, or they
have a handle; in each but the planar case the distance is at most one.

## Main results

* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_longitude`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CyclicSurgery

open _root_.CyclicSurgery (Split collarBand HasNoSmallSeparating)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The case of a longitude.** -/
theorem slopeDistance_le_one_of_longitude (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
    (hslope : φ (FundamentalGroup.map
      (⟨T.torus 0, (T.isEmbedding 0).continuous⟩ : C(Circle × Circle, M)) (1, 1)
      (slopeClass r₁)) = 1)
    (hfg : ¬ φ.ker.FG) :
    slopeDistance r₁ r₂ ≤ 1 := by
  obtain ⟨E, f, R, Ψ, P, ψ, d, c, hP, hnum, hd, htrace⟩ :=
    _root_.CyclicSurgery.exists_isDoubled hirr T h₁ hrank hW₁ x₁ hφ hslope
      (exists_map_torus_ne_one hM T hrank hφ)
  by_cases hsmall : HasNoSmallSeparating (T.torus 0) r₁ P.num
  swap
  · exact slopeDistance_le_one_of_not_hasNoSmallSeparating hM hirr T hrank C hvol h₁ h₂ hW₁ hW₂
      x₁ x₂ hφ hP.natAbs_slopeClass hsmall
  by_cases hn : P.num = 1
  · exact slopeDistance_le_one_of_oneCircle hM hirr hsf T h₁ h₂ hW₁ hW₂ x₁ x₂ hP hn
  have h2 : 2 ≤ P.num := by have := P.num_pos; omega
  obtain ⟨H, -, ⟨sg, -, hsg⟩, -⟩ := hP.exists_doubledHalves T hM ψ hd hnum htrace
  have hH : ∀ b, ∃ s : ℝ, H.half b = R ⁻¹' collarBand E {s} := fun b => ⟨_, hsg b⟩
  by_cases hg : H.genus = 0
  · exact (hfg (hP.fg_ker_of_planar hM hirr T C hvol h₁ hrank hφ hsmall H hH hg
      (fun L hL i hi hiL hroom hinj hn' => H.injectiveAt_insert
        (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM) hP.range_torus
        hP.isPathConnected_pieceOne hP.flat hL hi hiL hroom hinj hn') h2)).elim
  · exact slopeDistance_le_one_of_handle hM hirr T hrank C hvol h₁ h₂ hW₁ hW₂ x₁ x₂ hφ H hP h2 hH
      hg hsmall

end Manifold3.CyclicSurgery

end
