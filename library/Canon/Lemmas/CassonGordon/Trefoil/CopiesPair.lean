/-
The bounding pair of three copies of the torus bundle.
-/
import Canon.Lemmas.CassonGordon.Bordism.CollaredCopies
import Canon.Lemmas.CassonGordon.Trefoil.BoundingCocycle

/-!
# The bounding pair of the filling

The part of the quotient of the filling above the level of the germs is bounded by three copies of
the torus bundle; its cocycle restricts on each to the character and a multiple of the degree, and
its twisted intersection matrix is empty.

## Main definitions

* `Knot.CassonGordon.Hex.FillingPiece`: the superlevel set, with
  `Knot.CassonGordon.Hex.fillingPieceMap`, its inclusion.

## Main results

* `Knot.CassonGordon.Hex.exists_fillingPiece`: the manifold, its boundary and its chains.
* `Knot.CassonGordon.Hex.exists_boundingPair`: the bounding pair of a surgery that is the bundle.
-/

open Set Function Topology CategoryTheory Simplicial AlgebraicTopology
open scoped Manifold ContDiff LaurentPolynomial
open Manifold (FlatTorus)
open BordismB Knot.IsZeroSurgeryOfLift SingularHomology

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The part of the quotient at or above the level of the germs. -/
abbrev FillingPiece : Type :=
  ↥({v | 0 ≤ heightQuotient v - germLevel} : Set FillingQuotient)

/-- Its inclusion. -/
def fillingPieceMap : C(FillingPiece, FillingQuotient) := ⟨Subtype.val, continuous_subtype_val⟩

theorem range_fillingPieceMap : range fillingPieceMap = heightQuotient ⁻¹' Ici germLevel := by
  ext v
  show v ∈ range (Subtype.val : FillingPiece → FillingQuotient) ↔ _
  rw [Subtype.range_coe, mem_ofPred_eq, mem_preimage, mem_Ici, sub_nonneg]

/-- **The piece bounded by three copies of the bundle.** -/
theorem exists_fillingPiece {oV : Manifold.Orientation (𝓡 4) FillingQuotient}
    {oN : Manifold.Orientation (𝓡 3) Bundle}
    (ho : ∀ j x,
      (Manifold.lineOrientation.prod oN).PreservesAt oV (fillingGerm j) ((0 : ℝ), x)) :
    CompactSpace FillingPiece ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 4) FillingPiece)
      (_ : IsManifold (𝓡∂ 4) ∞ FillingPiece) (oW : Manifold.Orientation (𝓡∂ 4) FillingPiece)
      (g : Fin 3 → C(Bundle, FillingPiece))
      (z : singularChain FillingPiece 4) (zN : singularChain Bundle 3)
      (b : singularChain FillingPiece 4),
      ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fillingPieceMap ∧
      (∀ w, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) fillingPieceMap w)) ∧
      oW.Preserves oV fillingPieceMap ∧
      (𝓡∂ 4).boundary FillingPiece = fillingPieceMap ⁻¹' (heightQuotient ⁻¹' {germLevel}) ∧
      (∀ i x, fillingPieceMap (g i x) = fillingGerm i (0, x)) ∧
      Injective (fun x : Fin 3 × Bundle => g x.1 x.2) ∧
      range (fun x : Fin 3 × Bundle => g x.1 x.2) = (𝓡∂ 4).boundary FillingPiece ∧
      (∀ i, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g i) ∧
        ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g i) x)) ∧
      Manifold.IsFundamentalCycle oW z ∧ Manifold.IsFundamentalCycle oN zN ∧
      b ∈ singularChainsIn FillingPiece ((𝓡∂ 4).boundary FillingPiece) 4 ∧
      singularChainBoundary FillingPiece 4 z =
        (∑ i, chainImage (g i) zN) + singularChainBoundary FillingPiece 4 b := by
  obtain ⟨hc, cs, hm, oW, g, z, zN, b, hv, hvb, hpres, hbd, hrest⟩ :=
    exists_copies_superlevel
      ({ carrier := Bundle, orientation := oN } : ClosedOrientedManifold 3) oV
      (H := fun v => heightQuotient v - germLevel)
      (contMDiff_heightQuotient.sub contMDiff_const) isCompact_germLevel_le fillingGerm
      (fun i x => contMDiff_fillingGerm i (0, x)) injective_fillingGerm range_fillingGerm ho
      hasDerivAt_height_fillingGerm
  exact ⟨hc, cs, hm, oW, g, z, zN, b, hv, hvb, hpres,
    hbd.trans (Set.ext fun w => show heightQuotient w - germLevel = 0 ↔ _ from sub_eq_zero),
    hrest⟩

/-- **The bounding pair**: a surgery along the lift that is the bundle, with a character read as
that of the bundle and the degree `e` on the meridian times `e` equal to one. -/
theorem exists_boundingPair {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {oV : Manifold.Orientation (𝓡 4) FillingQuotient}
    {oN : Manifold.Orientation (𝓡 3) Bundle}
    (ho : ∀ j x, (Manifold.lineOrientation.prod oN).PreservesAt oV (fillingGerm j) ((0 : ℝ), x))
    {f : C(↥((p ⁻¹' K.carrier)ᶜ), Bundle)} {μ : integralH1 Bundle}
    (hμ : IsLiftMeridian K o p oN f μ) {e : ℤ} (he : e * bundleDegree μ = 1)
    (χ : integralH1 M →+ ZMod 3)
    (hχ : ∀ x, χ (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥((p ⁻¹' K.carrier)ᶜ), M)) x) = bundleCharacter (integralH1.map f x)) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 4) FillingPiece)
      (_ : IsManifold (𝓡∂ 4) ∞ FillingPiece) (oW : Manifold.Orientation (𝓡∂ 4) FillingPiece)
      (z : singularChain FillingPiece 4),
      IsCassonGordonBoundingPair K o p χ oW 3 z (boundingCocycle e fillingPieceMap) ∧
      IsTwistedIntersectionMatrix oW (boundingCocycle e fillingPieceMap) z
        (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) ∧
      ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fillingPieceMap ∧
      (∀ w, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) fillingPieceMap w)) ∧
      oW.Preserves oV fillingPieceMap ∧
      (𝓡∂ 4).boundary FillingPiece = fillingPieceMap ⁻¹' (heightQuotient ⁻¹' {germLevel}) := by
  obtain ⟨hc, cs, hm, oW, g, z, zN, b, hv, hvb, hpres, hbd, hg, hinj, hrange, hemb, hz, hzN, hb,
    hdz⟩ := exists_fillingPiece ho
  refine ⟨cs, hm, oW, z, ⟨by norm_num, by norm_num, inferInstance, hc,
    boundingCocycle_mem e _, Bundle, inferInstance, inferInstance, inferInstance, oN, f, μ,
    e • bundleDegree, g, zN, b, hμ, he, hinj, hrange, hemb, hz, hzN, hb, hdz,
    fun j => isRestriction_germ e j (hg j) _ f χ hχ⟩, ⟨inferInstance, hc, hz, ?_⟩,
    hv, hvb, hpres, hbd⟩
  rw [hbd]
  exact isBasisMatrix_empty_boundingCocycle e IsEmbedding.subtypeVal range_fillingPieceMap z

end Knot.CassonGordon.Hex

end
