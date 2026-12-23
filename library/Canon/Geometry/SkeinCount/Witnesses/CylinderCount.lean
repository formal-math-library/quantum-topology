/-
Counts of discs of the standing cylinder.
-/
import Canon.Geometry.SkeinCount.Witnesses.FamilyScheme
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff
import Canon.Lemmas.SkeinCount.Cylinder.Families
import Canon.Lemmas.SkeinCount.Cylinder.Series

/-!
# Counts of discs

## Main result

* `SkeinsOnBranes.Cylinder.isSkeinCount_discs`: finitely many discs count as `z⁻¹` times the sum of
  their weights, times their boundary.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

variable {P : Type} [TopologicalSpace P] [PathConnectedSpace P] {m : P → Set ℝ}

/-- **The count of finitely many discs.** -/
theorem isCount_discs (W : P → ℝ → ℤ) {l : P} (hm : (m l).Finite) :
    (discs m).scheme.IsCount ((discs m).weight W) l (coreSeries (∑ᶠ x ∈ m l, W l x)) := by
  have hpt : ∀ x : ℝ, (discs m).scheme.curve ((discs m).point x) = discAt (x, 0) :=
    (discs m).map_point
  refine ⟨fun _ => core, ?_, fun n => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    refine ⟨1, bandAt (x, 0), isBandFamily_bandAt _, ?_, (mk_bandAt _).symm⟩
    rw [hpt]
    exact isBoundaryBand_bandAt _ _
  · refine (SeriesSpace.coeff_single_smul_link _ _ _ _).trans ?_
    by_cases hn : n = -1
    · have hset : {c ∈ (discs m).scheme.moduli l | ((discs m).scheme.curve c).smoothedEuler = -n} =
          (discs m).point '' m l := by
        refine sep_eq_self_iff_mem_true.2 ?_
        rintro _ ⟨x, -, rfl⟩
        rw [hpt, smoothedEuler_discAt, hn, neg_neg]
      rw [if_pos hn, hset, finsum_mem_image (discs m).point_injective.injOn]
      let φ : ℤ →+ OrientedLinkClass (𝓡 3) space →₀ FramingRing space :=
        (Finsupp.singleAddHom core).comp (AddMonoidAlgebra.singleAddHom 0)
      refine (φ.map_finsum_mem _ hm).trans (finsum_mem_congr rfl fun x _ => ?_)
      rw [hpt, linkingNumber_discAt, CurveFamily.weight_point]
      rfl
    · rw [if_neg hn]
      refine (finsum_mem_eq_zero_of_forall_eq_zero ?_).symm
      rintro _ ⟨⟨x, -, rfl⟩, hx⟩
      rw [hpt, smoothedEuler_discAt] at hx
      omega

/-- **The skein-valued count of finitely many discs.** -/
theorem isSkeinCount_discs (W : P → ℝ → ℤ) {R : Set P} {l : P} (hl : l ∈ R) (hm : (m l).Finite) :
    (discs m).scheme.IsSkeinCount R ((discs m).weight W) l
      (CompletedSkein.mk standing.orientation (coreSeries (∑ᶠ x ∈ m l, W l x))) :=
  ⟨hl, fun _ => (hm.image _).subset (sep_subset _ _), _, isCount_discs W hm, rfl⟩

end SkeinsOnBranes.Cylinder
