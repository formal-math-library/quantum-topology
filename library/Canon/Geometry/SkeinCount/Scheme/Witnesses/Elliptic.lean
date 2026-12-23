/-
The scheme of an elliptic crossing.
-/
import Canon.Geometry.SkeinCount.Scheme.Witnesses.Wall
import Canon.Lemmas.SkeinCount.Elliptic.Crossed
import Canon.Lemmas.SkeinCount.Magnetic.Crossing

/-!
# The scheme of an elliptic crossing

## Main result

* `SkeinsOnBranes.Elliptic.isAdequate_crossing`: a disc whose centre passes through the Lagrangian,
  with the annuli into which it is smoothed, is an adequate scheme.
-/

open Set
open Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Elliptic

open Wall

/-- The chart of the model about the crossing misses the hole. -/
theorem subset_space : {x | square x < 1} ⊆ (magnet.space : Set (Fin 3 → ℂ)) := fun x hx => by
  refine magnet.mem_space.2 fun _ h => ?_
  rw [show magnet.normal = ![1 / 2, -Complex.I / 2, 0] from rfl, pairing_eq_recover] at h
  have h1 : 16 * Complex.normSq (recover x) < 1 := hx
  linarith [(mem_of_mem_hole h).2.1]

/-- Where a path passes zero with a speed, the disc at the time zero is an elliptic crossing. -/
theorem isEllipticCrossing_placed {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsEllipticCrossing magnet.brane.toBraneFamily (fun _ : ℝ => 0) placed (moduli 1)
    (fun _ _ => (1 : ℤ)) γ t₀
      (Sum.inl 0) :=
  ⟨MagneticTerm.isEmbedded_lift (isEmbedded_disc 0), Disc.middle, Disc.middle_mem_interior,
    magnet.brane.mem_offReturnAt
      ⟨0, Subtype.ext ((map_zero Flat.real).trans discMap_zero_middle.symm)⟩,
    MagneticTerm.isTransverseOff_lift (isTransverseOff_disc 0 0),
    fun w _ => MagneticTerm.surjective_lift (surjective_disc 0 w),
    crossing.isStandardDegeneration hγ
      (MagneticTerm.isMovingChart_lift (AdditionalLemmas.Wall.isMovingChart hγ.1
        (isSquare_square.isAdaptedChart 0)) fun _ _ => subset_space)
      (MagneticTerm.isomorphicWithNodes_lift_iff.2 isomorphicWithNodes_half)
      (fun _ hp => square_node hp) (fun t => isModelPiece_disc t (isNodeSet_empty _))
      fun _ hg => isModelPiece_half hg⟩

theorem isCrossed_crossing : crossing.IsCrossed :=
  fun hγ => .inr (isEllipticCrossing_placed hγ)

/-- **The scheme of an elliptic crossing is adequate.** -/
theorem isAdequate_crossing : crossing.family.scheme.IsAdequate ({0}ᶜ : Set ℝ) fun _ _ => 1 :=
  WallFamily.isAdequate isCrossed_crossing

end SkeinsOnBranes.Elliptic
