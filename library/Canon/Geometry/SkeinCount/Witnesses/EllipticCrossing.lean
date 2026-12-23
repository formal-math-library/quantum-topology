/-
An elliptic crossing of the flat brane.
-/
import Canon.Geometry.SkeinCount.Witnesses.Degeneration
import Canon.Lemmas.SkeinCount.Elliptic.Family

/-!
# An elliptic crossing

In the family of the discs and of the annuli which begin at the time zero, the disc at the time zero
is an elliptic crossing.
-/

open Set

namespace SkeinsOnBranes.Elliptic

/-- Where a path passes zero with a speed, the disc at the time zero is an elliptic crossing. -/
theorem isEllipticCrossing (s : ℝ) {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (Wall.moduli 1)
    (fun _ _ => (1 : ℤ)) γ t₀
      (Sum.inl 0) :=
  ⟨isEmbedded_disc 0, Disc.middle, Disc.middle_mem_interior,
    Flat.brane.mem_offReturnAt ⟨0, (map_zero Flat.real).trans discMap_zero_middle.symm⟩,
    isTransverseOff_disc 0 s,
    fun w _ => surjective_disc 0 w,
    Wall.isStandardDegeneration hγ (isSquare_square.isAdaptedChart s) isomorphicWithNodes_half
      (fun _ hp => square_node hp) (fun _ => isModelPiece_disc _ _)
      fun _ hg => isModelPiece_half hg⟩

end SkeinsOnBranes.Elliptic
