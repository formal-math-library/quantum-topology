/-
Essential discs transverse to the boundary of a piece.
-/
import Canon.Lemmas.Links2.Proofs.Manifold3.SplittingDiscs

/-!
# Transverse essential discs

`Manifold3.IsEssentialDiscIn` does not ask that a disc be transverse to the boundary of its piece.
This changes neither reducible nor weakly reducible splittings, which are defined by the boundary
circles of essential discs: each of these circles is that of a transverse essential disc.

## Main results

* `Checks.TransverseDiscs.exists_isEssentialDiscIn_transverse`
-/

open Set Metric WaldhausenSphere
open scoped Manifold ContDiff

namespace Checks.TransverseDiscs

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {h : N → ℝ}

/-- **Transverse discs.**  Let a piece of a closed three-manifold be given by `0 ≤ h`, where `h` is
smooth with regular zeros.  The boundary circle of an essential disc of the piece is also that of an
essential disc which is transverse to the boundary of the piece. -/
theorem exists_isEssentialDiscIn_transverse (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {D : Set N}
    (hD : Manifold3.IsEssentialDiscIn {x | 0 ≤ h x} D) :
    ∃ f : ℂ → N, Manifold3.IsEssentialDiscIn {x | 0 ≤ h x} (f '' closedBall 0 1) ∧
      f '' closedBall 0 1 ∩ frontier {x | 0 ≤ h x} = D ∩ frontier {x | 0 ≤ h x} ∧
      (∃ U : Set ℂ, IsOpen U ∧ closedBall 0 1 ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) ∧
      InjOn f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ (h ∘ f) z ≠ 0 := by
  have hS := Published2.Links.Manifold3.frontier_nonneg hh hreg
  obtain ⟨a, -, hn, hc⟩ :=
    Published2.Links.Manifold3.exists_band_of_isEssentialDiscIn hh hreg hS hD
  obtain ⟨f, hf, hinj, hd, hsign, ht, hrim⟩ := CassonGordon.exists_transverseDisc hh hreg a hn
  have hcirc : f '' closedBall 0 1 ∩ frontier {x | 0 ≤ h x} = f '' sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hz0⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 ((hsign z hz).2.1 (hS.le hz0)), rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem f (sphere_subset_closedBall hz),
        hS.ge ((hsign z (sphere_subset_closedBall hz)).2.2 (mem_sphere_zero_iff_norm.1 hz))⟩
  have hE := hcirc.trans (hrim.trans hc)
  have he : (Subtype.val ⁻¹' (f '' closedBall 0 1) : Set ↥(frontier {x | 0 ≤ h x})) =
      Subtype.val ⁻¹' D := by
    ext x
    exact ⟨fun hx => (hE.le ⟨hx, x.2⟩).1, fun hx => (hE.ge ⟨hx, x.2⟩).1⟩
  exact ⟨f, ⟨⟨f, hf, hinj, hd, rfl, hcirc.symm⟩, image_subset_iff.2 fun z hz => (hsign z hz).1,
    he ▸ hD.2.2⟩, hE, hf, hinj, hd, ht⟩

end Checks.TransverseDiscs
