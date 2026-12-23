/-
Isolated flows of cuts moved along widths and finger families.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Family
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.Width

/-!
# Cuts of small width along a finger family

As isolated flows pass along transverse families of sides and signs, the isolated flow of a cut
is one of every narrower cut, and for small widths one of the cut by the sign at the other end of
a finger family.

## Main results

* `Canon.Sutured.Piece.IsAdmissibleWidth.hasIsolatedFlow_of_mem`
* `Canon.Sutured.Piece.IsFingerFamily.exists_width_hasIsolatedFlow`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [PreconnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- A narrower cut has an isolated flow when a cut of admissible width has one. -/
theorem IsAdmissibleWidth.hasIsolatedFlow_of_mem (hε : P.IsAdmissibleWidth φ ε)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 ε) (hflow : HasIsolatedFlow o (P.cutHeight φ ε) (P.cutSign φ)) :
    HasIsolatedFlow o (P.cutHeight φ δ) (P.cutSign φ) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * ε + t * δ ∈ Ioc 0 ε := fun t ht => by
    constructor
    · rcases ht.1.eq_or_lt with rfl | h
      · simpa using hε.1
      · nlinarith [mul_pos h hδ.1, mul_nonneg (sub_nonneg.2 ht.2) hε.1.le]
    · nlinarith [mul_le_mul_of_nonneg_left hδ.2 ht.1]
  have hw : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × N => (1 - p.1) * ε + p.1 * δ :=
    ((contMDiff_const.sub contMDiff_fst).mul contMDiff_const).add
      (contMDiff_fst.mul contMDiff_const)
  have h := HasIsolatedFlow.of_family (H := fun t => P.cutHeight φ ((1 - t) * ε + t * δ))
    (S := fun _ => P.cutSign φ)
    ((((contMDiff_cutGauge hφ).comp contMDiff_snd).mul
      (P.isCompactSide.contMDiff.comp contMDiff_snd)).sub hw)
    ((contMDiff_cutSign hφ).comp contMDiff_snd)
    (fun t ht => (hε.2 _ (hmem t ht)).1) (fun t ht => (hε.2 _ (hmem t ht)).2)
    (by simpa using hflow)
  simpa using h

/-- For small widths an isolated flow of the cut by the first sign of a finger family gives one of
the cut by the last. -/
theorem IsFingerFamily.exists_width_hasIsolatedFlow
    {S : ℝ → N → ℝ} (hS : P.IsFingerFamily φ S) (hφ : P.IsSheet φ) :
    ∃ e > 0, ∀ δ ∈ Ioc 0 e, Chartwise.IsCompactSide (P.cutHeight φ δ) →
      HasIsolatedFlow o (P.cutHeight φ δ)
        (fun x => cutGauge φ x * S 0 x - P.height x * (φ x).im) →
      HasIsolatedFlow o (P.cutHeight φ δ)
        (fun x => cutGauge φ x * S 1 x - P.height x * (φ x).im) := by
  obtain ⟨e, he, hw⟩ := hS.exists_width hφ
  refine ⟨e, he, fun δ hδ hc hflow => ?_⟩
  exact HasIsolatedFlow.of_family (H := fun _ => P.cutHeight φ δ)
    (S := fun t x => cutGauge φ x * S t x - P.height x * (φ x).im)
    ((contMDiff_cutHeight hφ.contMDiff δ).comp contMDiff_snd)
    ((((contMDiff_cutGauge hφ.contMDiff).comp contMDiff_snd).mul hS.contMDiff).sub
      ((P.isCompactSide.contMDiff.mul hφ.contMDiff_im).comp contMDiff_snd))
    (fun _ _ => hc) (fun t ht => hw δ hδ t ht) hflow

end Canon.Sutured.Piece

end
