/-
The first coefficient of the unified invariant and the Casson invariant.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Bridge.Proofs.WRT.LinkPresentation
import Canon.Bridge.Proofs.WRT.InterpolatedValues
import Canon.Bridge.Proofs.WRT.UnifiedValue
import Canon.Bridge.Proofs.HabiroRing.Basic
import Canon.HabiroRing.Taylor
import Canon.Other.Proofs.Lemmas.Manifold.Casson.FirstCoefficient

/-!
# The first coefficient of the unified invariant and the Casson invariant

A value of Habiro's surgery formula interpolates the invariants of Witten, Reshetikhin and Turaev,
so the corresponding element of the other Habiro ring is the unified invariant of the copy of the
homology sphere there.  Both notions of a Casson invariant have the same unique solution.

## Main results

* `Export.isUnifiedWRTInvariant_toOther`
* `Export.coeff_one_taylor_eq_six_mul`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A value of Habiro's surgery formula is, in the other Habiro ring, the unified invariant of the
copy of the homology sphere. -/
theorem isUnifiedWRTInvariant_toOther (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {J : HabiroRingB} (hJ : WRT.IsUnifiedSurgeryValue M o J) :
    (Canon.OrientedHomologySphere.ofData M o hM).toClosedOrientedManifold.IsUnifiedWRTInvariant
      (Canon.OrientedHomologySphere.ofData M o hM).isIntegralHomologySphere
      (HabiroRingB.toOther J) := by
  intro r hr z hz x
  have hA : IsPrimitiveRoot ((-z : ℂˣ) : ℂ) (4 * r) := WRT.isPrimitiveRoot_val_neg hr hz
  have hord : orderOf ((z : ℂ) ^ 4) = r := WRT.orderOf_pow_four hr hz
  have hzeta : IsOfFinOrder ((z : ℂ) ^ 4) := orderOf_pos_iff.1 (hord ▸ hr)
  have h := hJ.isValue_iff ((z : ℂ) ^ 4) hzeta (-z) (WRT.val_neg_pow_four z) (by rwa [hord]) x
  rw [hord] at h
  rw [HabiroRingB.eval_toOther, ← h]
  have hp : o.Preserves
      (Manifold.Orientation.ofOther (Canon.OrientedHomologySphere.ofData M o hM).orientation)
      (Diffeomorph.refl (𝓡 3) M ∞) := by
    rw [show (Canon.OrientedHomologySphere.ofData M o hM).orientation = o.toOther from rfl,
      Manifold.Orientation.ofOther_toOther]
    exact fun x => o.preservesAt_id x
  have e := WRT.isValue_iff_isWRTInvariant_of_diffeomorph (t := x)
    (WRT.exists_isSurgery_and_isWRTInvariant_of_isLinkValue hr hA) hr
    (Kirby.exists_isSurgery_of_isIntegralHomologySphere M o hM) hp
  rw [neg_neg] at e
  exact e.symm

/-- The coefficient of `q - 1` in the expansion at one of a value of Habiro's formula is six times
the Casson invariant. -/
theorem coeff_one_taylor_eq_six_mul
    {lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ}
    (hlam : Casson.IsCassonInvariant lam) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {J : HabiroRingB} (hJ : WRT.IsUnifiedSurgeryValue M o J) :
    PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) = 6 * lam M o hM := by
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_isCassonInvariant
  rw [← HabiroRingB.taylorOne_toOther, hlam.eq_toOurs hf]
  exact hf.coeff_one_taylorOne (isUnifiedWRTInvariant_toOther hM hJ)

end Export

end
