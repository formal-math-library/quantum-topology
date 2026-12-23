/-
Curves for structures near those of a family, and a smaller bound on the distance.
-/
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Limits of curves for a smaller distance

If the curves for structures within `ε'` of those of a family have limits, so do those within
`ε ≤ ε'`.

## Main results

* `BareCurves.HasCurveLimits.mono`
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J : T → EndoField E X} {L : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {m : ℤ} {A : Set T} {ε ε' : ℝ}

/-- Structures within `ε` of those of the family are within a larger `ε'`. -/
theorem IsCurveWithin.mono {t : T} {u : BareMap L} {J' : u.carrier → EndoField E X}
    (h : IsCurveWithin σ J 𝒜 m A ε t u J') (hσ : ∀ t, (σ t).IsTamed (J t)) (hε : 0 ≤ ε)
    (hεε : ε ≤ ε') : IsCurveWithin σ J 𝒜 m A ε' t u J' :=
  { h with isWithin := fun p => isWithin_mono (hσ t) hε hεε (h.isWithin p) }

/-- **Limits for a smaller distance.** -/
theorem HasCurveLimits.mono [NormedAddCommGroup T] (h : HasCurveLimits σ J 𝒜 m A ε')
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hε : 0 ≤ ε) (hεε : ε ≤ ε') : HasCurveLimits σ J 𝒜 m A ε where
  isNearlyHolomorphic t u J' hu := h.isNearlyHolomorphic t u J' (hu.mono hσ hε hεε)
  eventually_isWithin t u J' hu p := (h.eventually_isWithin t u J' (hu.mono hσ hε hεε) p).mono
    fun _ hq B hB => hq B (isWithin_mono (hσ t) hε hεε hB)
  exists_tendsto l s v J' hv := h.exists_tendsto l s v J' (hv.mono fun _ hk => hk.mono hσ hε hεε)
  eulerCharacteristic_le t ht u P := (h.eulerCharacteristic_le t ht u P).mono fun _ hq J' hJ' =>
    hq J' (hJ'.mono hσ hε hεε)
  isHolomorphic l s v J' hv := h.isHolomorphic l s v J' (hv.mono fun _ hk => hk.mono hσ hε hεε)

end BareCurves
