import Canon.CobordismSingularities.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Proofs.Excision.ConfigSplit

/-!
# Adapted coordinates respect the linkage of configurations

Linked points of a configuration are copies of one point of a stratum, or a point on a wall and
the point of the stratum below it.  In both cases the adapted coordinates with squared radials are
equal, so features which are functions of them respect the linkage.

## Main results

* `CobordismSingularities.Excision.adapted_eq_of_foldedCoords`, with no shape.
* `CobordismSingularities.Excision.IsConfig.adapted_eq_of_coneLinked`.
* `CobordismSingularities.Excision.IsConfig.respectsLinkage_coneLinkage`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Generic (InLevel adapted)
open scoped Simplicial

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- The coordinates of a stratum are the positions of its level. -/
theorem mem_stratumCoords_iff_inLevel {i r : ℕ} : r ∈ stratumCoords k i ↔ InLevel k i r := by
  refine or_congr ?_ Iff.rfl
  omega

/-- Two points supported in the coordinates of strata `j ≤ i` which agree up to signs in those of
`i`, the first on the wall of `i` if `j < i`, have equal adapted coordinates with squared
radials. -/
theorem adapted_eq_of_foldedCoords {d e : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i) {y y' : ℕ → ℝ}
    {j i : Fin (k + 1)} (hji : j ≤ i) (hwall : j < i → coordPart n y (k - i) = 0)
    (hcoord : ∀ r ∈ stratumCoords k i,
      fold (k - i) (coordPart n y) r = fold (k - i) (coordPart n y') r)
    (hsp : ∀ r ∉ stratumCoords k j, coordPart n y r = 0)
    (hsq : ∀ r ∉ stratumCoords k i, coordPart n y' r = 0) :
    adapted k d e (squareCoord n k y) = adapted k d e (squareCoord n k y') := by
  have heq : ∀ r ∈ stratumCoords k i, squareCoord n k y r = squareCoord n k y' r := fun r hr ↦ by
    have h : fold (k - i) (coordPart n y) r = fold (k - i) (coordPart n y') r := hcoord r hr
    rcases hr with hr | ⟨hr, -⟩
    · simp only [fold, if_pos hr] at h
      simp only [squareCoord, if_pos (show r < k by omega)]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).2 h
    · simp only [fold, if_neg (show ¬r < k - i by omega)] at h
      simp only [squareCoord, if_neg (show ¬r < k by omega), h]
  rcases hji.eq_or_lt with rfl | hlt
  · refine congrArg _ (funext fun r ↦ ?_)
    by_cases hr : r ∈ stratumCoords k j
    · exact heq r hr
    · simp [squareCoord, hsp r hr, hsq r hr]
  · have hi : (i : ℕ) ∈ Finset.Icc 1 k :=
      Finset.mem_Icc.2 ⟨by have := Fin.lt_def.1 hlt; omega, Fin.is_le i⟩
    obtain ⟨hi₁, hik⟩ := Finset.mem_Icc.1 hi
    have hout : k - (i : ℕ) ∉ stratumCoords k i := by
      rintro (h | ⟨h, -⟩) <;> omega
    have hp : squareCoord n k y (k - i) = 0 := by
      simp only [squareCoord, if_pos (show k - (i : ℕ) < k by omega)]
      rw [hwall hlt, sq, mul_zero]
    have hq : squareCoord n k y' (k - i) = 0 := by
      simp only [squareCoord, if_pos (show k - (i : ℕ) < k by omega), hsq _ hout, sq, mul_zero]
    exact Generic.adapted_eq_of_plateau hi (hd _ hi) (hde _ hi)
      (fun r hr ↦ heq r (mem_stratumCoords_iff_inLevel.2 hr))
      (hp.trans_le (hd _ hi).le) (hq.trans_le (hd _ hi).le)

/-- Linked points of a configuration have equal adapted coordinates with squared radials. -/
theorem IsConfig.adapted_eq_of_coneLinked (hσ : IsConfig σ) {d e : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i)
    {p q : σ.family.total} (hR : (pointValue σ p, pointValue σ q) ∈ coneLinkage X) :
    adapted k d e (squareCoord n k p.1.1.1) = adapted k d e (squareCoord n k q.1.1.1) := by
  obtain ⟨j, i, hji, hpj, hqi, hwall, hcoord⟩ := hR
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  exact adapted_eq_of_foldedCoords hd hde hji hwall hcoord
    (fun r hr ↦ (hσ β).support p hβ r (by rwa [(hσ β).tag hβ hpj]))
    (fun r hr ↦ (hσ γ).support q hγ r (by rwa [(hσ γ).tag hγ hqi]))

/-- **Features respect the linkage of configurations.** A feature of a configuration at a single
parameter which is decided by the time and the adapted coordinates takes one value at linked
points. -/
theorem IsConfig.respectsLinkage_coneLinkage
    {y : StructuredFamily (fieldStructure (configType X)) m K ⦋0⦌} (hy : IsConfig y)
    {E : Type*} {φ : Ambient n → E} {d e : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i)
    (hφ : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y, u.2 = u'.2 →
      adapted k d e (squareCoord n k u.1) = adapted k d e (squareCoord n k u'.1) → φ u = φ u') :
    RespectsLinkage (coneLinkage X) y φ := fun u u' hu hu' ht hR ↦
  hφ u hu u' hu' ht (hy.adapted_eq_of_coneLinked hd hde (p := ⟨_, hu.1⟩) (q := ⟨_, hu'.1⟩) hR)

end CobordismSingularities.Excision
