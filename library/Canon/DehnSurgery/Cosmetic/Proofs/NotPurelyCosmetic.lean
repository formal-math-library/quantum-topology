/-
Genus one knots have no truly cosmetic surgeries: proof.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.GenusOne
import Canon.DehnSurgery.Cosmetic.Proofs.OppositeSlopes
import Canon.DehnSurgery.Cosmetic.Statements

/-!
# Genus one knots have no truly cosmetic surgeries

The theorem of Wang, from the graded cones of opposite slopes on a knot of genus one.

## Main results

* `DehnSurgery.not_purelyCosmetic_of_seifertGenus_eq_one_proved`
-/

noncomputable section

open scoped Manifold ContDiff

open FarFloer.Cosmetic

namespace DehnSurgery

/-- **Wang's theorem: genus one knots have no truly cosmetic surgeries**, proved.

Route: a knot of genus one is non-trivial, so the slopes are finite with one numerator
(`FarFloer.Cosmetic.exists_same_numerator`).  The theorem of Ni and Wu, which the source cites: the
slopes are opposite (`FarFloer.Cosmetic.eq_neg_of_homeomorphPreserves`), and its isolated generator
enters as `V₀ = 0` (`FarFloer.Cosmetic.exists_oppositeComplex`, with the rational surgery formula
and the theorem of Boyer and Lines).
Departure: not the source's immersed curves, but the killed degrees of the graded cones of the
surgery formula exclude opposite slopes
(`FarFloer.Cosmetic.false_of_seifertGenus_eq_one_of_opposite`); the genus is detected by
`FurtherProofs.RationalSurgery.DehnSurgery.isotopicB_unknot_of_finrank_hatSpace_eq_one`. -/
theorem not_purelyCosmetic_of_seifertGenus_eq_one_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.seifertGenus K = 1) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (p q p' q' : ℤ) (hne : p * q' ≠ p' * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M')
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    (h : M ≃ₜ M') :
    ¬ oM.HomeomorphPreserves oM' h := by
  intro he
  have hK' := not_isotopicB_unknot_of_seifertGenus_eq_one hK
  obtain ⟨hp, hq, -, r, hr, hrq, -, hM''⟩ := exists_same_numerator hK' hT hne hM hM' he
  obtain rfl := eq_neg_of_homeomorphPreserves hK' hT hp hq hr (Ne.symm hrq) hM hM'' he
  wlog hp' : 0 < p generalizing p q p' q'
  · exact this (p := -p) (q := -q) p' q'
      (by rw [neg_mul, mul_neg]; exact fun e => hne (neg_inj.1 e))
      (hM.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) hM' (by omega) (by omega) (by omega)
      (by omega)
      (hM''.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) (by omega)
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = P := ⟨p.toNat, by omega⟩
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, q = -(a : ℤ) := ⟨(-q).toNat, by omega⟩
    exact false_of_seifertGenus_eq_one_of_opposite hK hT (P := P) (q := a) (by omega) (by omega)
      (by simpa using hM'') (hM.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩)
      (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint)
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, q = a := ⟨q.toNat, by omega⟩
    exact false_of_seifertGenus_eq_one_of_opposite hK hT (P := P) (q := a) (by omega) (by omega)
      hM (hM''.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩) he

end DehnSurgery

end
