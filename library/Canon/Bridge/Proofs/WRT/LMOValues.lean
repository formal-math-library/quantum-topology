/-
Homology spheres with equal LMO invariants have equal invariants at roots of unity.
-/
import Canon.Bridge.Proofs.WRT.InterpolatedValues
import Canon.Bridge.Proofs.WRT.LMODetermines
import Canon.Bridge.Proofs.WRT.Manifold

/-!
# The LMO series and the values at roots of unity

The values at roots of unity of a homology sphere are those of the other part of the library, so homology
spheres with one series `Ω` have the same values.

## Main results

* `WRT.isValue_iff_isWRTInvariant_neg`: the values of a homology sphere in the two parts of the library.
* `WRT.forall_isValue_iff_of_omegaSeries_eq`: equal series `Ω` give equal values.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Canon Canon.FiniteType Jacobi

/-- On a homology sphere a value at `A` is a value of the other part of the library at `-A`. -/
theorem isValue_iff_isWRTInvariant_neg {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) {r : ℕ} {A : ℂˣ} (hr : 0 < r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (t : ℂ) :
    IsValue r A M.carrier M.orientation t ↔ M.toOther.IsWRTInvariant r (-A) t := by
  have := (hM.toOther M.orientation).connectedSpace
  have ha : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) (4 * r) := isPrimitiveRoot_val_neg hr hA
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr'
  · obtain ⟨s, hs, -⟩ := existsUnique_isValue (a := -A) (Or.inl rfl) M
    rw [neg_neg] at hs
    obtain ⟨P, hP⟩ :=
      (Canon.OrientedHomologySphere.ofBundled M hM).exists_isSurgeryPresentation
    refine ⟨fun h => ⟨⟨le_rfl, ha⟩, P, ⟨M.toOther, hP, Canon.AreOrientedHomeomorphic.refl _⟩,
      by simpa using (isValue_one_iff.1 h).1⟩, fun ⟨_, _, _, ht⟩ => ?_⟩
    rw [if_pos rfl] at ht
    rwa [ht, ← (isValue_one_iff.1 hs).1]
  · refine ⟨fun h => IsValue.isWRTInvariant hr' ha ((neg_neg A).symm ▸ h), fun h => ?_⟩
    obtain ⟨s, hs, -⟩ := existsUnique_isValue (a := -A) (Or.inr ⟨hr', ha⟩) M
    rw [Canon.ClosedOrientedManifold.IsWRTInvariant.unique h (hs.isWRTInvariant hr' ha)]
    rwa [neg_neg] at hs

/-- Homology spheres with one series `Ω` have the same values at all primitive roots. -/
theorem forall_isValue_iff_of_omegaSeries_eq (M M' : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M'.carrier) {k k' : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'}
    {hL : L.toLink.IsMorse} {hL' : L'.toLink.IsMorse}
    {hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation}
    {hS' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation}
    (h : LMO.omegaSeries M L hL hS = LMO.omegaSeries M' L' hL' hS') (r : ℕ) (A : ℂˣ) (hr : 0 < r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (t : ℂ) :
    IsValue r A M.carrier M.orientation t ↔ IsValue r A M'.carrier M'.orientation t := by
  rw [isValue_iff_isWRTInvariant_neg hM hr hA, isValue_iff_isWRTInvariant_neg hM' hr hA]
  exact forall_isWRTInvariant_iff_of_omegaSeries_eq M M' hM hM' h r (-A) t

end WRT

end
