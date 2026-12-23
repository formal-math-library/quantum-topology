/-
A closed connected oriented 3-manifold has exactly one value of the LMO invariant.
-/
import Canon.Lemmas.Links2.Proofs.LMO.Invariant
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideValue

/-!
# The LMO invariant is an invariant

All framed links on which surgery gives the closed oriented 3-manifold `M` have the same series, so
`M` has at most one value of the invariant of Le, Murakami and Ohtsuki.  If `M` is connected, then
there is such a link, so `M` has exactly one value.

## Main results

* `LMO.IsValue.unique`: two values of one manifold are equal.
* `LMO.existsUnique_isValue`: a connected manifold has exactly one value.
-/

/-- **The LMO invariant is an invariant**: the series computed from two framed links on which
surgery gives the same manifold are equal. -/
theorem LMO.IsValue.unique {M : BordismB.ClosedOrientedManifold 3}
    {z z' : Jacobi.Space.Completed ℂ} (hz : IsValue M z) (hz' : IsValue M z') : z = z' := by
  obtain ⟨w, hw, rfl⟩ := (Published2.Links.LMO.isValue_iff M z).1 hz
  obtain ⟨w', hw', rfl⟩ := (Published2.Links.LMO.isValue_iff M z').1 hz'
  rw [hw.eq_of_areOrientedHomeomorphic (fun _ _ _ _ h _ hv => hv.of_isBandSlide h) (.refl _) hw']

/-- **The LMO invariant is defined** for every closed connected oriented 3-manifold: it has exactly
one value. -/
theorem LMO.existsUnique_isValue (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] : ∃! z, IsValue M z := by
  have : ConnectedSpace M.toOther.carrier := ‹_›
  obtain ⟨F, hF⟩ := M.toOther.exists_isSurgeryPresentation_of_connected
  obtain ⟨z, hz⟩ := Canon.ClosedOrientedManifold.exists_isLMOInvariant hF
  have h := (Published2.Links.LMO.isValue_iff M _).2 ⟨z, hz, rfl⟩
  exact ⟨_, h, fun _ h' => h'.unique h⟩
