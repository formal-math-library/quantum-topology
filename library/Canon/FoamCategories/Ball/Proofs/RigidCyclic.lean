/-
Rigidity of slices with a cyclic triangle over a disc, from descending slices over a larger one.
-/
import Canon.FoamCategories.Ball.Proofs.NestedDrawings
import Canon.FoamCategories.Ball.Proofs.RigidDescending
import Canon.Lemmas.FloerLinks.EventValues.Proofs.RimArcs

/-!
# Rigidity of cyclic slices

Three arcs of which each lies under the next do not descend.  An isotopy apart from their disc
brings an end of one next to an end of the following one, under everything it passes, and over a
larger disc the tangle is then isotopic to descending arcs.  So it is rigid as these are.

## Main definitions

* `FloerLinks.LocalMaps.HasCyclicInsertions`: topology.

## Main results

* `FloerLinks.LocalMaps.isRigidSlice_of_cyclicArcs`: **cyclic slices are rigid.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Arcs with a cyclic triangle over a disc are reached, by a fine surface without critical points
that is in general position over the closed disc and crosses its rim transversally at no two
points over one at all times, from a link that crosses this rim and a larger one cleanly and that
a column of the larger disc without critical points joins to descending arcs. -/
def HasCyclicInsertions : Prop :=
  ∀ {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}, X.link.CyclicArcs c r m →
    ∃ (X' : Canon.DrawnDiagram) (T : Canon.LinkCobordism X'.link X.link) (r₁ : ℝ)
      (X₀ : Canon.DrawnDiagram) (S : Canon.LinkCobordism X₀.link X'.link),
      r < r₁ ∧ T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (Canon.roundDisc c r)) ∧
      (∀ p ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
        ∀ v ∈ Canon.tangentSpan T.carrier p, v.2 = 0 →
          (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0) ∧
      (∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
        (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
          Canon.shadowPoint p = Canon.shadowPoint q → p = q) ∧
      X'.link.HasCleanRim c r ∧ X'.link.HasCleanRim c r₁ ∧
      Nonempty (X₀.link.DescendingArcs c r₁ m) ∧
      S.IsFine ∧ (∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p) ∧ S.IsColumn c r₁ 0 1

/-- A link crosses a clean rim. -/
theorem crossesRim_of_hasCleanRim {L : Canon.Link} {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (h : L.HasCleanRim c r) :
    Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r where
  radius_pos := hr
  transverse i θ h0 := by
    simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] at h0 ⊢
    have hd := (L.hasDerivAt_sqDist_self c i ((2 * Real.pi)⁻¹ * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)⁻¹)
    rw [show deriv (fun t => (L.curve i ((2 * Real.pi)⁻¹ * t) 0 - c.1) ^ 2 +
      (L.curve i ((2 * Real.pi)⁻¹ * t) 1 - c.2) ^ 2) θ = _ from hd.deriv]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (h i _ h0).1) (by positivity)
  injective i i' s s' hst hrim := by
    simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] at hst hrim ⊢
    exact (h i _ (sub_eq_zero.1
      ((MorseFlat.mem_frontier_iff_discFun hr.ne').1 hrim))).2 i' _ hst

variable {N : ℕ} {c : ℝ × ℝ} {r : ℝ} {W : Canon.DrawnDiagram}

/-- **A slice is rigid over a disc in which three of its arcs make a cyclic triangle.** -/
theorem isRigidSlice_of_cyclicArcs (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hP : HasSelfTransport N) (hI : TangleMaps.HasInterchange N) (hN : HasRenumberEquivs N)
    (hD : HasApartDrawings) (hM : HasMoveEquivs N) (hins : HasInsertions) (hS : HasStraightenings)
    (hX : HasNestedDrawings) (hcl : HasCrossinglessRigidity N) (hcyc : HasCyclicInsertions)
    {m : ℕ} (arcs : W.link.CyclicArcs c r m) : IsRigidSlice N W c r := by
  obtain ⟨W₁, S, r₁, W₀, S₀, hlt, hfine, hreg, hgen, htrans, hinj, hrim, hrim₁, ⟨A₀⟩, hfine₀,
    hreg₀, hcol⟩ := hcyc arcs
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  refine IsRigidSlice.of_isotopy_apart hC hP hI hN hD hL hlaw hM hfine hreg arcs.radius_pos hgen
    htrans hinj ?_
  obtain ⟨A, o, o₁, ρ, ρ₁, n, n₁, hAr, hAr₁, hsub, hn⟩ :=
    exists_nestedDrawing W₁ hlt (crossesRim_of_hasCleanRim arcs.radius_pos hrim)
      (crossesRim_of_hasCleanRim A₀.radius_pos hrim₁)
  refine IsRigidSlice.of_larger hC hP hT (crossesRim_of_hasCleanRim arcs.radius_pos hrim)
    hAr hAr₁ hsub hn ?_
  obtain ⟨K⟩ := hcol.exists_columnCut S₀.slice_zero S₀.slice_one W₀.drawing W₁.drawing
  obtain ⟨δ, hδ, hloc⟩ := exists_isLocalEquiv_of_isColumn hC hL hA hT hR hfine₀ hcol S₀.slice_zero
    S₀.slice_one K
  obtain ⟨φ, hφ⟩ := hasSmallValues_equivTheory hC hL hlaw hM hfine₀ hreg₀ δ 0 hδ 0 1 W₀ W₁
    zero_le_one (fun _ => le_rfl) S₀.slice_zero S₀.slice_one
  exact IsRigidSlice.of_localEquiv hC hP hT hA hcol S₀.slice_zero S₀.slice_one (hloc φ hφ)
    (isRigidSlice_of_descendingArcs hC hL hA hT hR hP hI hN hD hM hins hS hX hcl A₀)

end FloerLinks.LocalMaps

end
