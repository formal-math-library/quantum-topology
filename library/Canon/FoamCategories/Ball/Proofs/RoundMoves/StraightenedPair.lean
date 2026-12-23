/-
Two drawings straightened over one round disc.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMovePairs
import Canon.FoamCategories.Ball.Proofs.RoundMoves.InnerDrawing
import Canon.FoamCategories.Ball.Proofs.RoundMoves.MoveStraightened
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StubTransfer
import Canon.FoamCategories.Ball.Proofs.RigidCyclic

/-!
# Straightened pairs of drawings

Two diagrams agree outside a disc that their placements, equal outside it, take inside a round
disc.  The stubs of the first are straightened in a round disc of the diagrams and the rest of its
link is drawn outside; the second link agrees with the first off the round disc, so the same outer
drawing takes the straightened inside of the second diagram too.

## Main results

* `FloerLinks.RoundMoves.exists_straightenedPair`: the two drawings.
-/

noncomputable section

open Set GlFoam FoamCat
open FloerLinks.Adapted FloerLinks.LocalMaps

namespace FloerLinks.RoundMoves

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **A straightened pair.** -/
theorem exists_straightenedPair {X Y : DrawnLink} {U : Set (ℝ × ℝ)} {m : ℕ} {c : ℝ × ℝ} {r : ℝ}
    (hag : AgreeOutside X.diagram Y.diagram U m)
    (hchart : EqOn X.chart Y.chart (interior U)ᶜ)
    (hin : U ⊆ interior (X.chart ⁻¹' FoamCat.roundDisc c r))
    (havoid : Avoids X.diagram U (X.chart ⁻¹' FoamCat.roundDisc c r))
    (hstub : ∀ e, (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩
        X.chart ⁻¹' FoamCat.roundDisc c r).Nonempty →
      (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ U).Nonempty)
    (hconn : ∀ e, IsPreconnected (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩
      X.chart ⁻¹' FoamCat.roundDisc c r))
    (gX : (MovieUnique.placed X).link.IsGeneric) (gY : (MovieUnique.placed Y).link.IsGeneric)
    (hcrX : CrossesRim (Knot.Link.ofPeriodOne (MovieUnique.placed X).link (Equiv.refl _)) c r)
    (hcrY : CrossesRim (Knot.Link.ofPeriodOne (MovieUnique.placed Y).link (Equiv.refl _)) c r)
    (hlink : (MovieUnique.placed X).link.AgreesOn (MovieUnique.placed Y).link
      (Canon.openRoundDisc c r)ᶜ) :
    ∃ (A : Drawn (MovieUnique.placed X).link) (B : Drawn (MovieUnique.placed Y).link)
      (o : ℝ × ℝ) (ρ : ℝ) (m₁ : ℕ),
      0 < ρ ∧ U ⊆ interior (FoamCat.roundDisc o ρ) ∧
      AgreeOutside A.diagram B.diagram (FoamCat.roundDisc o ρ) m₁ ∧
      TouchesRimAtEnds A.diagram (FoamCat.roundDisc o ρ) ∧
      TouchesRimAtEnds B.diagram (FoamCat.roundDisc o ρ) ∧
      A.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r ∧
      B.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r ∧
      AgreeOutside A.diagram B.diagram U m₁ ∧ SameInside X.diagram A.diagram U m m₁ ∧
      SameInside Y.diagram B.diagram U m m₁ ∧ EqOn X.chart A.chart U ∧ EqOn Y.chart B.chart U ∧
      EqOn A.chart B.chart (interior U)ᶜ := by
  have hcr' : CrossesRim X.link c r := Knot.Link.ofPeriodOne_toPeriodOne X.link ▸ hcrX
  obtain ⟨hU, hUc, hne, -, -, hfitU, -⟩ := id hag
  obtain ⟨Q, o, ρ, k, hs⟩ :=
    exists_straightened hU hUc hne hfitU X.draws hcr' hin havoid hstub hconn
  have hs' := hs.of_agreeOutside hag
  have hVX : X.chart '' (X.chart ⁻¹' FoamCat.roundDisc c r) = FoamCat.roundDisc c r :=
    image_preimage_eq _ X.chart.surjective
  have hUV : U ⊆ X.chart ⁻¹' FoamCat.roundDisc c r := hin.trans interior_subset
  have hVY : Y.chart '' (X.chart ⁻¹' FoamCat.roundDisc c r) = FoamCat.roundDisc c r := by
    have hint : Y.chart '' interior U = X.chart '' interior U := by
      have h : Y.chart '' (interior U)ᶜ = X.chart '' (interior U)ᶜ :=
        image_congr fun z hz => (hchart hz).symm
      rwa [image_compl_eq Y.chart.bijective, image_compl_eq X.chart.bijective,
        compl_inj_iff] at h
    refine Eq.trans ?_ hVX
    conv_lhs => rw [← sdiff_union_of_subset (interior_subset.trans hUV)]
    conv_rhs => rw [← sdiff_union_of_subset (interior_subset.trans hUV)]
    rw [image_union, image_union, hint]
    exact congrArg (· ∪ _) (image_congr fun z hz => (hchart hz.2).symm)
  have hfix : ∀ {z}, z ∉ interior (FoamCat.roundDisc o ρ) → k z ∉ interior U := fun {z} hz h => by
    have hQ := interior_subset (hs.body.subset (interior_subset h))
    exact hz (hs.body_subset ((k.injective (hs.fixed hQ)).symm ▸ hQ))
  -- the outside of the first drawing
  have hg := exists_planeIsotopy_trans
    (exists_planeIsotopy_of_eqOn_interior hs.fixed ⟨o, hs.center_mem_body⟩) X.draws.1
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne (MovieUnique.placed X).link (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact gX)
  obtain ⟨c', r', hfar, hdisj⟩ :=
    exists_farDisc (Knot.Link.ofPeriodOne (MovieUnique.placed X).link (Equiv.refl _)) c r
  obtain ⟨D, H, o', ρ', co, uo, hDu, hDA, hH, hHU, hHeq, hout, hseg, hhull, -⟩ :=
    exists_fittedOutside hP hs.radius_pos hcrX hg (hs.chart_image_disc hVX) hfar hdisj
  obtain ⟨σ, m₁, hfit⟩ := exists_renumber_fitsDisc D hseg hhull
  have hhull' : ∀ x : Fin (renumber D σ).numCrossings, (x : ℕ) < m₁ →
      Disjoint (convexHull ℝ (corners (renumber D σ) x)) (FoamCat.roundDisc o ρ) := fun x hx =>
    (hhull (σ.symm x)).resolve_left fun h => eq_empty_iff_forall_notMem.1 (hfit.2.2.1 x hx) _
      ⟨subset_convexHull ℝ _ (mem_insert _ _), h (subset_convexHull ℝ _ (mem_insert _ _))⟩
  obtain ⟨A, hagA, hrimA, hAH, hAg, himgA, hfitA, hsameA, hsetA⟩ := hs.exists_drawn
    (ofDrawnLink X).apart hVX (MoveStep.crossingsApart_renumber hDA σ) hfit hhull' hHU
    (fun z hz => (hHeq hz).symm) gX hDu (ofDrawnLink X).draws hcrX hH
    (co := co) (uo := uo)
    ⟨hout.1, hout.2.1, hout.2.2.1, fun x => hout.2.2.2 (σ.symm x)⟩
  -- the second drawing from the outside of the first
  obtain ⟨B₁, hagB₁, -, hB₁A, himgB₁⟩ := exists_drawn_agreeingOutside gY hcrX hcrY
    hlink A hs.radius_pos hagA.2.2.2.2.2.2.1 himgA
  obtain ⟨co', uo', hout'⟩ := exists_runsAlong_not_inDisc B₁.draws hcrY himgB₁
  have hhullB : ∀ x : Fin B₁.diagram.numCrossings, (x : ℕ) < m₁ →
      Disjoint (convexHull ℝ (corners B₁.diagram x)) (FoamCat.roundDisc o ρ) := fun x hx => by
    obtain ⟨e₁, e₂, e₃, e₄⟩ := (hagA.trans hagB₁).2.2.2.2.2.2.2.2
      ⟨x, hx.trans_le hfit.1⟩ x rfl hx
    have h := hhull' ⟨x, hx.trans_le hfit.1⟩ hx
    unfold corners at h ⊢
    rwa [e₁, e₂, e₃, e₄] at h
  have heqB : EqOn (k.trans Y.chart) B₁.chart (frontier (FoamCat.roundDisc o ρ)) := fun z hz => by
    have hzi : z ∉ interior (FoamCat.roundDisc o ρ) := hz.2
    rw [hB₁A hzi, hAg (isCompact_roundDisc o ρ |>.isClosed.frontier_subset hz)]
    exact (hchart (hfix hzi)).symm
  obtain ⟨B, hagB, hrimB, hBH, hBg, himgB, hfitB, hsameB, hsetB⟩ := hs'.exists_drawn
    (ofDrawnLink Y).apart hVY B₁.apart hagB₁.2.2.2.2.2.2.1 hhullB himgB₁ heqB gY
    B₁.uncoloured (ofDrawnLink Y).draws hcrY B₁.draws.1 hout'
  -- they agree
  have hAB := hagB₁.trans hagB
  have heqAB : EqOn A.chart B.chart (interior (FoamCat.roundDisc o ρ))ᶜ := fun z hz =>
    ((hBH hz).trans (hB₁A hz)).symm
  have hsub : U ⊆ FoamCat.roundDisc o ρ := fun z hz => interior_subset (hs.disc_subset hz)
  refine ⟨A, B, o, ρ, m₁, hs.radius_pos, hs.disc_subset, hAB, hrimA, hrimB, himgA, himgB, ?_,
    hsameA, hsameB, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine ⟨hag.1, hag.2.1, hag.2.2.1, A.uncoloured, B.uncoloured, hfitA, hfitB, ?_,
      hAB.2.2.2.2.2.2.2.2⟩
    rw [hsetA, hsetB, (hagA.trans hagB₁).2.2.2.2.2.2.2.1]
    refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩) <;> rintro ⟨p, rfl⟩
    · exact hs'.exists_ends_eq hs hag.symm p
    · exact hs.exists_ends_eq hs' hag p
  · rw [hAg (hsub hz), Homeomorph.trans_apply, hs.fixed (interior_subset (hs.body.subset hz))]
    rfl
  · rw [hBg (hsub hz), Homeomorph.trans_apply, hs.fixed (interior_subset (hs.body.subset hz))]
    rfl
  · by_cases hd : z ∈ FoamCat.roundDisc o ρ
    · rw [hAg hd, hBg hd]
      refine hchart fun h => hz ?_
      have hQ := interior_subset (hs.body.subset (interior_subset h))
      exact (k.injective (hs.fixed hQ)) ▸ h
    · exact heqAB fun h => hd (interior_subset h)

end FloerLinks.RoundMoves

end
