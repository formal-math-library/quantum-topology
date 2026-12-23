/-
Rigidity over a disc from twisted and straightened slices.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.ColumnCarrying
import Canon.FoamCategories.Ball.Proofs.HeldLayered.HeldDrawing
import Canon.FoamCategories.Ball.Proofs.HeldLayered.NestedPassing
import Canon.FoamCategories.Ball.Proofs.HeldLayered.NestedTwins
import Canon.FoamCategories.Ball.Proofs.HeldLayered.RestingColumns
import Canon.FoamCategories.Ball.Proofs.RigidPassing

/-!
# Rigidity from twisted and straightened slices

The inside of a slice and the outside of a later one are rigid with that one when the same holds
for a twisted slice beside which the carried inside is drawn.  Twins over a disc are rigid when
the twins over a larger disc are, of links that columns of that disc straighten; and a column of
the disc itself frees a circle in the second.

## Main results

* `FloerLinks.LocalMaps.isRigidAt_of_twisted`: **rigidity from a twisted slice.**
* `FloerLinks.LocalMaps.isRigidAt_of_straightened`: **rigidity from straightenings over a
  larger disc.**
* `FloerLinks.LocalMaps.isRigidAt_of_freed`: rigidity from a freed circle.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {c o : ℝ × ℝ} {r r₁ ρ : ℝ} {m m₀ : ℕ} {d : ℤ} {E : GlFoam.DrawnDiagram}
  {U X Y M X₀ Y₀ M₀ : Canon.DrawnDiagram}

/-- **Rigidity from a twisted slice**: beside the slice at the end of a window the carried inside
is drawn on a link that is this slice outside. -/
theorem isRigidAt_of_twisted (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hN : 0 < N) (hO : HasApartPassing N)
    {T : Canon.LinkCobordism X.link Y.link} (hfine : T.IsFine)
    (hreg : ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) (hw : T.IsWindow c r 0 1)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (Canon.roundDisc c r))
    (K : U.link.RimCarry X.link c r)
    (hcrU : Adapted.CrossesRim (Knot.Link.ofPeriodOne U.link (Equiv.refl _)) c r) {n : ℕ}
    {e e' e'' : Fin n → Canon.PictureEnd} (he' : X.link.IsRimList c r e')
    (hends : ∀ j, K.space (e j).1 = (e' j).1) {A₀ : Drawn U.link} {A : Drawn X.link}
    (hchart : ∀ j, A.chart (A₀.chart.symm (planeProj (e j).1)) = planeProj (e' j).1)
    (hρ : 0 < ρ) (hdisc₀ : A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hdisc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀)
    (hplain : ∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
      FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ))
    (hrimE : TouchesRimAtEnds E (Canon.roundDisc o ρ))
    (hrim : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
    (hag : AgreeOutside E A.diagram (Canon.roundDisc o ρ) m)
    (hin : SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m)
    (he'' : Y.link.IsRimList c r e'') (hmotion : T.IsRimMotion c r 0 1 e' e'')
    (h : ∀ (M : Canon.Link) (Ed : Drawn M) (B : Drawn Y.link) (m' : ℕ)
      (J : U.link.RimCarry Y.link c r), M.IsGeneric →
      (U.link.embedded J.contDiff_space J.space.injective J.injective_fderiv_space).AgreesOn M
        (Canon.roundDisc c r) →
      Y.link.AgreesOn M (Canon.openRoundDisc c r)ᶜ → (∀ j, J.space (e j).1 = (e'' j).1) →
      IsTwin c r Ed B o ρ m' →
        TangleMaps.IsRigidAt N Ed.diagram B.diagram (Canon.roundDisc o ρ) m' d) :
    TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m d := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcrX := Adapted.crossesRim_of_rim hw.radius_pos hw.rim_transverse hw.rim_injective h0
    T.slice_zero
  have hcrY := Adapted.crossesRim_of_rim hw.radius_pos hw.rim_transverse hw.rim_injective h1
    T.slice_one
  obtain ⟨M, Ed, r₀, hMgen, hr₀, hr₀r, hMX, hEd, hdiscE, heqE, -⟩ :=
    exists_drawn_carried K hcrU hcrX U.drawing.generic X.drawing.generic he' hends hchart hρ
      hdisc₀ hdisc hfit hplain hag hin
  refine isRigidAt_of_isotopy_apart hC hL hA hT hR hM hN hO hfine hreg hw hgen T.slice_zero
    ⟨hρ, hag.symm.trans hag, hrim, hrim, hdisc, hdisc, fun i => i.elim, fun i => i.elim⟩ hag
    hrimE hEd hMgen hr₀ hr₀r hMX hdiscE heqE (corners_subset_of_sameInside hin hplain) ?_
  intro Y' hY' B E' m' hB hfollow _ hinE hag' hrimE'
  obtain ⟨M', hM'⟩ := exists_redrawing hY' T.slice_one
  let B₁ : Drawn Y.link := B.congr hM'.exists_reparam Y.drawing.generic
  obtain ⟨K₁, hK₁⟩ := hw.exists_rimCarry_upTo zero_le_one le_rfl (hgen 1 h1) T.slice_zero
    T.slice_one
  obtain ⟨J, hJ⟩ := K.exists_trans K₁ hw.radius_pos
  have hcarry : ∀ j, J.space (e j).1 = (e'' j).1 := fun j => by
    obtain ⟨-, ξ, hξ, ha, hs, hmem⟩ := hmotion j
    rw [hJ, hends, ← ha, ← hs]
    exact hK₁ ξ hξ hmem
  have hchart' : ∀ j, B₁.chart (A₀.chart.symm (planeProj (e j).1)) = planeProj (e'' j).1 :=
    fun j => by
      obtain ⟨k, e₀, e₁, he₀, -, hmot, hch⟩ := hfollow
      obtain ⟨i, s, hs, -⟩ := he'.1 j
      obtain ⟨-, η, -, hη, -, hηmem⟩ := hmotion j
      have hsq := (hηmem 0 h0).2
      rw [hη, ← hs] at hsq
      obtain ⟨l, hl⟩ := he₀.2.1 i s hsq
      obtain ⟨-, ξ, hξ, ha, hb, hmem⟩ := hmot l
      have hpt : (e'' j).1 = (e₁ l).1 := by
        rw [← hcarry j, hJ, hends, ← hs, ← hl, ← ha, ← hb]
        exact hK₁ ξ hξ hmem
      rw [hpt, ← hch l, hl, hs, ← hchart j, A.chart.symm_apply_apply]
      rfl
  obtain ⟨M₁, Ed₁, r₁, hM₁, hr₁, hr₁r, hM₁Y, rfl, hdiscE₁, heqE₁, hin₁⟩ :=
    exists_drawn_carried J hcrU hcrY U.drawing.generic Y.drawing.generic he'' hcarry hchart' hρ
      hdisc₀ hB.chart_disc hfit hplain hag' (TangleMaps.sameInside_trans hin hinE)
  exact h M₁ Ed₁ B₁ m' J hM₁ hin₁ (hM₁Y.symm.mono (openRoundDisc_compl_subset hr₁ hr₁r)) hcarry
    ⟨hρ, hag', hrimE', hB.rim, hdiscE₁, hB.chart_disc, heqE₁⟩

/-- **Rigidity from straightenings over a larger disc**: the twins are redrawn as twins over both
discs, and equivalences of columns of the larger take them to twins of their first slices. -/
theorem isRigidAt_of_straightened (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hN : 0 < N) {Ed : Drawn M.link} {B : Drawn Y.link}
    (htw : IsTwin c r Ed B o ρ m) (hlt : r < r₁)
    (hag : M.link.AgreesOn Y.link (Canon.openRoundDisc c r)ᶜ)
    (hcr : Adapted.CrossesRim (Knot.Link.ofPeriodOne Y.link (Equiv.refl _)) c r)
    {S : Canon.LinkCobordism M₀.link M.link}
    {K : S.ColumnCut c r₁ 0 1 M₀.drawing M.drawing} (hfine : S.IsFine)
    (hreg : ∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p) (hcol : S.IsColumn c r₁ 0 1)
    (hout : M₀.link.AgreesOn M.link (Canon.openRoundDisc c r₁)ᶜ)
    (hK : ∀ {A₁ : Drawn M₀.link} {A₂ : Drawn M.link} {o' : ℝ × ℝ} {ρ' : ℝ} {n : ℕ},
      IsTwin c r₁ A₁ A₂ o' ρ' n → SectionsAdapted K 0 1 A₁ A₂ o' ρ' n)
    {S' : Canon.LinkCobordism Y₀.link Y.link}
    {K' : S'.ColumnCut c r₁ 0 1 Y₀.drawing Y.drawing} (hfine' : S'.IsFine)
    (hreg' : ∀ p ∈ S'.carrier, ¬ S'.IsCriticalPoint p) (hcol' : S'.IsColumn c r₁ 0 1)
    (hout' : Y₀.link.AgreesOn Y.link (Canon.openRoundDisc c r₁)ᶜ)
    (hK' : ∀ {A₁ : Drawn Y₀.link} {A₂ : Drawn Y.link} {o' : ℝ × ℝ} {ρ' : ℝ} {n : ℕ},
      IsTwin c r₁ A₁ A₂ o' ρ' n → SectionsAdapted K' 0 1 A₁ A₂ o' ρ' n)
    (h : ∀ (E₀ : Drawn M₀.link) (B₀ : Drawn Y₀.link) (o₁ : ℝ × ℝ) (ρ₁ : ℝ) (n : ℕ),
      IsTwin c r₁ E₀ B₀ o₁ ρ₁ n →
        TangleMaps.IsRigidAt N E₀.diagram B₀.diagram (Canon.roundDisc o₁ ρ₁) n d) :
    TangleMaps.IsRigidAt N Ed.diagram B.diagram (Canon.roundDisc o ρ) m d := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨E₁, B₁, o₁, ρ₁, m₁, n₁, htw₁, hinE, hinB, hchE, hchB, htw', hsub, hle⟩ :=
    exists_nestedTwins M.drawing.generic Y.drawing.generic hag hcr hlt
      (Adapted.crossesRim_slice hcol' h1 S'.slice_one) htw
  obtain ⟨E₀, hE₀⟩ := exists_twin_agreeing M₀.drawing.generic
    (Adapted.crossesRim_slice hcol h1 S.slice_one) (Adapted.crossesRim_slice hcol h0 S.slice_zero)
    hout htw'.left
  obtain ⟨B₀, hB₀⟩ := exists_twin_agreeing Y₀.drawing.generic
    (Adapted.crossesRim_slice hcol' h1 S'.slice_one)
    (Adapted.crossesRim_slice hcol' h0 S'.slice_zero) hout' htw'.symm.left
  exact isRigidAt_of_nestedTwins hC hT hN M.drawing.generic Y.drawing.generic htw htw₁ hinE hinB
    hchE hchB htw' hsub hle
    (isRigidAt_of_column_left hC hL hA hT hR hM hfine hreg hcol (hK hE₀)
      (isRigidAt_of_column_right hC hL hA hT hR hM hfine' hreg' hcol' (hK' hB₀)
        (h E₀ B₀ o₁ ρ₁ n₁ ((hE₀.trans htw').trans hB₀.symm))))

/-- **Rigidity from a freed circle**: a column of the disc that ends at the second slice carries
rigidity to it from its first. -/
theorem isRigidAt_of_freed (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) {S : Canon.LinkCobordism X₀.link X.link}
    {K : S.ColumnCut c r 0 1 X₀.drawing X.drawing} (hfine : S.IsFine)
    (hreg : ∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p) (hcol : S.IsColumn c r 0 1)
    (hout : X₀.link.AgreesOn X.link (Canon.openRoundDisc c r)ᶜ)
    (hK : ∀ {A₁ : Drawn X₀.link} {A₂ : Drawn X.link} {o' : ℝ × ℝ} {ρ' : ℝ} {n : ℕ},
      IsTwin c r A₁ A₂ o' ρ' n → SectionsAdapted K 0 1 A₁ A₂ o' ρ' n)
    {A : Drawn X.link} (hAA : IsTwin c r A A o ρ m)
    (h : ∀ A' : Drawn X₀.link, IsTwin c r A' A o ρ m →
      TangleMaps.IsRigidAt N E A'.diagram (Canon.roundDisc o ρ) m d) :
    TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m d := by
  obtain ⟨A', hA'⟩ := exists_twin_agreeing X₀.drawing.generic
    (Adapted.crossesRim_slice hcol (right_mem_Icc.2 zero_le_one) S.slice_one)
    (Adapted.crossesRim_slice hcol (left_mem_Icc.2 zero_le_one) S.slice_zero) hout hAA
  exact isRigidAt_of_column_right hC hL hA hT hR hM hfine hreg hcol (hK hA') (h A' hA')

end FloerLinks.LocalMaps

end
