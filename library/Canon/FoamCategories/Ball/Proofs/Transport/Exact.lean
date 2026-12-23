/-
Adapted pairs whose second chart is outside exactly the first followed by a motion.
-/
import Canon.FoamCategories.Ball.Proofs.AdaptedDrawings
import Canon.FoamCategories.Ball.Proofs.DiscTransition

/-!
# Exact adapted pairs

Between two sections of a column one motion of the plane carries the outside of every drawing of
the first slice to that of a drawing of the second.  The second drawing of an adapted pair may keep
its diagram and change its chart so that outside the disc it is exactly the first chart followed by
the motion: the passage between the charts of two drawings of one slice with one outside is
continued by the identity there.

## Main results

* `FloerLinks.LocalMaps.exists_outsideMotion`: the motion.
* `FloerLinks.LocalMaps.exists_exactPair`: **the second chart may be made exact.**
-/

noncomputable section

open Set GlFoam FoamCat Canon.LinkCobordism
open FloerLinks.Adapted

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b s t : ℝ}
  {X Y W W' : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}
  {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}

/-- Between two sections one map of the plane carries the outside of each drawing of the first
slice to that of a drawing of the second adapted with it. -/
theorem exists_outsideMotion (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (S : K.Section s W) (S' : K.Section t W') (hst : s ≤ t) :
    ∃ M : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      ∀ (A : Drawn W.link) {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}, 0 < ρ →
        FitsDisc A.diagram (Canon.roundDisc o ρ) m →
        TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ) →
        A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
        ∃ C : Drawn W'.link, SectionsAdapted K s t A C o ρ m ∧
          EqOn C.chart (A.chart.trans M) (interior (Canon.roundDisc o ρ))ᶜ := by
  have hr := hcol.radius_pos.ne'
  rcases hst.eq_or_lt with rfl | hlt
  · refine ⟨Homeomorph.refl _, fun A {o ρ m} hρ hfit hrim himg =>
      ⟨A.congr (S.isSliceAt.exists_reparam S'.isSliceAt)
        W'.drawing.generic, ?_, fun x _ => rfl⟩⟩
    have hag : AgreeOutside A.diagram A.diagram (Canon.roundDisc o ρ) m :=
      agreeOutside_self hρ A.uncoloured hfit
    exact isAdapted_of_eqOn (G := id) hr hρ hag hrim hrim himg himg (fun x _ => rfl)
      (planeProj_holeAt_notMem K s) (planeProj_circleAt_notMem K s) (fun _ => rfl)
      fun _ => image_id _
  · obtain ⟨N⟩ := S.exists_motion hcol hX hlt S'
    refine ⟨N.planeMap, fun A {o ρ m} hρ hfit hrim himg => ?_⟩
    obtain ⟨C, hag, hrim', heq, himg'⟩ := exists_drawn_movedOutside
      (S.isColumn hcol hlt S') S.isSliceAt S'.isSliceAt N A hρ hfit himg
    exact ⟨C, sectionsAdapted_of_motion hcol hX S S' hst N hρ hag hrim hrim' himg himg' heq, heq⟩

/-- **The second chart of an adapted pair may be made exact.**  If a drawing adapted with the first
has outside exactly the chart of the first followed by a map of the plane, then the diagram of the
second has such a chart too, and so it is adapted with the first and with itself. -/
theorem exists_exactPair (hcol : T.IsColumn c r a b) (S' : K.Section t W')
    {A : Drawn W.link} {B C : Drawn W'.link} {M : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hAB : SectionsAdapted K s t A B o ρ m) (hAC : SectionsAdapted K s t A C o ρ m)
    (heq : EqOn C.chart (A.chart.trans M) (interior (Canon.roundDisc o ρ))ᶜ) :
    ∃ B₀ : Drawn W'.link, B₀.diagram = B.diagram ∧ SectionsAdapted K t t B B₀ o ρ m ∧
      B₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
      EqOn B₀.chart (A.chart.trans M) (interior (Canon.roundDisc o ρ))ᶜ := by
  have hCB : SectionsAdapted K t t C B o ρ m := IsAdapted.symm_trans hAC hAB
  obtain ⟨G, hout, -, -, -, hdraw⟩ := exists_discTransition hCB S'
  have hGi : ∀ z ∉ interior (Canon.roundDisc o ρ), G.symm z = z := fun z hz =>
    G.symm_apply_eq.2 (hout z hz).symm
  have himg : (G.symm.trans C.chart) '' Canon.roundDisc o ρ = Canon.roundDisc c r := by
    have hG : G.symm '' Canon.roundDisc o ρ = Canon.roundDisc o ρ := by
      ext z
      rw [G.image_symm, mem_preimage]
      by_cases hz : z ∈ interior (Canon.roundDisc o ρ)
      · refine iff_of_true ?_ (interior_subset hz)
        by_contra hn
        exact hn (interior_subset ((G.injective (hout _ fun h => hn (interior_subset h))).symm ▸
            hz))
      · rw [hout z hz]
    rw [show ⇑(G.symm.trans C.chart) = ⇑C.chart ∘ ⇑G.symm from rfl, image_comp, hG,
      hCB.chart_disc]
  set B₀ : Drawn W'.link := ⟨B.diagram, B.uncoloured, B.apart, _, hdraw⟩
  have hB₀ : EqOn B₀.chart C.chart (interior (Canon.roundDisc o ρ))ᶜ := fun z hz =>
    congrArg C.chart (hGi z hz)
  have hCB₀ : SectionsAdapted K t t C B₀ o ρ m :=
    isAdapted_of_eqOn (G := id) hcol.radius_pos.ne' hCB.radius_pos hCB.agree hCB.rim hCB.rim'
      hCB.chart_disc himg hB₀ (planeProj_holeAt_notMem K t) (planeProj_circleAt_notMem K t)
      (fun _ => rfl) fun _ => image_id _
  exact ⟨B₀, rfl, IsAdapted.symm_trans hCB hCB₀, himg, hB₀.trans heq⟩

end FloerLinks.LocalMaps

end
