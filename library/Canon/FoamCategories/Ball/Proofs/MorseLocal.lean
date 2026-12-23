/-
The maps of Morse events are the local morphisms of their columns.
-/
import Canon.FoamCategories.Ball.Proofs.AdaptedDrawings
import Canon.FoamCategories.Ball.Proofs.FlatEventValues
import Canon.FoamCategories.Ball.Proofs.MorseRigidity
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut

/-!
# Local maps at Morse events

The cobordism of a Morse event rests outside a disc, so the motion of a column about it fixes the
ends and circles outside and the drawings of the two links of the event are adapted to the column.
There the map of the event is a tangle map with the power of its degree, and these columns are
rigid.

## Main results

* `FloerLinks.EventValues.IsMorseEvent.sectionsAdapted`: the drawings are adapted.
* `FloerLinks.LocalMaps.hasMorseLocal`: **Morse events have their maps as local morphisms.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link} {o c : ℝ × ℝ}
  {ρ r a b : ℝ} {d : ℤ} {F : GradedChainMap N X.diagram Y.diagram ((1 - (N : ℤ)) * d)}
  {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁}

/-- The placement of the last diagram takes the disc onto the same disc. -/
theorem EventValues.IsMorseEvent.chart_disc' (h : EventValues.IsMorseEvent X Y E o ρ d F c r) :
    Y.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r := by
  have hI : Y.chart '' interior (Canon.roundDisc o ρ) =
      X.chart '' interior (Canon.roundDisc o ρ) := by
    refine compl_injective ?_
    rw [← image_compl_eq Y.chart.bijective, ← image_compl_eq X.chart.bijective]
    exact (image_congr h.chart_eq).symm
  rw [← h.chart_disc, ← union_sdiff_cancel (interior_subset (s := Canon.roundDisc o ρ)),
    image_union, image_union, hI]
  exact congrArg _ (image_congr fun x hx => (h.chart_eq hx.2).symm)

/-- The drawings of the links of the event are adapted to the columns about its disc. -/
theorem EventValues.IsMorseEvent.sectionsAdapted (h : EventValues.IsMorseEvent X Y E o ρ d F c r)
    (hpart : E.toSlab.IsPart G a b) (hcol : G.IsColumn c r a b)
    (K : G.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing) :
    LocalMaps.SectionsAdapted K a b (LocalMaps.ofDrawnLink X) (LocalMaps.ofDrawnLink Y) o ρ
      X.diagram.numCrossings := by
  obtain ⟨r₀, hr₀, hlt, hrest⟩ := h.rest
  obtain ⟨-, hspace, hcirc⟩ := K.motion_rigid hcol fun t ht x hx => by
    have hab := hcol.lt
    have hs : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
    have hm := hpart.mem_iff hab.ne (x := x) hs
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel] at hm
    have hx' : planeProj x ∉ Canon.roundDisc c r₀ := fun hin => hx <|
      lt_of_le_of_lt (show (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 ≤ r₀ ^ 2 from hin)
        (pow_lt_pow_left₀ hlt hr₀ two_ne_zero)
    refine hm.symm.trans ⟨fun hz => ?_, fun hz => ⟨(hrest _ hs x hx').2 ?_, hs.1, hs.2⟩⟩
    · exact (Knot.Link.image_toPeriodOne X.link).superset ((hrest _ hs x hx').1 hz.1)
    · exact (Knot.Link.image_toPeriodOne X.link).subset hz
  refine LocalMaps.isAdapted_of_eqOn (G := id) hcol.radius_pos.ne' h.radius_pos h.tangle.1 h.rim
    h.rim' h.chart_disc h.chart_disc' h.chart_eq.symm (LocalMaps.planeProj_holeAt_notMem K a)
    (LocalMaps.planeProj_circleAt_notMem K a) (fun x => ?_) fun j => ?_
  · simp only [ColumnCut.holeAt, Prod.map_fst, ColumnMotion.spaceAt_start,
      ColumnMotion.spaceAt_end, id_eq, hspace]
  · simp only [ColumnCut.circleAt, ColumnMotion.spaceAt_start, ColumnMotion.spaceAt_end,
      image_id, hcirc]

/-- **Morse events have their maps as the local morphisms of the columns about their discs.** -/
theorem LocalMaps.hasMorseLocal (hC : HasComparisons N) (hT : HasTransport N)
    (hR : HasMorseRigidity N) : EventValues.HasMorseLocal hC := by
  intro X Y E o ρ d F c r hev L₀ L₁ G a b K hcol hpart
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends hcol.lt hpart
  have hloc : loc N K d (EventValues.pullMap hC F) := by
    refine loc_of_pair hT hcol hX hY (hev.sectionsAdapted hpart hcol K) hev.tangle hev.power
      (isComparison_comparisonIso hC (MovieUnique.placed X).drawing.generic _ _)
      (isComparison_comparisonIso hC (MovieUnique.placed Y).drawing.generic _ _) ?_
    simp only [EventValues.pullMap, read, Category.assoc]
    erw [Iso.inv_hom_id, Category.comp_id]
    rfl
  exact ⟨hloc, fun ψ hψ => eq_of_isRigidColumn hC hcol hX hY
    (hR hcol (hev.window G hpart hcol).2.1 hX hY K) hψ hloc⟩

end FloerLinks

end
