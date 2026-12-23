/-
The columns with the tangles of a Morse event have generators with sided powers.
-/
import Canon.FoamCategories.Ball.Proofs.AdaptedDrawings
import Canon.FoamCategories.Ball.Proofs.FlatColumns
import Canon.FoamCategories.Ball.Proofs.MorseInsides
import Canon.Lemmas.FloerLinks.MorseFlat.BirthSheet
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.CircleRedrawing
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleRedrawing

/-!
# Generators at Morse events

In adapted drawings of a column with the tangles of a Morse event the inside of one side or of
both is redrawn: a circle as a diamond, two pairs of arcs as a standard saddle.  The drawings stay
adapted and the flat map between them is a tangle map by a disc.  For two or more pigments its
degree fixes the power of its root value, and from a side without circles the sided power.

## Main results

* `FloerLinks.LocalMaps.sectionsAdapted_redrawn`: redrawn drawings are adapted.
* `FloerLinks.LocalMaps.hasSidedGenerators`: **generators with sided powers.**
* `FloerLinks.LocalMaps.hasMorseGenerators`: **Morse columns have generators.**
-/

noncomputable section

open FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {L : Canon.Link} {A : Drawn L} {o c : ℝ × ℝ} {ρ r : ℝ} {m : ℕ}

/-- Segments outside the disc of a drawing that fits it reach it only where arcs go on. -/
theorem isCleanRim_of_fitsDisc
    (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m) :
    MovePlacement.IsCleanRim A.diagram (Canon.roundDisc o ρ) := by
  intro e he x hx hxU
  have hr : r ≠ 0 := hL.radius_pos.ne'
  have hout : ∀ e, ¬InDisc A.diagram (Canon.roundDisc o ρ) e →
      ∀ y ∈ segment ℝ (A.diagram.tail e) (A.diagram.head e),
        y ∉ interior (Canon.roundDisc o ρ) :=
    fun e he y hy hint => ((hfit.2.1 e).resolve_left he).subset ⟨hy, hint⟩
  have hni := hout e he x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨e', he', h⟩ := Adapted.end_of_side A.draws hL one_ne_zero
    (S := fun e => ¬InDisc A.diagram (Canon.roundDisc o ρ) e)
    (fun e he s hs => by
      rw [one_mul]
      exact (Adapted.discFun_map hr himg _).2
        (hout e he _ (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs)))
    e he s hs (Adapted.discFun_map_eq_zero hr himg hxU hni)
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact .inr ⟨AffineMap.lineMap_apply_one _ _, e', not_not.1 he',
      h.trans (AffineMap.lineMap_apply_one _ _).symm⟩
  · exact .inl ⟨AffineMap.lineMap_apply_zero _ _, e', not_not.1 he',
      h.trans (AffineMap.lineMap_apply_zero _ _).symm⟩

/-- Homeomorphisms that agree off a set take it to the same set. -/
theorem image_eq_of_eqOn_compl {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {H H' : α ≃ₜ β} {s : Set α} (h : EqOn H H' (interior s)ᶜ) : H '' s = H' '' s :=
  compl_inj_iff.1 <| by
    rw [← H.image_compl, ← H'.image_compl]
    exact (h.mono (compl_subset_compl.2 interior_subset)).image_eq

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ}
  {X Y : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}

/-- **Redrawn drawings are adapted**: the charts are moved by maps of the disc that agree outside
it, and the new diagrams agree outside. -/
theorem sectionsAdapted_redrawn {A A' : Drawn X.link} {B B' : Drawn Y.link} {m' : ℕ} {ρ' : ℝ}
    (h : SectionsAdapted K a b A B o ρ m) {H H' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hρ' : 0 < ρ')
    (hag : AgreeOutside A'.diagram B'.diagram (Canon.roundDisc o ρ') m')
    (hrim : TouchesRimAtEnds A'.diagram (Canon.roundDisc o ρ'))
    (hrim' : TouchesRimAtEnds B'.diagram (Canon.roundDisc o ρ'))
    (hA : A'.chart = H.trans A.chart) (hB : B'.chart = H'.trans B.chart)
    (heq : EqOn H H' (interior (Canon.roundDisc o ρ'))ᶜ)
    (himg : H '' Canon.roundDisc o ρ' = Canon.roundDisc o ρ) :
    SectionsAdapted K a b A' B' o ρ' m' := by
  have hr := radius_ne_zero_of_cut K
  have hint : H '' interior (Canon.roundDisc o ρ') = interior (Canon.roundDisc o ρ) := by
    rw [H.image_interior]
    exact congrArg interior himg
  have key : ∀ P, P ∉ Canon.openRoundDisc c r →
      B'.chart (A'.chart.symm P) = B.chart (A.chart.symm P) := fun P hP => by
    obtain ⟨y, hy⟩ := H.surjective (A.chart.symm P)
    have hy' : y ∉ interior (Canon.roundDisc o ρ') := fun h' =>
      notMem_interior_symm hr h.chart_disc hP (hy ▸ hint ▸ mem_image_of_mem H h')
    rw [hA, hB, Homeomorph.symm_trans_apply, Homeomorph.trans_apply, ← hy, H.symm_apply_apply,
      heq hy']
  refine ⟨hρ', hag, hrim, hrim', ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [hA, show ⇑(H.trans A.chart) = A.chart ∘ H from rfl, image_comp, himg, h.chart_disc]
  · rw [hB, show ⇑(H'.trans B.chart) = B.chart ∘ H' from rfl, image_comp,
      ← image_eq_of_eqOn_compl heq, himg, h.chart_disc']
  · exact (key _ (planeProj_holeAt_notMem K a i)).trans (h.end_eq i)
  · rw [← h.circle_eq i, ← image_comp B'.chart A'.chart.symm, ← image_comp B.chart A.chart.symm]
    exact image_congr (forall_mem_image.2 fun z hz =>
      key _ (planeProj_circleAt_notMem K a i z hz))

/-- A flat map by a disc between tangles of which a side has arcs alone, with its powers. -/
theorem exists_powers_of_isFlatMap {N : ℕ} (hN : 2 ≤ N) {D D' : GlFoam.DrawnDiagram}
    {U : Set (ℝ × ℝ)} {d e : ℤ} {a : ℕ} {P : LocalTerm N} {F : GradedChainMap N D D' e}
    {p q : Prop} (hd : d ≠ 0) (he : e = (1 - (N : ℤ)) * d) (hF : IsFlatMap U P F)
    (hP : P.IsDiscs False) (hFT : TangleMaps.IsTangleMap U m F)
    (hp : p → IsMoveShape D U D.numCrossings a 0) (hq : q → IsMoveShape D' U D'.numCrossings a 0)
    (hpq : p ∨ q) :
    ∃ f : GradedChainMap N D D' ((1 - (N : ℤ)) * d), TangleMaps.IsTangleMap U m f ∧
      IsPowerNormal d f ∧ (p → IsSidedNormal true d f) ∧ (q → IsSidedNormal false d f) := by
  subst he
  refine ⟨F, hFT, isPowerNormal_of_isFlatMap hN hd rfl hF hP (hpq.imp hp hq), fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨k, hk, hc⟩ := exists_power_carriesFunctional_of_isFlatMap hN rfl hF hP (hp h)
    exact ⟨k, hk, fun _ _ i => by simpa using hc i⟩
  · obtain ⟨k, hk, hc⟩ := exists_power_carriesVector_of_isFlatMap hN rfl hF hP (hq h)
    exact ⟨k, hk, fun hD hD' i => by simpa using hc hD hD' i⟩

/-- **Columns with the tangles of a Morse event have generators with sided powers.** -/
theorem hasSidedGenerators {N : ℕ} (hN : 2 ≤ N) : HasSidedGenerators N := by
  intro L₀ L₁ T c r a b d X Y hcol htan hX hY K
  obtain ⟨A, B, o, ρ, m, hAB⟩ := hasAdaptedDrawings.exists_pair hcol hX hY K
  obtain ⟨hc, hc', -, hkind⟩ := htan hX hY K
  have hU := K.isFilling K.discHole
  have hU' := K.isFilling' K.discHole
  simp only [Canon.PictureRegion.ofDisc, Canon.PictureRegion.hole_mk, ColumnCut.discHole,
    Fin.append_left, Canon.PictureHole.map] at hU hU'
  obtain ⟨-, -, -, hu, hu', hfit, hfit', -⟩ := id hAB.agree
  have hρ := hAB.radius_pos
  have hr := hcol.radius_pos.ne'
  have hm := numCrossings_eq_of_crossingless hAB.chart_disc hfit hU
  have hm' := numCrossings_eq_of_crossingless hAB.chart_disc' hfit' hU'
  have hL := Adapted.crossesRim_slice hcol (left_mem_Icc.2 hcol.lt.le) hX
  have hL' := Adapted.crossesRim_slice hcol (right_mem_Icc.2 hcol.lt.le) hY
  rcases hkind with ⟨rfl, hempty, hcirc⟩ | ⟨rfl, h0, h0', i, hne, hall⟩
  · -- an extremum
    rcases hcirc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · -- a birth
      have hmiss := disjoint_of_overDisc_eq_empty hAB.chart_disc
        (not_nonempty_iff_eq_empty.1 fun hne => (hU.numFreeCircles_pos hne).ne' h₁)
      obtain ⟨l, ccw, hl, hD, hlρ, H, hH, hdraw⟩ := MorseFlat.exists_diamondRedrawing hρ
        hAB.agree hm hm' hmiss
        (fun _ => disjoint_of_isEmpty hAB.chart_disc' hfit' hU')
        (fun e he => ⟨mem_interior_of_isEmpty hAB.chart_disc' hU' (left_mem_segment ℝ _ _) he.1,
          mem_interior_of_isEmpty hAB.chart_disc' hU' (right_mem_segment ℝ _ _) he.2⟩)
        (exists_inDisc_of_circle hL' hAB.chart_disc' hfit' hU' (one_pos.trans_le h₂.ge))
        (fun _ _ => reflTransGen_of_circle hL' hAB.chart_disc' hfit' hU' h₂.le) B.draws
      subst hm
      obtain ⟨P, F, hF, hP, hFT⟩ := MorseFlat.exists_isTangleMap_birth (N := N) (ccw := ccw) hl hlρ
        hD hmiss hfit hu
      let B' : Drawn Y.link := ⟨_, MorseFlat.isUncoloured_addDiamond (ccw := ccw) hl hD hu,
        MorseFlat.crossingsApart_addDiamond hl hD A.apart, H.trans B.chart, hdraw⟩
      refine ⟨A, B', o, ρ, _, sectionsAdapted_redrawn (H := Homeomorph.refl _) (H' := H) hAB hρ
        (MorseFlat.agreeOutside_addDiamond_of_fitsDisc hl hlρ hD hmiss hfit hu) hAB.rim
        (MorseFlat.touchesRimAtEnds_addDiamond hl hlρ hD hmiss) rfl rfl (fun x hx => (hH x hx).symm)
        (image_id _), ?_⟩
      exact exists_powers_of_isFlatMap hN one_ne_zero (mul_one _).symm hF hP hFT
        (fun _ => MorseFlat.isMoveShape_zero hmiss)
        (fun h => absurd (h₂.symm.trans h) one_ne_zero) (.inl h₁)
    · -- a death
      have hmiss := disjoint_of_overDisc_eq_empty hAB.chart_disc'
        (not_nonempty_iff_eq_empty.1 fun hne => (hU'.numFreeCircles_pos hne).ne' h₂)
      obtain ⟨l, ccw, hl, hD, hlρ, H, hH, hdraw⟩ := MorseFlat.exists_diamondRedrawing hρ
        hAB.agree.symm hm' hm hmiss
        (fun _ => disjoint_of_isEmpty hAB.chart_disc hfit hU)
        (fun e he => ⟨mem_interior_of_isEmpty hAB.chart_disc hU (left_mem_segment ℝ _ _) he.1,
          mem_interior_of_isEmpty hAB.chart_disc hU (right_mem_segment ℝ _ _) he.2⟩)
        (exists_inDisc_of_circle hL hAB.chart_disc hfit hU (one_pos.trans_le h₁.ge))
        (fun _ _ => reflTransGen_of_circle hL hAB.chart_disc hfit hU h₁.le) A.draws
      subst hm'
      obtain ⟨P, F, hF, hP, hFT⟩ := MorseFlat.exists_isTangleMap_death (N := N) (ccw := ccw) hl hlρ
        hD hmiss hfit' hu'
      let A' : Drawn X.link := ⟨_, MorseFlat.isUncoloured_addDiamond (ccw := ccw) hl hD hu',
        MorseFlat.crossingsApart_addDiamond hl hD B.apart, H.trans A.chart, hdraw⟩
      refine ⟨A', B, o, ρ, _, sectionsAdapted_redrawn (H := H) (H' := Homeomorph.refl _) hAB hρ
        hFT.1 (MorseFlat.touchesRimAtEnds_addDiamond hl hlρ hD hmiss) hAB.rim' rfl rfl hH
        ((image_eq_of_eqOn_compl (H' := Homeomorph.refl _) hH).trans (image_id _)), ?_⟩
      exact exists_powers_of_isFlatMap hN one_ne_zero (mul_one _).symm hF hP hFT
        (fun h => absurd (h₁.symm.trans h) one_ne_zero)
        (fun _ => MorseFlat.isMoveShape_zero hmiss) (.inr h₂)
  · -- a saddle
    have hk : K.numEnds K.discHole = 4 := by
      set σ := (K.tangle K.discHole).stateOtherEnd ∅
      set σ' := (K.tangle' K.discHole).stateOtherEnd ∅
      have h₁ : σ i ≠ i := (K.tangle K.discHole).stateOtherEnd_ne ∅ i
      have h₂ : σ' i ≠ i := (K.tangle' K.discHole).stateOtherEnd_ne ∅ i
      have h₃ : σ (σ' i) ≠ σ' i := (K.tangle K.discHole).stateOtherEnd_ne ∅ _
      have hinv : ∀ j, σ (σ j) = j := (K.tangle K.discHole).stateOtherEnd_stateOtherEnd ∅
      have h₄ : σ (σ' i) ≠ i := fun h => hne ((hinv _).symm.trans (congrArg σ h))
      have h₅ : σ (σ' i) ≠ σ i := fun h => h₂ (by rw [← hinv (σ' i), h, hinv])
      rw [← Fintype.card_fin (K.numEnds K.discHole), ← Finset.card_univ,
        show Finset.univ = {i, σ i, σ' i, σ (σ' i)} from
          (Finset.eq_univ_of_forall fun x => by simpa using hall x).symm]
      simp [h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₅.symm, hne.symm]
    obtain ⟨-, Ls, g, hI, hrange, hσ⟩ :=
      exists_arcIndex_of_ends hL hAB.chart_disc hfit hAB.rim hU h0 hk
    obtain ⟨-, Ls', g', hI', hrange', hσ'⟩ :=
      exists_arcIndex_of_ends hL' hAB.chart_disc' hfit' hAB.rim' hU' h0' hk
    have hpt : ∀ j, drawnPoint B (K.motion.spaceMap (K.hole K.discHole j).1) =
        drawnPoint A (K.hole K.discHole j).1 := fun j => by
      have := hAB.end_eq ⟨K.discHole, j⟩
      simp only [ColumnCut.holeAt, Prod.map_fst, K.motion.spaceAt_start, K.motion.spaceAt_end,
        id_eq] at this
      exact (B.chart.symm_apply_eq.2 this.symm).trans rfl
    simp only [Prod.map_fst, hpt] at hrange' hσ'
    obtain ⟨Ls'', g'', hI'', hrim⟩ :=
      exists_exchanged hAB.agree hne (injective_drawnPoint_end hU) hrange hrange' hσ hσ'
    obtain ⟨E, E', ρ', H, H', hρ', hap, htouch, hdraw, hdraw', heq, himg, -, hshape, P, F, hF, hP,
      hFT⟩ := MorseFlat.exists_saddleRedrawing (N := N) hρ hAB.agree A.apart B.apart
        (isCleanRim_of_fitsDisc hL hAB.chart_disc hfit) hAB.rim hAB.rim' hm hm' hI hI'' hrim
    obtain ⟨-, -, -, hEu, hEu', -⟩ := id hFT.1
    let A' : Drawn X.link := ⟨E, hEu, hap.1, H.trans A.chart, hdraw _ _ A.draws⟩
    let B' : Drawn Y.link := ⟨E', hEu', hap.2, H'.trans B.chart, hdraw' _ _ B.draws⟩
    refine ⟨A', B', o, ρ', m,
      sectionsAdapted_redrawn (A' := A') (B' := B') hAB hρ' hFT.1 htouch.1 htouch.2 rfl rfl heq
        himg, ?_⟩
    exact exists_powers_of_isFlatMap hN (by norm_num) (by ring) hF hP hFT
      (fun _ => by rw [hshape.1.1]; exact hshape.1) (fun _ => by rw [hshape.2.1]; exact hshape.2)
      (.inl h0)

/-- **Columns with the tangles of a Morse event have generators.** -/
theorem hasMorseGenerators {N : ℕ} (hN : 2 ≤ N) : HasMorseGenerators N :=
  fun hcol htan hX hY K =>
    let ⟨A, B, o, ρ, m, h, f, hf, hp, _⟩ := hasSidedGenerators hN hcol htan hX hY K
    ⟨A, B, o, ρ, m, h, f, hf, hp⟩

/-- For two or more pigments maps of moves have the power of degree zero. -/
theorem hasMovePowers {N : ℕ} (hN : 2 ≤ N) : HasMovePowers N :=
  fun h => isPowerNormal_of_isReidemeisterMap hN h

end FloerLinks.LocalMaps

end
