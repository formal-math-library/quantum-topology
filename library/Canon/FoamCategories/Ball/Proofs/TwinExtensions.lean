/-
Twin drawings go on over a column.
-/
import Canon.FoamCategories.Ball.Proofs.WindowHeld
import Canon.Lemmas.FloerLinks.Adapted.Proofs.Inserted
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RunsAlongMap
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.AgreeingMotions

/-!
# Twins over a column

The outside of the first twin is moved by the motion of a column and completed inside to a drawing
of the slice at the last time; the outside of this drawing is completed inside to one of the slice
of a surface that agrees outside the disc.  The motions of the two surfaces agree at the marks of
the second, so both pairs are adapted.

## Main results

* `FloerLinks.LocalMaps.exists_drawn_movedOutside`: the drawing at the end of a column.
* `FloerLinks.LocalMaps.exists_drawn_agreeingOutside`: that of a slice which agrees outside.
* `FloerLinks.LocalMaps.hasTwinExtensions`: twins go on over a column.
-/

noncomputable section

open Set GlFoam FoamCat Canon.LinkCobordism
open AffineMap (lineMap)
open FloerLinks.Adapted
open FloerLinks.MorseFlat (discFun mem_interior_iff_discFun)

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {o c : ℝ × ℝ} {ρ r : ℝ}

/-- The interior of a round disc is the open one. -/
theorem interior_roundDisc_eq (hr : r ≠ 0) :
    interior (FoamCat.roundDisc c r) = Canon.openRoundDisc c r :=
  Set.ext fun _ => (mem_interior_iff_discFun hr).trans sub_neg

/-- A homeomorphism that takes a disc onto a disc takes points off the open one from points off
the interior. -/
theorem symm_notMem_interior {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hr : r ≠ 0)
    (himg : h '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r) {P : ℝ × ℝ}
    (hP : P ∉ Canon.openRoundDisc c r) : h.symm P ∉ interior (FoamCat.roundDisc o ρ) := fun hi => by
  have h' := mem_image_of_mem h hi
  rw [h.image_interior, himg, h.apply_symm_apply, interior_roundDisc_eq hr] at h'
  exact hP h'

/-- A segment outside the disc is placed off the open disc. -/
theorem chart_notMem {D : DrawnDiagram} {m : ℕ} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hr : r ≠ 0)
    (himg : h '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
    (hfit : FitsDisc D (FoamCat.roundDisc o ρ) m) {e : Fin D.numEdges}
    (he : ¬InDisc D (FoamCat.roundDisc o ρ) e) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    h (lineMap (D.tail e) (D.head e) s) ∉ Canon.openRoundDisc c r := fun hlt =>
  ((discFun_map hr himg _).2 (notMem_interior_of_not_inDisc hfit he
    (segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs))).not_gt
      (sub_neg.2 hlt)

/-- The outside of a diagram is completed to a drawing of a link along which it runs there. -/
theorem exists_drawn_of_outside {L : Canon.Link} (hL : L.IsGeneric) (hρ : 0 < ρ)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r) {D : DrawnDiagram} {m : ℕ}
    (hD : D.IsUncoloured) (hA : CrossingsApart D) (hfit : FitsDisc D (FoamCat.roundDisc o ρ) m)
    {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hHU : H '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
    (hne : ∀ e, ¬InDisc D (FoamCat.roundDisc o ρ) e → Nonempty (Fin L.numComponents))
    (hout : Nonempty (Fin L.numComponents) → ∃ co uo,
      RunsAlong D (fun e => ¬InDisc D (FoamCat.roundDisc o ρ) e)
        (Knot.Link.ofPeriodOne L (Equiv.refl _)) H (Canon.openRoundDisc c r)ᶜ co uo) :
    ∃ B : Drawn L, AgreeOutside D B.diagram (FoamCat.roundDisc o ρ) m ∧
      TouchesRimAtEnds B.diagram (FoamCat.roundDisc o ρ) ∧
      EqOn B.chart H (interior (FoamCat.roundDisc o ρ))ᶜ ∧
      B.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r := by
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne L (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact hL)
  rcases isEmpty_or_nonempty (Fin L.numComponents) with hn | hn
  · -- the link is empty: so is the drawing
    obtain ⟨A⟩ := nonempty_drawn hL
    obtain ⟨-, hproj, comp, u, -⟩ := A.draws
    have : IsEmpty (Fin A.diagram.numEdges) := comp.isEmpty
    have : IsEmpty (Fin A.diagram.numCrossings) := A.diagram.overEdge.isEmpty
    have hall : ∀ e, InDisc D (FoamCat.roundDisc o ρ) e := fun e =>
      not_not.1 fun he => (hne e he).elim hn.elim
    have hm : m = 0 := Nat.eq_zero_of_not_pos fun hm => by
      have hx := hfit.2.2.1 ⟨0, hm.trans_le hfit.1⟩ hm
      set x : Fin D.numCrossings := ⟨0, hm.trans_le hfit.1⟩
      obtain ⟨y, hy⟩ :
          (openSegment ℝ (D.tail (D.overEdge x)) (D.head (D.overEdge x))).Nonempty :=
        ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
      exact eq_empty_iff_forall_notMem.1 hx y
        ⟨segment_subset_convexHull (by simp [corners]) (by simp [corners])
          (openSegment_subset_segment ℝ _ _ hy),
          (strictConvex_roundDisc o ρ).openSegment_subset (hall _).1 (hall _).2
            (D.tail_ne_head _) hy⟩
    subst hm
    refine ⟨⟨A.diagram, A.uncoloured, A.apart, H, hH, hproj, comp, u, isEmptyElim,
      isEmptyElim, fun i => isEmptyElim i, isEmptyElim⟩, ⟨strictConvex_roundDisc o ρ,
        isCompact_roundDisc o ρ, ⟨o, lt_mem_interior (by simpa using pow_pos hρ 2)⟩, hD,
        A.uncoloured, hfit, ⟨Nat.zero_le _, isEmptyElim, isEmptyElim, isEmptyElim⟩, ?_,
        fun x x' _ h => absurd h (Nat.not_lt_zero _)⟩, fun e => isEmptyElim e, eqOn_refl _ _,
        hHU⟩
    ext p
    exact ⟨fun ⟨e, he, _⟩ => absurd (hall e) he, fun ⟨e, _⟩ => isEmptyElim e⟩
  · obtain ⟨co, uo, hrun⟩ := hout hn
    rw [← interior_roundDisc_eq hcr.radius_pos.ne'] at hrun
    obtain ⟨D', h, hD', hA', hdraw, hag, hrim, heq, himg, -⟩ :=
      exists_inserted (ι := Empty) hP hρ hcr hD hA hfit hH hHU hrun Empty.elim Empty.elim
        (fun l => l.elim) fun l => l.elim
    exact ⟨⟨D', hD', hA', h, hdraw⟩, hag, hrim, heq, himg⟩

variable {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁} {s t : ℝ}
  {X X' Y Y' : Canon.DrawnDiagram} {m : ℕ}

/-- The outside of a drawing of a slice, moved by the motion of a column, is completed to a
drawing of the slice at the last time. -/
theorem exists_drawn_movedOutside (hcol : G.IsColumn c r s t) (hs : G.IsSliceAt s X.link)
    (ht : G.IsSliceAt t Y.link) {c₀ : ℝ × ℝ} {ρ₀ : ℝ} (M : G.ColumnMotion c r c₀ ρ₀ s t)
    (A : Drawn X.link) (hρ : 0 < ρ) (hfit : FitsDisc A.diagram (FoamCat.roundDisc o ρ) m)
    (himg : A.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r) :
    ∃ B : Drawn Y.link, AgreeOutside A.diagram B.diagram (FoamCat.roundDisc o ρ) m ∧
      TouchesRimAtEnds B.diagram (FoamCat.roundDisc o ρ) ∧
      EqOn B.chart (A.chart.trans M.planeMap) (interior (FoamCat.roundDisc o ρ))ᶜ ∧
      B.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r := by
  have hr := hcol.radius_pos.ne'
  have hcrX := crossesRim_slice hcol (left_mem_Icc.2 hcol.lt.le) hs
  obtain ⟨comp, u, hrun⟩ := exists_runsAlong_not_inDisc A.draws hcrX himg
  rw [interior_roundDisc_eq hr] at hrun
  have hout : ∀ e, ¬InDisc A.diagram (FoamCat.roundDisc o ρ) e → ∀ v ∈ Icc (0 : ℝ) 1,
      A.chart (lineMap (A.diagram.tail e) (A.diagram.head e) v) ∉ Canon.openRoundDisc c r :=
    fun e he v hv => chart_notMem hr himg hfit he hv
  refine exists_drawn_of_outside Y.drawing.generic hρ
    (crossesRim_slice hcol (right_mem_Icc.2 hcol.lt.le) ht) A.uncoloured A.apart hfit
    (exists_planeIsotopy_trans A.draws.1 (exists_planeIsotopy_planeMap M)) ?_ (fun e he => ?_)
    fun hn => hrun.exists_moved hout M hcol.lt hs ht
  · rw [show ⇑(A.chart.trans M.planeMap) = ⇑M.planeMap ∘ ⇑A.chart from rfl, image_comp, himg]
    ext P
    rw [← M.planeMap.preimage_symm, mem_preimage]
    conv_rhs => rw [← M.planeMap.apply_symm_apply P]
    exact (M.mem_roundDisc_iff (t - s) (M.planeMap.symm P, s)).symm
  · have hx : Knot.Link.ofPeriodOne X.link (Equiv.refl _) (comp e) (u e 0) ∈ X.link.image :=
      mem_iUnion.2 ⟨_, _, rfl⟩
    have hxΩ : planeProj (Knot.Link.ofPeriodOne X.link (Equiv.refl _) (comp e) (u e 0)) ∉
        Canon.openRoundDisc c r := by
      rw [(hrun.1 e he).2.2 0 (left_mem_Icc.2 zero_le_one)]
      exact hout e he 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨i, -⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff hcol.lt hs ht (.inl hxΩ)).2 hx)
    exact ⟨i⟩

/-- The outside of a drawing is completed to a drawing of a slice that agrees with the drawn one
outside the disc. -/
theorem exists_drawn_agreeingOutside {L L' : Canon.Link} (hL' : L'.IsGeneric)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (hcr' : CrossesRim (Knot.Link.ofPeriodOne L' (Equiv.refl _)) c r)
    (hag : L.AgreesOn L' (Canon.openRoundDisc c r)ᶜ) (B : Drawn L) (hρ : 0 < ρ)
    (hfit : FitsDisc B.diagram (FoamCat.roundDisc o ρ) m)
    (himg : B.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r) :
    ∃ B' : Drawn L', AgreeOutside B.diagram B'.diagram (FoamCat.roundDisc o ρ) m ∧
      TouchesRimAtEnds B'.diagram (FoamCat.roundDisc o ρ) ∧
      EqOn B'.chart B.chart (interior (FoamCat.roundDisc o ρ))ᶜ ∧
      B'.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r := by
  have hr := hcr.radius_pos.ne'
  obtain ⟨comp, u, hrun⟩ := exists_runsAlong_not_inDisc B.draws hcr himg
  rw [interior_roundDisc_eq hr] at hrun
  refine exists_drawn_of_outside hL' hρ hcr' B.uncoloured B.apart hfit B.draws.1 himg
    (fun e he => ?_) fun hn => hrun.exists_agreesOn (fun e he v hv =>
      chart_notMem hr himg hfit he hv) hag
  obtain ⟨i, -⟩ := mem_iUnion.1 ((hag.mem_iff _ (by
    show planeProj (Knot.Link.ofPeriodOne L (Equiv.refl _) (comp e) (u e 0)) ∈ _
    rw [(hrun.1 e he).2.2 0 (left_mem_Icc.2 zero_le_one)]
    exact chart_notMem hr himg hfit he (left_mem_Icc.2 zero_le_one))).2
      (mem_iUnion.2 ⟨_, _, rfl⟩))
  exact ⟨i⟩

/-- The motions of surfaces that agree outside the disc agree at the marks of a cut of the
second. -/
theorem marks_moved_eq (hag : AgreeOff G G' c r (Icc s t)) (hst : s ≤ t)
    (hs : G.IsSliceAt s X.link) (hs' : G'.IsSliceAt s X'.link) {c₀ : ℝ × ℝ} {ρ₀ : ℝ}
    (M : G.ColumnMotion c r c₀ ρ₀ s t) (K' : G'.ColumnCut c r s t X'.drawing Y'.drawing) :
    (∀ i j, K'.motion.spaceMap (K'.hole i j).1 = M.spaceMap (K'.hole i j).1) ∧
      ∀ q, K'.motion.spaceMap '' K'.circle q = M.spaceMap '' K'.circle q := by
  have hkeep := fun u x => not_congr (M.mem_openRoundDisc_iff u x)
  refine ⟨fun i j => ?_, fun q => ?_⟩
  · have h := K'.isPiece.isHoleList i
    induction i using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      rw [K'.region_hole_disc] at h
      exact hag.symm.spaceMap_eq_of_isRimList hst hs' K'.motion M hkeep h
        (fun u y => and_congr (K'.motion.mem_roundDisc_iff u y)
          (not_congr (K'.motion.mem_openRoundDisc_iff u y)))
        (fun u y => and_congr (M.mem_roundDisc_iff u y) (hkeep u y))
        j (h.notMem_openRoundDisc j) (h.notMem_openRoundDisc j)
    | right x =>
      rw [K'.region_hole_outside] at h
      have hx : K'.outside x ∉ Canon.openRoundDisc c r :=
        fun hlt => K'.outside_notMem x (le_of_lt (α := ℝ) hlt)
      exact hag.symm.spaceMap_eq_of_isSlotList hst hs' K'.motion M hkeep X'.drawing h hx hx j
  · obtain ⟨i, hi, hout⟩ := K'.circle_spec q
    rw [hi]
    exact hag.symm.spaceMap_image_range hst hs' K'.motion M hkeep hs
      (fun u x => not_congr (K'.motion.mem_openRoundDisc_iff u x))
      (U := (Canon.roundDisc c r)ᶜ) (isClosed_le (by fun_prop) continuous_const).isOpen_compl
      (compl_subset_compl.2 fun P hP => le_of_lt (α := ℝ) hP)
      fun v => ⟨hout v, fun h => hout v (le_of_lt (α := ℝ) h)⟩

/-- **Twins go on over a column.** -/
theorem hasTwinExtensions : HasTwinExtensions := by
  intro L₀ L₁ G G' c r s t X X' Y Y' hG hG' hag hs hs' ht ht' K K' A A' o ρ m htw
  have hr := hG.radius_pos.ne'
  obtain ⟨B, hAB, hrimB, heqB, hdiscB⟩ := exists_drawn_movedOutside hG hs ht K.motion A
    htw.radius_pos htw.agree.2.2.2.2.2.1 htw.chart_disc
  obtain ⟨B', hBB', hrimB', heqB', hdiscB'⟩ := exists_drawn_agreeingOutside Y'.drawing.generic
    (crossesRim_slice hG (right_mem_Icc.2 hG.lt.le) ht)
    (crossesRim_slice hG' (right_mem_Icc.2 hG.lt.le) ht')
    (hag.agreesOn ht ht' (right_mem_Icc.2 hG.lt.le)) B htw.radius_pos hAB.2.2.2.2.2.2.1 hdiscB
  have hB : ∀ P, P ∉ Canon.openRoundDisc c r →
      B.chart (A.chart.symm P) = K.motion.planeMap P := fun P hP => by
    rw [heqB (symm_notMem_interior hr htw.chart_disc hP), Homeomorph.trans_apply,
      Homeomorph.apply_symm_apply]
  have hB' : ∀ P, P ∉ Canon.openRoundDisc c r →
      B'.chart (A'.chart.symm P) = K.motion.planeMap P := fun P hP => by
    have hx := symm_notMem_interior hr htw.chart_disc hP
    have e : A'.chart.symm P = A.chart.symm P := by
      rw [Homeomorph.symm_apply_eq, ← htw.eqOn, Homeomorph.apply_symm_apply]
      exact fun h => hx (lt_mem_interior h)
    rw [e, heqB' hx, hB P hP]
  obtain ⟨hends, hcirc⟩ := marks_moved_eq hag hG.lt.le hs hs' K.motion K'
  refine ⟨B, B', ⟨htw.radius_pos, hAB, htw.rim, hrimB, htw.chart_disc, hdiscB,
      fun x => ?_, fun q => ?_⟩,
    ⟨htw.radius_pos, htw.agree.symm.trans (hAB.trans hBB'), htw.rim', hrimB', htw.chart_disc',
      hdiscB', fun x => ?_, fun q => ?_⟩,
    ⟨htw.radius_pos, hBB', hrimB, hrimB', hdiscB, hdiscB', fun x hx => (heqB' ?_).symm⟩⟩
  · show B.chart (A.chart.symm (planeProj (K.holeAt s x.1 x.2).1)) = _
    rw [K.holeAt_start]
    exact (hB _ (K.hole_notMem x.1 x.2)).trans (K.motion.spaceMap_shadow _).symm
  · obtain ⟨i, hi, hout⟩ := K.circle_spec q
    show B.chart '' (A.chart.symm '' (planeProj '' K.circleAt s q)) = _
    rw [K.circleAt_start, ← image_comp]
    refine (image_congr (g := K.motion.planeMap) ?_).trans ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, rfl⟩ := hi.subset hz
      exact hB _ fun h => hout v (le_of_lt (α := ℝ) h)
    · show _ = planeProj '' (K.motion.spaceMap '' K.circle q)
      simp only [← image_comp]
      exact image_congr fun z _ => (K.motion.spaceMap_shadow z).symm
  · show B'.chart (A'.chart.symm (planeProj (K'.holeAt s x.1 x.2).1)) = _
    rw [K'.holeAt_start]
    refine (hB' _ (K'.hole_notMem x.1 x.2)).trans ?_
    show _ = planeProj (K'.motion.spaceMap (K'.hole x.1 x.2).1)
    rw [hends]
    exact (K.motion.spaceMap_shadow _).symm
  · obtain ⟨i, hi, hout⟩ := K'.circle_spec q
    show B'.chart '' (A'.chart.symm '' (planeProj '' K'.circleAt s q)) = _
    rw [K'.circleAt_start, ← image_comp]
    refine (image_congr (g := K.motion.planeMap) ?_).trans ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, rfl⟩ := hi.subset hz
      exact hB' _ fun h => hout v (le_of_lt (α := ℝ) h)
    · show _ = planeProj '' (K'.motion.spaceMap '' K'.circle q)
      rw [hcirc]
      simp only [← image_comp]
      exact image_congr fun z _ => (K.motion.spaceMap_shadow z).symm
  · rw [interior_roundDisc_eq htw.radius_pos.ne']
    exact hx

end FloerLinks.LocalMaps

end
