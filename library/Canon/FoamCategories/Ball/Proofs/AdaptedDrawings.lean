/-
Adapted drawings exist.
-/
import Canon.FoamCategories.Ball.Proofs.TwinExtensions
import Canon.Lemmas.FloerLinks.Adapted.Fitting
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.NestedMotion

/-!
# Adapted drawings

A drawing of the slice at the first time of a column is made with its segments and crossings on one
side of the rim; its outside, moved by the motion of the column, is completed inside to a drawing
of the slice at a later time.  For a column inside the disc the first drawing is made again inside
the larger disc so as to fit the smaller one, and is moved by a motion that keeps both discs.

## Main results

* `FloerLinks.LocalMaps.hasAdaptedDrawings`: adapted drawings exist.
-/

noncomputable section

open Set GlFoam FoamCat Canon.LinkCobordism
open FloerLinks.Adapted

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {o c : ℝ × ℝ} {ρ r : ℝ} {m : ℕ}

section Adapted

variable {L L' L'' : Canon.Link} {ι κ : Type} {p p' p'' : ι → EuclideanSpace ℝ (Fin 3)}
  {q q' q'' : κ → Set (EuclideanSpace ℝ (Fin 3))} {A : Drawn L} {B : Drawn L'} {C : Drawn L''}

/-- Drawings with one outside, the chart of the second being there that of the first followed by
a map of the plane that takes the marks along, are adapted to the marks. -/
theorem isAdapted_of_eqOn (hr : r ≠ 0) (hρ : 0 < ρ)
    (hag : AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ) m)
    (hrim : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
    (hrim' : TouchesRimAtEnds B.diagram (Canon.roundDisc o ρ))
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (himg' : B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r) {G : ℝ × ℝ → ℝ × ℝ}
    (heq : EqOn B.chart (fun x => G (A.chart x)) (interior (Canon.roundDisc o ρ))ᶜ)
    (hp : ∀ i, planeProj (p i) ∉ Canon.openRoundDisc c r)
    (hq : ∀ i, ∀ z ∈ q i, planeProj z ∉ Canon.openRoundDisc c r)
    (hGp : ∀ i, G (planeProj (p i)) = planeProj (p' i))
    (hGq : ∀ i, G '' (planeProj '' q i) = planeProj '' q' i) :
    IsAdapted c r p p' q q' A B o ρ m := by
  have key : ∀ P, P ∉ Canon.openRoundDisc c r → B.chart (A.chart.symm P) = G P := fun P hP => by
    rw [heq (symm_notMem_interior (h := A.chart) hr himg hP)]
    exact congrArg G (A.chart.apply_symm_apply P)
  refine ⟨hρ, hag, hrim, hrim', himg, himg', fun i => (key _ (hp i)).trans (hGp i), fun i => ?_⟩
  rw [← hGq i, ← image_comp]
  exact image_congr (forall_mem_image.2 fun z hz => key _ (hq i z hz))

/-- Two drawings adapted to a third are adapted to each other. -/
theorem IsAdapted.symm_trans (h : IsAdapted c r p p' q q' A B o ρ m)
    (h' : IsAdapted c r p p'' q q'' A C o ρ m) : IsAdapted c r p' p'' q' q'' B C o ρ m where
  radius_pos := h.radius_pos
  agree := h.agree.symm.trans h'.agree
  rim := h.rim'
  rim' := h'.rim'
  chart_disc := h.chart_disc'
  chart_disc' := h'.chart_disc'
  end_eq i := by rw [← h.end_eq i, B.chart.symm_apply_apply, h'.end_eq i]
  circle_eq i := by
    rw [← h.circle_eq i, ← image_comp B.chart.symm, B.chart.symm_comp_self, image_id,
      h'.circle_eq i]

end Adapted

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a b s t : ℝ}
  {X Y : Canon.DrawnDiagram}

/-- The ends at the holes are off the open disc at every time. -/
theorem planeProj_holeAt_notMem (K : T.ColumnCut c r a b X.drawing Y.drawing) (τ : ℝ)
    (x : Σ i, Fin (K.numEnds i)) :
    planeProj (K.holeAt τ x.1 x.2).1 ∉ Canon.openRoundDisc c r := by
  show (K.motion.spaceAt τ (K.hole x.1 x.2).1 0, K.motion.spaceAt τ (K.hole x.1 x.2).1 1) ∉ _
  rw [K.motion.spaceAt_shadow, K.motion.planeAt_mem_openRoundDisc_iff]
  exact K.hole_notMem x.1 x.2

/-- The circles outside are off the open disc at every time. -/
theorem planeProj_circleAt_notMem (K : T.ColumnCut c r a b X.drawing Y.drawing) (τ : ℝ)
    (i : Fin K.code.numFreeCircles) :
    ∀ z ∈ K.circleAt τ i, planeProj z ∉ Canon.openRoundDisc c r := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨j, hj, hout⟩ := K.circle_spec i
  obtain ⟨v, rfl⟩ := hj.subset hz
  show (_, _) ∉ _
  rw [K.motion.spaceAt_shadow, K.motion.planeAt_mem_openRoundDisc_iff]
  exact fun h => hout v (le_of_lt (α := ℝ) h)

/-- Drawings are adapted to a column when the chart of the second is outside that of the first
followed by a motion. -/
theorem sectionsAdapted_of_motion {K : T.ColumnCut c r a b X.drawing Y.drawing}
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) {W W' : Canon.DrawnDiagram}
    (S : K.Section s W) (S' : K.Section t W') (hst : s ≤ t) {c₀ : ℝ × ℝ} {ρ₀ : ℝ}
    (N : T.ColumnMotion c r c₀ ρ₀ s t) {A : Drawn W.link} {B : Drawn W'.link} (hρ : 0 < ρ)
    (hag : AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ) m)
    (hrim : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
    (hrim' : TouchesRimAtEnds B.diagram (Canon.roundDisc o ρ))
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (himg' : B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (heq : EqOn B.chart (fun x => N.planeMap (A.chart x))
      (interior (Canon.roundDisc o ρ))ᶜ) :
    SectionsAdapted K s t A B o ρ m := by
  obtain ⟨-, hspace, hcirc⟩ := K.moved N hcol hX S.time_mem.1 hst S'.time_mem.2 S.isGenericOver
    S.isSliceAt W.drawing
  refine isAdapted_of_eqOn hcol.radius_pos.ne' hρ hag hrim hrim' himg himg' heq
    (planeProj_holeAt_notMem K s) (planeProj_circleAt_notMem K s) (fun x => ?_) fun i => ?_
  · exact (N.spaceMap_shadow _).symm.trans (congrArg planeProj (hspace x.1 x.2))
  · rw [← hcirc i]
    simp only [image_image]
    exact image_congr fun z _ => (N.spaceMap_shadow _).symm

/-- A slice has a drawing that fits the disc of a column, the crossings inside having their
corners in its interior. -/
theorem exists_drawn_fitsDisc {L : Canon.Link} (hL : L.IsGeneric)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r) :
    ∃ (A : Drawn L) (m : ℕ), FitsDisc A.diagram (FoamCat.roundDisc c r) m ∧
      A.chart '' FoamCat.roundDisc c r = FoamCat.roundDisc c r ∧
      TouchesRimAtEnds A.diagram (FoamCat.roundDisc c r) ∧
      ∀ x : Fin A.diagram.numCrossings, m ≤ (x : ℕ) →
        corners A.diagram x ⊆ interior (FoamCat.roundDisc c r) := by
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne L (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact hL)
  obtain ⟨D, h, hD, hA, hdraw, hl⟩ := MorseFlat.exists_draws_fitsRims hP (ι := Unit)
    (c := fun _ => c) (r := fun _ => r) (fun _ => hcr.radius_pos)
    (fun _ _ hne => absurd rfl hne) (fun _ => hcr.transverse) fun _ => hcr.injective
  obtain ⟨-, himg, -, hseg, hhull⟩ := hl ()
  obtain ⟨σ, m, hfit⟩ := exists_renumber_fitsDisc D hseg hhull
  exact ⟨⟨renumber D σ, hD, MoveStep.crossingsApart_renumber hA σ, h,
    MoveStep.draws_renumber hdraw σ⟩, m, hfit, himg,
    touchesRimAtEnds_of_draws (MoveStep.draws_renumber hdraw σ) hcr himg, fun x hx =>
      (hhull (σ.symm x)).elim (fun hin => (subset_convexHull ℝ _).trans hin) fun hd =>
        absurd (hfit.2.2.2 x hx).1.1 (disjoint_left.1 hd (subset_convexHull ℝ _ (mem_insert _ _)))⟩

/-- **Adapted drawings exist.** -/
theorem hasAdaptedDrawings : HasAdaptedDrawings where
  exists_pair := by
    intro L₀ L₁ T c r a b X Y hcol hX hY K
    obtain ⟨A, m, hfit, himg, hrim, -⟩ := exists_drawn_fitsDisc X.drawing.generic
      (crossesRim_slice hcol (left_mem_Icc.2 hcol.lt.le) hX)
    obtain ⟨B, hag, hrim', heq, himg'⟩ :=
      exists_drawn_movedOutside hcol hX hY K.motion A hcol.radius_pos hfit himg
    exact ⟨A, B, c, r, m, sectionsAdapted_of_motion hcol hX (K.start hcol hX)
      (K.finish hcol hY) hcol.lt.le K.motion hcol.radius_pos hag hrim hrim' himg himg' heq⟩
  exists_middle := by
    intro L₀ L₁ T c r a b X Y W W' W'' K s t u S S' S'' hcol hX hst htu A C o ρ m hAC
    have key : ∀ B : Drawn W'.link, SectionsAdapted K s t A B o ρ m →
        ∃ B : Drawn W'.link, SectionsAdapted K s t A B o ρ m ∧ SectionsAdapted K t u B C o ρ m :=
      fun B h => ⟨B, h, IsAdapted.symm_trans h hAC⟩
    rcases hst.eq_or_lt with rfl | hlt
    · -- the same slice: the same drawing
      refine key (A.congr (S.isSliceAt.exists_reparam S'.isSliceAt) W'.drawing.generic)
        (isAdapted_of_eqOn (G := id) hcol.radius_pos.ne' hAC.radius_pos
          (hAC.agree.trans hAC.agree.symm) hAC.rim hAC.rim hAC.chart_disc hAC.chart_disc
          (fun x _ => rfl) (planeProj_holeAt_notMem K s) (planeProj_circleAt_notMem K s)
          (fun _ => rfl) fun _ => image_id _)
    obtain ⟨N⟩ := S.exists_motion hcol hX hlt S'
    obtain ⟨B, hag, hrim', heq, himg'⟩ := exists_drawn_movedOutside
      (S.isColumn hcol hlt S') S.isSliceAt S'.isSliceAt N A hAC.radius_pos
      hAC.agree.2.2.2.2.2.1 hAC.chart_disc
    exact key B (sectionsAdapted_of_motion hcol hX S S' hst N hAC.radius_pos hag hAC.rim hrim'
      hAC.chart_disc himg' heq)
  exists_inner := by
    intro L₀ L₁ T c c' r r' a b s t X Y W W' K S S' hcol hX hcol' hin K' A B o ρ m hAB
    have hst := hcol'.lt
    have hcolst := S.isColumn hcol hst S'
    have hr := hcol.radius_pos.ne'
    have hsubV : FoamCat.roundDisc c' r' ⊆ interior (FoamCat.roundDisc c r) := by
      rw [interior_roundDisc_eq hr]
      exact hin
    have hs₁ := left_mem_Icc.2 hst.le
    have ht₁ := right_mem_Icc.2 hst.le
    have hcr := crossesRim_slice hcolst hs₁ S.isSliceAt
    have hcr' := crossesRim_slice hcol' hs₁ S.isSliceAt
    -- the first drawing, made again inside the large disc
    obtain ⟨P, hP⟩ := A.draws.2.1
    obtain ⟨co, uo, hout⟩ := exists_runsAlong_not_inDisc A.draws hcr hAB.chart_disc
    obtain ⟨D, h, hD, hDA, hdraw, hagA, hrimA, heqA, himgA, hsmall⟩ :=
      exists_inserted (ι := Unit) hP hAB.radius_pos hcr A.uncoloured A.apart
        hAB.agree.2.2.2.2.2.1 A.draws.1 hAB.chart_disc hout (fun _ => c') (fun _ => r')
        (fun _ => hcr') fun _ => hsubV
    obtain ⟨o', ρ', m', hρ', hm, hsubU, himgA', hfit', hrimA'⟩ := hsmall ()
    set A₁ : Drawn W.link := ⟨D, hD, hDA, h, hdraw⟩
    -- the second, by a motion that keeps both discs
    obtain ⟨M, M', hplane, -, -⟩ := hcolst.exists_nested_motion hcol' hin
      (fun p hp hpt => K.shadow_mem hX hcol.lt.le hp
        (Icc_subset_Icc S.time_mem.1 S'.time_mem.2 hpt)) K.roundDisc_subset
    obtain ⟨B₁, hag', hrimB', heqB, himgB'⟩ := exists_drawn_movedOutside hcol' S.isSliceAt
      S'.isSliceAt M' A₁ hρ' hfit' himgA'
    have hsubU' := hsubU.trans interior_subset
    have hagU := agreeOutside_of_subset hag' (strictConvex_roundDisc o ρ)
      (isCompact_roundDisc o ρ) hagA.2.2.2.2.2.2.1 hsubU' hm
    have himgB : B₁.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r := by
      have hM : ∀ x, x ∉ FoamCat.roundDisc o' ρ' →
          (B₁.chart x ∈ FoamCat.roundDisc c r ↔ x ∈ FoamCat.roundDisc o ρ) := fun x hx => by
        rw [heqB fun h => hx (interior_subset h), Homeomorph.trans_apply, ← hplane]
        refine (M.mem_roundDisc_iff (t - s) (A₁.chart x, s)).trans ?_
        show h x ∈ FoamCat.roundDisc c r ↔ _
        rw [← himgA, h.injective.mem_set_image]
      ext y
      obtain ⟨x, rfl⟩ := B₁.chart.surjective y
      rw [B₁.chart.injective.mem_set_image]
      by_cases hx : x ∈ FoamCat.roundDisc o' ρ'
      · exact iff_of_true (hsubU' hx)
          (interior_subset (hsubV (himgB' ▸ mem_image_of_mem _ hx)))
      · exact (hM x hx).symm
    have hrimB := touchesRimAtEnds_of_draws B₁.draws
      (crossesRim_slice hcolst ht₁ S'.isSliceAt) himgB
    have heqU : EqOn B₁.chart (fun x => M.planeMap (A₁.chart x))
        (interior (Canon.roundDisc o ρ))ᶜ := fun x hx => by
      rw [heqB fun h => hx (interior_mono hsubU' h), Homeomorph.trans_apply, ← hplane]
    have h₀ : SectionsAdapted K s s A A₁ o ρ m :=
      isAdapted_of_eqOn (G := id) hr hAB.radius_pos hagA hAB.rim hrimA hAB.chart_disc himgA
        heqA (planeProj_holeAt_notMem K s) (planeProj_circleAt_notMem K s) (fun _ => rfl)
        fun _ => image_id _
    have h₁ : SectionsAdapted K s t A₁ B₁ o ρ m := sectionsAdapted_of_motion hcol hX S S'
      hst.le M hAB.radius_pos hagU hrimA hrimB himgA himgB heqU
    exact ⟨A₁, B₁, o', ρ', m', hsubU', hm,
      sectionsAdapted_of_motion hcol' S.isSliceAt (K'.start hcol' S.isSliceAt)
        (K'.finish hcol' S'.isSliceAt) hst.le M' hρ' hag' hrimA' hrimB' himgA' himgB' heqB,
      h₀, h₁, IsAdapted.symm_trans h₁ (IsAdapted.symm_trans h₀ hAB)⟩

end FloerLinks.LocalMaps

end
