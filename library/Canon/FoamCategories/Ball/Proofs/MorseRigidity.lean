/-
The columns with the tangles of a Morse event are rigid.
-/
import Canon.FoamCategories.Ball.Proofs.EventMaps
import Canon.FoamCategories.Ball.Proofs.MoveGenerators
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RunsAlongMap
import Canon.Lemmas.FloerLinks.Adapted.RunsSides
import Canon.Lemmas.FloerLinks.Locality.Joined
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MorseTangles

/-!
# Rigidity at Morse events

In adapted drawings of a column with the tangles of a Morse event both insides are without
crossings.  At an extremum one is empty and the other is one circle; at a saddle each is two arcs,
with ends matched across the rim and paired differently.  So the insides are joined, take one
pigment, and the tangle maps of every degree are told by the power of the root value.

## Main results

* `FloerLinks.LocalMaps.numCrossings_eq_of_crossingless`: no crossing inside.
* `FloerLinks.LocalMaps.hasMorseRigidity`: **columns of Morse events are rigid.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {L : Canon.Link} {A : Drawn L} {o c : ℝ × ℝ} {ρ r : ℝ} {m k : ℕ}
  {e : Fin k → Canon.PictureEnd} {T : Canon.VirtualTangleDiagram k}
  {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → Canon.PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- The point of the drawing under a point of the link. -/
def drawnPoint (A : Drawn L) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  A.chart.symm (planeProj x)

/-- The point of the drawing under a point depends continuously on it. -/
theorem continuous_drawnPoint (A : Drawn L) : Continuous (drawnPoint A) :=
  A.chart.symm.continuous.comp (by unfold planeProj; fun_prop)

/-- **A drawing that fits the disc has its inside under what lies over the disc.** -/
theorem image_overDisc (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m) :
    drawnPoint A '' L.overDisc c r =
      Locality.insideSupport (Canon.roundDisc o ρ) A.diagram := by
  obtain ⟨comp, u, hu, -, hcover, -⟩ :=
    Adapted.exists_runsAlong_inDisc A.draws hL himg hfit.2.1
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  ext q
  simp only [Locality.insideSupport, mem_iUnion₂, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    obtain ⟨i, s, rfl⟩ : ∃ i s, L.curve i s = x := by simpa [Canon.Link.image] using hx
    have hs : Knot.Link.ofPeriodOne L (Equiv.refl _) i (2 * Real.pi * s) = L.curve i s := by
      rw [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply, inv_mul_cancel_left₀ hπ]
    obtain ⟨f, hf, v, hv, e'⟩ := hcover i (2 * Real.pi * s) (by rw [hs]; exact hd)
    refine ⟨f, hf, ?_⟩
    rw [drawnPoint, ← hs, e', (hu f hf).2.2 v hv, A.chart.symm_apply_apply,
      segment_eq_image_lineMap]
    exact mem_image_of_mem _ hv
  · rintro ⟨f, hf, hq⟩
    rw [segment_eq_image_lineMap] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    refine ⟨Knot.Link.ofPeriodOne L (Equiv.refl _) (comp f) (u f v), ⟨?_, ?_⟩, ?_⟩
    · rw [Knot.Link.ofPeriodOne_apply]
      exact mem_iUnion.2 ⟨_, _, rfl⟩
    · show planeProj _ ∈ _
      rw [(hu f hf).2.2 v hv, ← himg]
      exact mem_image_of_mem _ ((strictConvex_roundDisc o ρ).convex.segment_subset hf.1 hf.2
        (segment_eq_image_lineMap ℝ (A.diagram.tail f) (A.diagram.head f) ▸ mem_image_of_mem _ hv))
    · rw [drawnPoint, (hu f hf).2.2 v hv, A.chart.symm_apply_apply]

/-- **Where the tangle over the disc has no crossing the drawing has none in its disc.** -/
theorem numCrossings_eq_of_crossingless
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m)
    (h : L.IsFilling (.disc c r) e T point ends circle) [IsEmpty (Fin T.numCrossings)] :
    A.diagram.numCrossings = m := by
  obtain ⟨hm, -, -, hin⟩ := hfit
  refine le_antisymm (not_lt.1 fun hlt => ?_) hm
  set x : Fin A.diagram.numCrossings := ⟨m, hlt⟩
  obtain ⟨ho, hu⟩ := hin x le_rfl
  obtain ⟨-, -, comp, u, hseg, -, -, hcross⟩ := A.draws
  obtain ⟨q, hq, hq'⟩ := (A.diagram.crosses x).2
  have hqi : q ∈ interior (Canon.roundDisc o ρ) := (strictConvex_roundDisc o ρ).openSegment_subset
    ho.1 ho.2 (A.diagram.tail_ne_head _) hq
  rw [openSegment_eq_image_lineMap] at hq hq'
  obtain ⟨s, hs, rfl⟩ := hq
  obtain ⟨s', hs', e'⟩ := hq'
  have hlt' := hcross x s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs') e'.symm
  have ho' := (hseg (A.diagram.overEdge x)).2.2 s (Ioo_subset_Icc_self hs)
  have hu' := (hseg (A.diagram.underEdge x)).2.2 s' (Ioo_subset_Icc_self hs')
  rw [e'] at hu'
  have hmem : A.chart (AffineMap.lineMap (A.diagram.tail (A.diagram.overEdge x))
      (A.diagram.head (A.diagram.overEdge x)) s) ∈ Canon.openRoundDisc c r := by
    have hr : r ≠ 0 := h.isPiece.proper.1.ne'
    have := mem_image_of_mem A.chart hqi
    rw [A.chart.image_interior, himg] at this
    exact sub_neg.1 ((MorseFlat.mem_interior_iff_discFun hr).1 this)
  rw [Knot.Link.ofPeriodOne_apply] at ho' hu'
  have := h.isPiece.simple _ _ _ _
    (show L.shadow _ _ ∈ _ from ⟨mem_of_eq_of_mem ho' hmem, by simp⟩)
    (ho'.trans hu'.symm)
  rw [Knot.Link.ofPeriodOne_apply, Knot.Link.ofPeriodOne_apply, this] at hlt'
  exact lt_irrefl _ hlt'

/-- Without ends and with one circle at most what lies over the disc is connected. -/
theorem isPreconnected_overDisc (h : L.IsFilling (.disc c r) e T point ends circle)
    [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin k)] (h1 : T.numFreeCircles ≤ 1) :
    IsPreconnected (L.overDisc c r) := by
  have hP := h.isPiece
  -- a component with a point over the disc is a circle
  have hcirc : ∀ i u, L.shadow i u ∈ Canon.roundDisc c r →
      range (L.curve i) ∈ range circle ∧ range (L.curve i) ⊆ L.overDisc c r := fun i u hu => by
    set g : ℝ → ℝ := fun v => ((L.shadow i v).1 - c.1) ^ 2 + ((L.shadow i v).2 - c.2) ^ 2
    have hg : Continuous g :=
      have hsc := (L.contDiff_shadow_infty i).continuous
      ((hsc.fst.sub continuous_const).pow 2).add ((hsc.snd.sub continuous_const).pow 2)
    have hall : ∀ v, g v < r ^ 2 := fun v => by
      by_contra hv
      obtain ⟨w, -, hw⟩ := intermediate_value_uIcc (a := u) (b := v) hg.continuousOn
        (mem_uIcc_of_le hu (not_lt.1 hv))
      obtain ⟨j, -⟩ := hP.isRimList.2.1 i w hw
      exact isEmptyElim j
    exact ⟨hP.range_circle.symm.subset ⟨i, rfl, fun v => ⟨hall v, fun hv => by simp at hv⟩⟩,
      range_subset_iff.2 fun v => ⟨mem_iUnion.2 ⟨i, v, rfl⟩, (hall v).le⟩⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨i, u, rfl⟩ : ∃ i u, L.curve i u = x := by simpa [Canon.Link.image] using hx.1
  obtain ⟨j, v, rfl⟩ : ∃ j v, L.curve j v = y := by simpa [Canon.Link.image] using hy.1
  obtain ⟨⟨a, ha⟩, hsub⟩ := hcirc i u hx.2
  obtain ⟨⟨b, hb⟩, -⟩ := hcirc j v hy.2
  obtain rfl : a = b := Fin.ext (by omega)
  exact ⟨range (L.curve i), hsub, mem_range_self u, (ha.symm.trans hb) ▸ mem_range_self v,
    isPreconnected_range (L.smooth i).continuous⟩

/-- Without circles each point over the disc is joined to an end. -/
theorem exists_join_end (h : L.IsFilling (.disc c r) e T point ends circle)
    [IsEmpty (Fin T.numCrossings)] (h0 : T.numFreeCircles = 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L.overDisc c r) :
    ∃ j, ∃ S, IsPreconnected S ∧ S ⊆ L.overDisc c r ∧ x ∈ S ∧ (e j).1 ∈ S := by
  have hP := h.isPiece
  obtain ⟨i, u, rfl⟩ : ∃ i u, L.curve i u = x := by simpa [Canon.Link.image] using hx.1
  set g : ℝ → ℝ := fun v => ((L.shadow i v).1 - c.1) ^ 2 + ((L.shadow i v).2 - c.2) ^ 2
  have hg : Continuous g :=
    have hsc := (L.contDiff_shadow_infty i).continuous
    ((hsc.fst.sub continuous_const).pow 2).add ((hsc.snd.sub continuous_const).pow 2)
  have hper : Function.Periodic g 1 := fun v => by
    simp only [g, show L.shadow i (v + 1) = L.shadow i v from
      congrArg planeProj (L.periodic i v)]
  obtain ⟨v, hv⟩ : ∃ v, r ^ 2 ≤ g v := by
    by_contra hall
    push Not at hall
    have hmem : range (L.curve i) ∈ range circle :=
      hP.range_circle.symm.subset ⟨i, rfl, fun v => ⟨hall v, fun hv => by simp at hv⟩⟩
    obtain ⟨a, -⟩ := hmem
    exact absurd a.pos (by omega)
  -- the first time after `u` on the rim
  set W := {w ∈ Ici u | r ^ 2 ≤ g w}
  have hWne : W.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_ge (u - v)
    exact ⟨v + n, show u ≤ v + n by linarith, hv.trans_eq
      (by simpa using (hper.nat_mul n v).symm)⟩
  have hWc : IsClosed W := isClosed_Ici.inter (isClosed_le continuous_const hg)
  have hWb : BddBelow W := ⟨u, fun w hw => hw.1⟩
  obtain ⟨huw, hw⟩ : sInf W ∈ W := hWc.csInf_mem hWne hWb
  set w := sInf W
  have hbefore : ∀ z ∈ Ico u w, g z < r ^ 2 := fun z hz =>
    not_le.1 fun hge => (csInf_le hWb ⟨hz.1, hge⟩).not_gt hz.2
  have hwle : g w ≤ r ^ 2 := by
    rcases (show u ≤ w from huw).eq_or_lt with e₀ | hlt
    · exact e₀ ▸ hx.2
    · exact (continuousWithinAt_Ioo_iff_Iio hlt).2 hg.continuousWithinAt |>.closure_le
        (f := g) (by rw [closure_Ioo hlt.ne]; exact right_mem_Icc.2 hlt.le)
        continuousWithinAt_const fun z hz => (hbefore z ⟨hz.1.le, hz.2⟩).le
  obtain ⟨j, hj⟩ := hP.isRimList.2.1 i w (le_antisymm hwle hw)
  refine ⟨j, L.curve i '' Icc u w, isPreconnected_Icc.image _
    (L.smooth i).continuous.continuousOn, ?_, mem_image_of_mem _ (left_mem_Icc.2 huw),
    hj ▸ mem_image_of_mem _ (right_mem_Icc.2 huw)⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨mem_iUnion.2 ⟨i, z, rfl⟩, ?_⟩
  rcases hz.2.eq_or_lt with rfl | hlt
  · exact hwle
  · exact (hbefore z ⟨hz.1, hlt⟩).le

/-- **Columns with the tangles of a Morse event are rigid.** -/
theorem hasMorseRigidity (hA : HasAdaptedDrawings) {N : ℕ} (hN : 0 < N) :
    HasMorseRigidity N := by
  intro L₀ L₁ T c r a b d X Y hcol htan hX hY K
  obtain ⟨A, B, o, ρ, m, hAB⟩ := hA.exists_pair hcol hX hY K
  obtain ⟨hc, hc', -, hkind⟩ := htan hX hY K
  have hU := K.isFilling K.discHole
  have hU' := K.isFilling' K.discHole
  simp only [Canon.PictureRegion.ofDisc, Canon.PictureRegion.hole_mk, ColumnCut.discHole,
    Fin.append_left, Canon.PictureHole.map] at hU hU'
  obtain ⟨hsc, -, -, -, -, hfit, hfit', -⟩ := id hAB.agree
  have hr := hcol.radius_pos.ne'
  have hm := numCrossings_eq_of_crossingless hAB.chart_disc hfit hU
  have hm' := numCrossings_eq_of_crossingless hAB.chart_disc' hfit' hU'
  have hsup := image_overDisc (Adapted.crossesRim_slice hcol (left_mem_Icc.2 hcol.lt.le) hX)
    hAB.chart_disc hfit
  have hsup' := image_overDisc (Adapted.crossesRim_slice hcol (right_mem_Icc.2 hcol.lt.le) hY)
    hAB.chart_disc' hfit'
  refine ⟨A, B, o, ρ, m, hAB, (Locality.isRigid_of_hasOnePigmentInside hm hm'
    (Locality.hasOnePigmentInside_of_joined hN hm hm' hAB.rim ?_)).isRigidAt
      (TangleMaps.sameInside_refl _ _ _) (TangleMaps.sameInside_refl _ _ _)⟩
  intro β κ hconst hrimEq
  -- constant along connected sets over the disc
  have hF : ∀ {S}, IsPreconnected S → S ⊆ X.link.overDisc c r → ∀ x ∈ S, ∀ y ∈ S,
      κ false (drawnPoint A x) = κ false (drawnPoint A y) := fun {S} hS hsub x hx y hy =>
    hconst false _ (hS.image _ (continuous_drawnPoint A).continuousOn)
      ((image_mono hsub).trans hsup.subset) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  have hG : ∀ {S}, IsPreconnected S → S ⊆ Y.link.overDisc c r → ∀ x ∈ S, ∀ y ∈ S,
      κ true (drawnPoint B x) = κ true (drawnPoint B y) := fun {S} hS hsub x hx y hy =>
    hconst true _ (hS.image _ (continuous_drawnPoint B).continuousOn)
      ((image_mono hsub).trans hsup'.subset) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  suffices hv : ∃ v, (∀ x ∈ X.link.overDisc c r, κ false (drawnPoint A x) = v) ∧
      ∀ y ∈ Y.link.overDisc c r, κ true (drawnPoint B y) = v by
    obtain ⟨v, hv, hv'⟩ := hv
    have hall : ∀ bb x, x ∈ Locality.insideSupport (Canon.roundDisc o ρ)
        (cond bb B.diagram A.diagram) → κ bb x = v := fun bb x hx => by
      cases bb
      · obtain ⟨y, hy, rfl⟩ := hsup.symm.subset hx
        exact hv y hy
      · obtain ⟨y, hy, rfl⟩ := hsup'.symm.subset hx
        exact hv' y hy
    exact fun bb bb' x y hx hy => (hall bb x hx).trans (hall bb' y hy).symm
  rcases hkind with ⟨-, hempty, hcirc⟩ | ⟨-, h0, h0', i, -, hall⟩
  · -- an extremum
    rcases hcirc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hX0 : X.link.overDisc c r = ∅ := not_nonempty_iff_eq_empty.1 fun hne =>
        (hU.numFreeCircles_pos hne).ne' h₁
      rcases (Y.link.overDisc c r).eq_empty_or_nonempty with hY0 | ⟨y₀, hy₀⟩
      · exact ⟨κ false 0, by simp [hX0], by simp [hY0]⟩
      exact ⟨κ true (drawnPoint B y₀), by simp [hX0], fun y hy =>
        hG (isPreconnected_overDisc hU' h₂.le) subset_rfl y hy y₀ hy₀⟩
    · have hY0 : Y.link.overDisc c r = ∅ := not_nonempty_iff_eq_empty.1 fun hne =>
        (hU'.numFreeCircles_pos hne).ne' h₂
      rcases (X.link.overDisc c r).eq_empty_or_nonempty with hX0 | ⟨x₀, hx₀⟩
      · exact ⟨κ false 0, by simp [hX0], by simp [hY0]⟩
      exact ⟨κ false (drawnPoint A x₀), fun x hx =>
        hF (isPreconnected_overDisc hU h₁.le) subset_rfl x hx x₀ hx₀, by simp [hY0]⟩
  -- a saddle
  let p (j : Fin (K.numEnds K.discHole)) : EuclideanSpace ℝ (Fin 3) := (K.hole K.discHole j).1
  let p' (j : Fin (K.numEnds K.discHole)) : EuclideanSpace ℝ (Fin 3) := K.motion.spaceMap (p j)
  let F (j : Fin (K.numEnds K.discHole)) : β := κ false (drawnPoint A (p j))
  have hjoin : ∀ j, F ((K.tangle K.discHole).stateOtherEnd ∅ j) = F j := fun j => by
    obtain ⟨S, hS, hsub, h₁, h₂⟩ := hU.exists_preconnected_join j
    exact hF hS hsub _ h₂ _ h₁
  have hjoin' : ∀ j, κ true (drawnPoint B (p' ((K.tangle' K.discHole).stateOtherEnd ∅ j))) =
      κ true (drawnPoint B (p' j)) := fun j => by
    obtain ⟨S, hS, hsub, h₁, h₂⟩ := hU'.exists_preconnected_join j
    exact hG hS hsub _ h₂ _ h₁
  have hcross : ∀ j, F j = κ true (drawnPoint B (p' j)) := fun j => by
    obtain ⟨S, -, hsub, hmem, -⟩ := hU.exists_preconnected_join j
    obtain ⟨S', -, hsub', hmem', -⟩ := hU'.exists_preconnected_join j
    have hpt : drawnPoint B (p' j) = drawnPoint A (p j) := by
      have := hAB.end_eq ⟨K.discHole, j⟩
      simp only [ColumnCut.holeAt, Prod.map_fst, K.motion.spaceAt_start, K.motion.spaceAt_end,
        id_eq] at this
      exact (B.chart.symm_apply_eq.2 this.symm).trans rfl
    refine (hrimEq (drawnPoint A (p j)) (notMem_interior_symm hr hAB.chart_disc (K.hole_notMem _ j))
      (hsup.subset ⟨p j, hsub hmem, rfl⟩)
      (hpt ▸ hsup'.subset ⟨p' j, hsub' hmem', rfl⟩)).trans (congrArg (κ true) hpt.symm)
  have hswap : ∀ j, F ((K.tangle' K.discHole).stateOtherEnd ∅ j) = F j := fun j => by
    rw [hcross, hjoin', ← hcross]
  have hends : ∀ j, F j = F i := fun j => by
    rcases hall j with rfl | rfl | rfl | rfl
    exacts [rfl, hjoin i, hswap i, (hjoin _).trans (hswap i)]
  refine ⟨F i, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨j, S, hS, hsub, hxS, hjS⟩ := exists_join_end hU h0 hx
    exact (hF hS hsub x hxS _ hjS).trans (hends j)
  · obtain ⟨j, S, hS, hsub, hyS, hjS⟩ := exists_join_end hU' h0' hy
    exact (hG hS hsub y hyS _ hjS).trans ((hcross j).symm.trans (hends j))

end FloerLinks.LocalMaps

end
