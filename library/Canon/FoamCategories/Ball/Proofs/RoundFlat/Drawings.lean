/-
Drawings of the links between the stages of a round flat cobordism.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Fitted
import Canon.FoamCategories.Ball.Proofs.RigidCyclic
import Canon.FoamCategories.Ball.Proofs.Spliced.Drawing
import Canon.FoamCategories.Ball.Proofs.TwinExtensions
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Outside

/-!
# Adapted drawings along a flat cobordism

A cobordism that is flat over a compact set inside a round disc is supported over this disc, so
its end is drawn with the outside of a drawing of its start, fitting also a small disc inside the
set and placed by a similarity on the rim of this disc.  Over the set the end lies at one height
and over the rest of the disc it is the start, so its drawing has no crossings in the disc when
that of the start has none.

## Main results

* `FloerLinks.EventValues.IsFlatOver.isSupportedOver`: flat cobordisms are supported;
* `FloerLinks.EventValues.IsFlatOver.agreesOn_toPeriodOne`: their ends agree outside;
* `FloerLinks.EventValues.exists_adaptedDrawing`: **adapted drawings.**
-/

noncomputable section

open FoamCat Set GlFoam
open AffineMap (lineMap)
open FloerLinks.Adapted
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X : DrawnLink} {o c c' : ℝ × ℝ} {ρ r r' z₀ : ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A compact subset of an open round disc lies in a smaller concentric one. -/
theorem exists_openRoundDisc_of_isCompact (hr : 0 < r) (hV : IsCompact V)
    (hne : V.Nonempty) (hVc : V ⊆ Canon.openRoundDisc c r) :
    ∃ a ∈ Ioo 0 r, V ⊆ Canon.openRoundDisc c a := by
  obtain ⟨x, hx, hmax⟩ := hV.exists_isMaxOn hne
    ((by fun_prop : Continuous fun x : ℝ × ℝ =>
      (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2).continuousOn)
  have hlt : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < r ^ 2 := hVc hx
  set b := (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨√((b + r ^ 2) / 2), ⟨by positivity, (Real.sqrt_lt' hr).2 (by linarith)⟩,
    fun y hy => ?_⟩
  show _ < √((b + r ^ 2) / 2) ^ 2
  rw [Real.sq_sqrt (by positivity)]
  exact (hmax hy).trans_lt (by linarith)

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {m : ℕ}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {S : Knot.LinkCobordism K L'}

/-- A cobordism flat over a compact set in an open round disc is supported over the disc. -/
theorem IsFlatOver.isSupportedOver (hS : IsFlatOver S V z₀) (hr : 0 < r) (hV : IsCompact V)
    (hne : V.Nonempty) (hVc : V ⊆ Canon.openRoundDisc c r) : S.toSlab.IsSupportedOver c r := by
  obtain ⟨a, ha, hVa⟩ := exists_openRoundDisc_of_isCompact hr hV hne hVc
  refine ⟨a, ha, fun p hp => ?_⟩
  have hp' : planeProj p.1 ∉ V := fun hx => hp (hVa hx)
  rw [Knot.LinkCobordism.carrier_toSlab, K.image_toPeriodOne]
  exact ⟨fun h => ⟨h.2, (hS.rest p.2 h.2 p.1 hp').1 h.1⟩,
    fun h => ⟨(hS.rest p.2 h.1 p.1 hp').2 h.2, h.1⟩⟩

/-- The ends of a cobordism flat over a compact set in an open round disc agree outside it. -/
theorem IsFlatOver.agreesOn_toPeriodOne (hS : IsFlatOver S V z₀) (hr : 0 < r) (hV : IsCompact V)
    (hne : V.Nonempty) (hVc : V ⊆ Canon.openRoundDisc c r) :
    K.toPeriodOne.AgreesOn L'.toPeriodOne (Canon.openRoundDisc c r)ᶜ := by
  obtain ⟨a, ha, hag⟩ := (hS.isSupportedOver hr hV hne hVc).agreesOn
  have hsub := compl_subset_compl.2 (Canon.openRoundDisc_mono c ha.1.le ha.2.le)
  exact ⟨fun x hx => hag.mem_iff x (hsub hx), fun i s hs => hag.exists_pos_smul i s (hsub hs)⟩

/-- A diagram all of whose segments are in the disc has no crossings that a fitting keeps
outside. -/
theorem fitsDisc_eq_zero {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} (hU : StrictConvex ℝ U)
    (hfit : FitsDisc D U m) (hall : ∀ e, InDisc D U e) : m = 0 :=
  Nat.eq_zero_of_not_pos fun hm => by
    set x : Fin D.numCrossings := ⟨0, hm.trans_le hfit.1⟩
    obtain ⟨y, hy⟩ : (openSegment ℝ (D.tail (D.overEdge x)) (D.head (D.overEdge x))).Nonempty :=
      ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    exact eq_empty_iff_forall_notMem.1 (hfit.2.2.1 x hm) y
      ⟨segment_subset_convexHull (by simp [corners]) (by simp [corners])
        (openSegment_subset_segment ℝ _ _ hy),
        hU.openSegment_subset (hall _).1 (hall _).2 (D.tail_ne_head _) hy⟩

/-- (E) The end of a flat cobordism has a drawing that agrees outside the disc with that of the
start, has as many crossings, fits a small disc inside and is placed by the similarity on its
rim, clear of the quadrilaterals of the crossings. -/
theorem exists_adaptedDrawing (hρ : 0 < ρ)
    (hfit : AgreeOutside X.diagram X.diagram (Canon.roundDisc o ρ) X.diagram.numCrossings)
    (_hrim : TouchesRimAtEnds X.diagram (Canon.roundDisc o ρ))
    (himg : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hclean : X.link.toPeriodOne.HasCleanRim c r) {V : Set (ℝ × ℝ)} {z₀ : ℝ} (hV : IsCompact V)
    (hVc : V ⊆ Canon.openRoundDisc c r) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L)
    {S : Knot.LinkCobordism X.link L} (hS : IsFlatOver S V z₀)
    (hr' : 0 < r') (hsub : Canon.roundDisc c' r' ⊆ interior V)
    (hclean' : L.toPeriodOne.HasCleanRim c' r') :
    ∃ (D : DrawnDiagram) (_ : D.IsUncoloured) (_ : CrossingsApart D)
      (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (_ : Draws D L h) (o' : ℝ × ℝ) (ρ' : ℝ),
      AgreeOutside X.diagram D (Canon.roundDisc o ρ) X.diagram.numCrossings ∧
      D.numCrossings = X.diagram.numCrossings ∧
      TouchesRimAtEnds D (Canon.roundDisc o ρ) ∧
      EqOn h X.chart (interior (Canon.roundDisc o ρ))ᶜ ∧
      h '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
      0 < ρ' ∧ Canon.roundDisc o' ρ' ⊆ interior (Canon.roundDisc o ρ) ∧
      FitsDisc D (Canon.roundDisc o' ρ') D.numCrossings ∧
      TouchesRimAtEnds D (Canon.roundDisc o' ρ') ∧
      h '' Canon.roundDisc o' ρ' = Canon.roundDisc c' r' ∧
      (∀ p ∈ frontier (Canon.roundDisc o' ρ'), h p = c' + (r' / ρ') • (p - o')) ∧
      ∀ x, Disjoint (convexHull ℝ (corners D x)) (Canon.roundDisc o' ρ') := by
  -- the radius may be taken positive
  have hc' : c' ∈ Canon.roundDisc c' r' := by
    show (c'.1 - c'.1) ^ 2 + (c'.2 - c'.2) ^ 2 ≤ r' ^ 2
    nlinarith [sq_nonneg r']
  have hne : V.Nonempty := ⟨c', interior_subset (hsub hc')⟩
  have hrp : 0 < |r| := abs_pos.2 fun h => by
    have h' : (c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2 < r ^ 2 := hVc (interior_subset (hsub hc'))
    rw [h] at h'
    nlinarith [sq_nonneg (c'.1 - c.1), sq_nonneg (c'.2 - c.2)]
  have hclosed : Canon.roundDisc c |r| = Canon.roundDisc c r := by simp [Canon.roundDisc]
  rw [← hclosed] at himg ⊢
  replace hVc : V ⊆ Canon.openRoundDisc c |r| := hVc.trans (by simp [Canon.openRoundDisc])
  replace hclean : X.link.toPeriodOne.HasCleanRim c |r| := fun i s h =>
    hclean i s (h.trans (sq_abs r))
  clear hclosed
  generalize hR : |r| = rp at *
  clear hR
  obtain ⟨P, hP⟩ := hP
  have hint : interior (Canon.roundDisc c rp) = Canon.openRoundDisc c rp :=
    LocalMaps.interior_roundDisc_eq hrp.ne'
  have hag := hS.agreesOn_toPeriodOne hrp hV hne hVc
  have hXd : Draws X.diagram (Knot.Link.ofPeriodOne X.link.toPeriodOne (Equiv.refl _)) X.chart := by
    rw [Knot.Link.ofPeriodOne_toPeriodOne]
    exact X.draws
  have hcrX := LocalMaps.crossesRim_of_hasCleanRim hrp hclean
  have hcrL : CrossesRim L c rp := by
    have h := LocalMaps.crossesRim_of_agreesOn hag.symm hcrX
    rwa [Knot.Link.ofPeriodOne_toPeriodOne] at h
  have hcrL' : CrossesRim L c' r' := by
    have h := LocalMaps.crossesRim_of_hasCleanRim hr' hclean'
    rwa [Knot.Link.ofPeriodOne_toPeriodOne] at h
  -- the segments of the start outside, along the end
  obtain ⟨D₀, co, uo, hag₀, hA₀, hrun₀⟩ : ∃ (D₀ : DrawnDiagram) (co : Fin D₀.numEdges → Fin n)
      (uo : Fin D₀.numEdges → ℝ → ℝ),
      AgreeOutside X.diagram D₀ (Canon.roundDisc o ρ) X.diagram.numCrossings ∧ CrossingsApart D₀ ∧
      RunsAlong D₀ (fun e => ¬InDisc D₀ (Canon.roundDisc o ρ) e) L X.chart
        (interior (Canon.roundDisc c rp))ᶜ co uo := by
    obtain ⟨comp, u, hrun⟩ := exists_runsAlong_not_inDisc (o := o) (ρ := ρ) hXd hcrX himg
    have hout : ∀ e, ¬InDisc X.diagram (FoamCat.roundDisc o ρ) e → ∀ s ∈ Icc (0 : ℝ) 1,
        X.chart (lineMap (X.diagram.tail e) (X.diagram.head e) s) ∈
          (Canon.openRoundDisc c rp)ᶜ := fun e he s hs =>
      LocalMaps.chart_notMem hrp.ne' himg hfit.2.2.2.2.2.1 he hs
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · have hall : ∀ e, InDisc X.diagram (Canon.roundDisc o ρ) e := fun e => not_not.1 fun he => by
        have hx := hout e he 0 (left_mem_Icc.2 zero_le_one)
        obtain ⟨i, -⟩ := mem_iUnion.1 ((hag.mem_iff _ (by
          show planeProj (Knot.Link.ofPeriodOne X.link.toPeriodOne (Equiv.refl _) (comp e)
            (u e 0)) ∈ _
          rw [(hrun.1 e he).2.2 0 (left_mem_Icc.2 zero_le_one)]
          exact hx)).2 (mem_iUnion.2 ⟨_, _, rfl⟩))
        exact hn.false i
      obtain ⟨A, g, hA, hAa, hAd⟩ := Picture.exists_drawnLink_of_isProjectionOf hP
      obtain ⟨-, -, compA, uA, -⟩ := hAd
      have : IsEmpty (Fin A.numEdges) := compA.isEmpty
      have : IsEmpty (Fin A.numCrossings) := A.overEdge.isEmpty
      have hm := fitsDisc_eq_zero hfit.1 hfit.2.2.2.2.2.1 hall
      refine ⟨A, compA, uA, ⟨hfit.1, hfit.2.1, hfit.2.2.1, X.uncoloured, hA, hfit.2.2.2.2.2.1,
        ⟨hm ▸ Nat.zero_le _, isEmptyElim, isEmptyElim, isEmptyElim⟩, ?_,
        fun x x' _ h => absurd h (by omega)⟩, hAa,
        ⟨isEmptyElim, isEmptyElim, fun i => isEmptyElim i, isEmptyElim⟩⟩
      ext p
      exact ⟨fun ⟨e, he, _⟩ => absurd (hall e) he, fun ⟨e, _⟩ => isEmptyElim e⟩
    · have : Nonempty (Fin L.toPeriodOne.numComponents) := hn
      rw [LocalMaps.interior_roundDisc_eq hrp.ne'] at hrun
      obtain ⟨co, uo, h⟩ := hrun.exists_agreesOn hout hag
      rw [Knot.Link.ofPeriodOne_toPeriodOne, ← hint] at h
      exact ⟨X.diagram, co, uo, hfit, X.apart, h⟩
  -- over the disc the end has no double points: on the set it is level, elsewhere the start
  obtain ⟨ε, hε, htop⟩ := S.top'
  have h1 : ∀ y, (y, (1 : ℝ)) ∈ S.carrier ↔ y ∈ L.carrier := (htop 1 (by linarith)).1
  have hnodouble : ∀ a ∈ L.carrier, ∀ b ∈ L.carrier, a ≠ b → planeProj a = planeProj b →
      planeProj a ∉ interior (Canon.roundDisc c rp) := by
    intro a ha b hb hab hp hmem
    by_cases haV : planeProj a ∈ V
    · refine hab ?_
      ext i
      fin_cases i
      exacts [congrArg Prod.fst hp, congrArg Prod.snd hp,
        (hS.height 1 (right_mem_Icc.2 zero_le_one) a haV ((h1 a).2 ha)).trans
          (hS.height 1 (right_mem_Icc.2 zero_le_one) b (hp ▸ haV) ((h1 b).2 hb)).symm]
    · obtain ⟨cr, hcr⟩ := Placement.exists_crossPoint_of_double X.draws
        ((hS.rest 1 (right_mem_Icc.2 zero_le_one) a haV).1 ((h1 a).2 ha))
        ((hS.rest 1 (right_mem_Icc.2 zero_le_one) b (hp ▸ haV)).1 ((h1 b).2 hb)) hab hp
      refine eq_empty_iff_forall_notMem.1 (hfit.2.2.2.2.2.1.2.2.1 cr cr.2) _
        ⟨segment_subset_convexHull (by simp [corners]) (by simp [corners]) hcr.1, ?_⟩
      rw [← himg, ← X.chart.image_interior] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      rw [← hze, X.chart.symm_apply_apply]
      exact hz
  -- some drawing of the part over the disc: it has no crossings there
  obtain ⟨E, g, o', ρ', ci, ui, hEA, hgU, hgH, hrun, hseg, hhull, hρ', hsubU, hgW, hgfix, hseg'⟩ :=
    exists_fittedSimilar hP hρ hcrL X.draws.1 himg hcrL' ((hsub.trans interior_subset).trans
      (hVc.trans (LocalMaps.interior_roundDisc_eq hrp.ne').ge))
  have hcov : ∀ x, InDisc E (Canon.roundDisc o ρ) (E.overEdge x) ∨
      InDisc E (Canon.roundDisc o ρ) (E.underEdge x) → x ∈ range (Fin.elim0 : Fin 0 → _) := by
    intro x hx
    rcases hhull x with hU | hdis
    · have hin : ∀ y ∈ corners E x, y ∈ Canon.roundDisc o ρ := fun y hy =>
        interior_subset (hU (subset_convexHull ℝ _ hy))
      obtain ⟨q, hq, hq'⟩ := (E.crosses x).2
      have hqi : q ∈ interior (Canon.roundDisc o ρ) :=
        hU (segment_subset_convexHull (by simp [corners]) (by simp [corners])
          (openSegment_subset_segment ℝ _ _ hq))
      have hxo : InDisc E (Canon.roundDisc o ρ) (E.overEdge x) :=
        ⟨hin _ (by simp [corners]), hin _ (by simp [corners])⟩
      have hxu : InDisc E (Canon.roundDisc o ρ) (E.underEdge x) :=
        ⟨hin _ (by simp [corners]), hin _ (by simp [corners])⟩
      rw [openSegment_eq_image_lineMap] at hq hq'
      obtain ⟨s, hs, rfl⟩ := hq
      obtain ⟨s', hs', e'⟩ := hq'
      have hlt := hrun.2.2.2 x hxo hxu s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs')
        e'.symm
      have ho := (hrun.1 _ hxo).2.2 s (Ioo_subset_Icc_self hs)
      have hu := (hrun.1 _ hxu).2.2 s' (Ioo_subset_Icc_self hs')
      rw [e'] at hu
      refine (hnodouble _ (mem_iUnion.2 ⟨ci (E.overEdge x), ui (E.overEdge x) s, rfl⟩) _
        (mem_iUnion.2 ⟨ci (E.underEdge x), ui (E.underEdge x) s', rfl⟩)
        (fun e => hlt.ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e))
        (ho.trans hu.symm) ?_).elim
      rw [ho]
      show _ ∈ interior (FoamCat.roundDisc c rp)
      rw [← hgU, ← g.image_interior]
      exact mem_image_of_mem g hqi
    · rcases hx with hx | hx <;>
        exact absurd hx.1 (disjoint_left.1 hdis (subset_convexHull ℝ _ (by simp [corners])))
  obtain ⟨G, h, hdraw, hhH, hhg, himgh⟩ :=
    exists_glued hρ X.draws.1 himg hgU hgH hag₀.2.2.2.2.2.2.1 hseg (ι := Fin.elim0)
      (fun j => j.elim0) (fun j => j.elim0) hcov ⟨P, hP⟩ hcrL hrun₀ hrun
  have hagD := hag₀.trans (G.agreeOutside hag₀.2.2.2.2.1 (isCompact_roundDisc o ρ)
    hag₀.2.2.1)
  have hsub' := hsubU.trans interior_subset
  have himg' : h '' Canon.roundDisc o' ρ' = Canon.roundDisc c' r' :=
    ((hhg.mono hsub').image_eq).trans hgW
  -- all crossings are outside the disc
  have houter : ∀ x : Fin G.glue.numCrossings,
      Disjoint (convexHull ℝ (corners G.glue x)) (interior (Canon.roundDisc o ρ)) := fun x =>
    disjoint_iff_inter_eq_empty.2 (hagD.2.2.2.2.2.2.1.2.2.1 x x.2)
  refine ⟨G.glue, fun _ => rfl, G.crossingsApart hA₀ hEA (.inl fun j => j.elim0), h, hdraw, o', ρ',
    hagD, rfl, G.touchesRimAtEnds, hhH, himgh, hρ', hsubU, ⟨le_rfl, fun e => ?_,
      fun x _ => disjoint_iff_inter_eq_empty.1
        ((houter x).mono_right (interior_mono hsub')),
      fun x hx => absurd x.2 hx.not_gt⟩,
    touchesRimAtEnds_of_draws hdraw hcrL' himg', himg', fun p hp => ?_,
    fun x => (houter x).mono_right hsubU⟩
  · show (gluedTail (edgeEquiv D₀ E (Canon.roundDisc o ρ) e) ∈ _ ∧
        gluedHead (edgeEquiv D₀ E (Canon.roundDisc o ρ) e) ∈ _) ∨
      segment ℝ (gluedTail (edgeEquiv D₀ E (Canon.roundDisc o ρ) e))
        (gluedHead (edgeEquiv D₀ E (Canon.roundDisc o ρ) e)) ∩ _ = ∅
    rcases edgeEquiv D₀ E (Canon.roundDisc o ρ) e with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact .inr (eq_empty_iff_forall_notMem.2 fun y hy => G.notMem_interior ha hy.1
        (interior_mono hsub' hy.2))
    · exact hseg' b
  · rw [hhg (hsub' ((isCompact_roundDisc o' ρ').isClosed.frontier_subset hp))]
    exact hgfix p hp

end FloerLinks.EventValues

end
