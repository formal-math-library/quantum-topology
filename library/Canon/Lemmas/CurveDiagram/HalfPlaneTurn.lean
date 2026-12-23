/-
Turns at a marked point on the boundary of a surface: an arc of the closed half-plane.
-/
import Canon.Skein.Diagram.KChain
import Canon.Lemmas.CurveDiagram.HalfPlaneArc

/-!
# Turns at a marked point on the boundary

At a marked point on the boundary of a surface two segments of a curve diagram are joined by
exactly one turn.  This file proves it for the straight arc `CurveDiagram.halfPlaneArc` of the
closed half-plane from the boundary point `(0, 0)` to the interior point `(1, 0)`.

* `CurveDiagram.halfPlaneTurnArc`: the constant arcs at the boundary end.
* `CurveDiagram.nonempty_unique_turn_halfPlaneArc`: there is exactly one turn at the boundary
  point from the arc run backwards to the arc run forwards.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-! ### The turn at the boundary end -/

section Turn

open Skein.HalfPlaneBand
open scoped EuclideanSpace

/-- The constant path at the point `(a, 0)` of the straight arc of the half-plane, in the half
disc of radius `r`, represents a turn at the boundary end from the arc run backwards to the arc
run forwards. -/
theorem isTurnArc_refl_halfPlaneArc {a r : ℝ} (ha : 0 < a) (har : a ≤ r) (hr : r < 1) :
    WeakSegment.IsTurnArc halfPlaneSegRev halfPlaneSeg true false (halfPlaneDisc r) a a
      (Path.refl (halfPlaneArc.curve (.inl (0 : Fin 1)) a)) := by
  have ha1 : a < 1 := har.trans_lt hr
  have hp : halfPlaneArc.curve halfPlaneSegRev.comp (halfPlaneSegRev.endpoint true) = pt 0 0 :=
    curve_halfPlaneArc_zero
  refine ⟨isClosedDisc_halfPlaneDisc (ha.trans_le har), ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    refine continuous_halfPlaneCoord.continuousAt.preimage_mem_nhds ?_
    rw [halfPlaneCoord_pt le_rfl]
    exact Metric.closedBall_mem_nhds (0 : ℂ) (ha.trans_le har)
  · rw [hp]
    exact marks_inter_halfPlaneDisc hr
  · exact ⟨mem_uIcc.2 (.inr ⟨ha.le, ha1.le⟩), ha.ne'⟩
  · exact ⟨mem_uIcc.2 (.inl ⟨ha.le, ha1.le⟩), ha.ne'⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ uIcc a 0 := hu
    rw [uIcc_of_ge ha.le] at hu'
    exact curve_halfPlaneArc_mem_halfPlaneDisc ⟨hu'.1, hu'.2.trans har⟩ hr.le
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ uIcc 0 a := hu
    rw [uIcc_of_le ha.le] at hu'
    exact curve_halfPlaneArc_mem_halfPlaneDisc ⟨hu'.1, hu'.2.trans har⟩ hr.le
  · rintro _ ⟨t, rfl⟩
    exact ⟨curve_halfPlaneArc_mem_halfPlaneDisc ⟨ha.le, har⟩ hr.le,
      fun h ↦ curve_halfPlaneArc_notMem ⟨ha, ha1⟩ (Finset.mem_coe.1 h)⟩

/-- The arc at the boundary end of the straight arc of the half-plane, from the arc run
backwards to the arc run forwards, that stays at the point `(a, 0)`, with the half disc of
radius `r` for its neighbourhood. -/
noncomputable def halfPlaneTurnArc {a r : ℝ} (ha : 0 < a) (har : a ≤ r) (hr : r < 1) :
    halfPlaneSegRev.TurnArc halfPlaneSeg true false :=
  .mk (halfPlaneDisc r) a a (Path.refl (halfPlaneArc.curve (.inl (0 : Fin 1)) a))
    (isTurnArc_refl_halfPlaneArc ha har hr)

/-- At the boundary end of the straight arc of the half-plane every arc represents the turn of
a constant arc in a smaller half disc: the disc of the arc has the boundary end on its rim, so
that without this point it is still simply connected. -/
theorem mk_eq_halfPlaneTurnArc (T : halfPlaneSegRev.TurnArc halfPlaneSeg true false) {a r : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hr : r < 1) (hsub : halfPlaneDisc r ⊆ T.nhd) (hfst : a ≤ T.fst)
    (hsnd : a ≤ T.snd) :
    (Quot.mk _ T : halfPlaneSegRev.Turn halfPlaneSeg true false) =
      Quot.mk _ (halfPlaneTurnArc ha har hr) := by
  have hp : halfPlaneArc.curve halfPlaneSegRev.comp (halfPlaneSegRev.endpoint true) = pt 0 0 :=
    curve_halfPlaneArc_zero
  obtain ⟨e, he, hrange⟩ := T.isClosedDisc
  have hnhd : range e ∈ 𝓝 (pt 0 0) := by
    rw [hrange, ← hp]
    exact T.mem_nhds
  obtain ⟨z, hz⟩ := mem_of_mem_nhds hnhd
  have hz1 : ‖(z : ℂ)‖ = 1 :=
    norm_eq_one_of_re_eq_zero continuous_halfPlaneCoord continuous_pt_re_im pt_halfPlaneCoord
      (fun w hw ↦ halfPlaneCoord_pt hw w.im) halfPlaneCoord_re_nonneg he
      (by rw [hz, halfPlaneCoord_pt le_rfl]) (by rwa [hz])
  have hfst1 : T.fst ∈ uIcc (1 : ℝ) 0 := T.fst_mem.1
  have hsnd1 : T.snd ∈ uIcc (0 : ℝ) 1 := T.snd_mem.1
  rw [uIcc_of_ge zero_le_one] at hfst1
  rw [uIcc_of_le zero_le_one] at hsnd1
  have hne : ∀ {u : ℝ}, a ≤ u → u ≤ 1 →
      halfPlaneArc.curve (.inl (0 : Fin 1)) u ≠ e z := fun hu hu1 ↦
    hz ▸ curve_halfPlaneArc_ne ⟨ha.trans_le hu, hu1⟩
  have hs : ∀ x, halfPlaneArc.strandPath halfPlaneSegRev.comp T.fst
      (halfPlaneTurnArc ha har hr).fst x ∈ range e \ {e z} := fun x ↦ by
    have hx : T.fst + x * (a - T.fst) ∈ uIcc T.fst a := add_mul_sub_mem_uIcc _ _ x
    rw [uIcc_of_ge hfst] at hx
    refine ⟨hrange ▸ T.tail_fst ⟨_, ?_, rfl⟩, hne hx.1 (hx.2.trans hfst1.2)⟩
    change T.fst + x * (a - T.fst) ∈ uIcc T.fst 0
    rw [uIcc_of_ge hfst1.1]
    exact ⟨ha.le.trans hx.1, hx.2⟩
  have hs' : ∀ x, halfPlaneArc.strandPath halfPlaneSeg.comp (halfPlaneTurnArc ha har hr).snd
      T.snd x ∈ range e \ {e z} := fun x ↦ by
    have hx : a + x * (T.snd - a) ∈ uIcc a T.snd := add_mul_sub_mem_uIcc _ _ x
    rw [uIcc_of_le hsnd] at hx
    refine ⟨hrange ▸ T.tail_snd ⟨_, ?_, rfl⟩, hne hx.1 (hx.2.trans hsnd1.2)⟩
    change a + x * (T.snd - a) ∈ uIcc 0 T.snd
    rw [uIcc_of_le hsnd1.1]
    exact ⟨ha.le.trans hx.1, hx.2⟩
  have hmark : ∀ w ∈ T.nhd, w ∈ (↑halfPlaneMarks : Set (EuclideanHalfSpace 2)) → w = e z :=
    fun w hw hw' ↦ by
      have h1 := T.inter_marks ⟨hw', hw⟩
      rw [mem_singleton_iff, hp] at h1
      rw [h1, hz]
  obtain ⟨F, hF⟩ := exists_homotopy_ne_of_norm_eq_one he hz1 T.arc
    ((halfPlaneArc.strandPath halfPlaneSegRev.comp T.fst (halfPlaneTurnArc ha har hr).fst).trans
      ((halfPlaneTurnArc ha har hr).arc.trans
        (halfPlaneArc.strandPath halfPlaneSeg.comp (halfPlaneTurnArc ha har hr).snd T.snd)))
    (fun t ↦ ⟨hrange ▸ (T.range_arc ⟨t, rfl⟩).1, fun h ↦ (T.range_arc ⟨t, rfl⟩).2
      (by
        rw [mem_singleton_iff.1 h, hz]
        exact Finset.mem_coe.2 (mem_halfPlaneMarks.2 (.inl rfl)))⟩)
    (fun t ↦ by
      rw [Path.trans_apply]
      split_ifs
      · exact hs _
      · rw [Path.trans_apply]
        split_ifs
        · exact ⟨hrange ▸ T.tail_fst ⟨a, by
            change a ∈ uIcc T.fst 0
            rw [uIcc_of_ge hfst1.1]
            exact ⟨ha.le, hfst⟩, rfl⟩, hne le_rfl (hfst.trans hfst1.2)⟩
        · exact hs' _)
  exact Quot.sound ⟨hsub, F, fun x ↦ ⟨hrange ▸ (hF x).1, fun h ↦
    (hF x).2 (hmark _ (hrange ▸ (hF x).1) h)⟩⟩

/-- There is exactly one turn at the boundary end of the straight arc of the half-plane, from
the arc run backwards to the arc run forwards: at a marked point that is not a puncture a turn
is no datum. -/
theorem nonempty_unique_turn_halfPlaneArc :
    Nonempty (Unique (halfPlaneSegRev.Turn halfPlaneSeg true false)) := by
  have hp : halfPlaneArc.curve halfPlaneSegRev.comp (halfPlaneSegRev.endpoint true) = pt 0 0 :=
    curve_halfPlaneArc_zero
  have hpos : ∀ U : halfPlaneSegRev.TurnArc halfPlaneSeg true false, 0 < U.fst ∧ 0 < U.snd :=
    fun U ↦ by
      have h1 : U.fst ∈ uIcc (1 : ℝ) 0 := U.fst_mem.1
      have h2 : U.snd ∈ uIcc (0 : ℝ) 1 := U.snd_mem.1
      rw [uIcc_of_ge zero_le_one] at h1
      rw [uIcc_of_le zero_le_one] at h2
      exact ⟨lt_of_le_of_ne h1.1 (Ne.symm U.fst_mem.2), lt_of_le_of_ne h2.1 (Ne.symm U.snd_mem.2)⟩
  have key : ∀ T T' : halfPlaneSegRev.TurnArc halfPlaneSeg true false,
      (Quot.mk _ T : halfPlaneSegRev.Turn halfPlaneSeg true false) = Quot.mk _ T' := by
    intro T T'
    have hn : (fun w : ℂ ↦ pt w.re w.im) ⁻¹' (T.nhd ∩ T'.nhd) ∈ 𝓝 (0 : ℂ) := by
      refine continuous_pt_re_im.continuousAt.preimage_mem_nhds ?_
      rw [Complex.zero_re, Complex.zero_im, ← hp]
      exact Filter.inter_mem T.mem_nhds T'.mem_nhds
    obtain ⟨r', hr', hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
    have hr : min r' (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hr0 : 0 < min r' (1 / 2) := lt_min hr' (by norm_num)
    have ha : 0 < min (min r' (1 / 2)) (min (min T.fst T.snd) (min T'.fst T'.snd)) :=
      lt_min hr0 (lt_min (lt_min (hpos T).1 (hpos T).2) (lt_min (hpos T').1 (hpos T').2))
    have hsub : halfPlaneDisc (min r' (1 / 2)) ⊆ T.nhd ∩ T'.nhd := fun x hx ↦ by
      have h1 := hball (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
      rwa [mem_preimage, pt_halfPlaneCoord] at h1
    rw [mk_eq_halfPlaneTurnArc T ha (min_le_left _ _) hr (hsub.trans inter_subset_left)
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      mk_eq_halfPlaneTurnArc T' ha (min_le_left _ _) hr (hsub.trans inter_subset_right)
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]
  exact ⟨⟨⟨Quot.mk _ (halfPlaneTurnArc (a := 1 / 4) (r := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num))⟩, fun t ↦ Quot.inductionOn t fun T ↦ key _ _⟩⟩

end Turn

end CurveDiagram
