/-
Smoothings of a picture of crossings with a closed curve.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.BarNatan.DiskCob3.OpenStates
import Canon.Lemmas.Jordan.CellFilling
import Canon.Lemmas.Jordan.CurveInDisc

/-!
# Smoothings of a picture of crossings with one circle

When changing one crossing removes the closed curves of a smoothing of a picture of crossings and
the curves join the same points of the outer circle before and after, then the smoothing consists of
a smoothing without circles, isotopic to the new one, and of one circle that bounds a disc.

## Main definitions

* `BarNatan.ArcPicture.eraseArc`: a picture without one of its closed arcs.

## Main results

* `BarNatan.ArcPicture.exists_addsDisc_state`
-/

open Set Metric CategoryTheory
open Jordan (IsArc IsJordanCurve cell inside outside)

noncomputable section

namespace BarNatan

theorem _root_.Jordan.IsJordanCurve.frontier_cell {J : Set ℂ} (hJ : IsJordanCurve J) :
    frontier (cell J) = J := by
  rw [frontier, hJ.isCompact_cell.isClosed.closure_eq, hJ.interior_cell, cell, union_sdiff_left]
  exact (Jordan.disjoint_inside J).symm.sdiff_eq_left

/-- A smoothing without circles does not meet the disc that a curve off it bounds. -/
theorem DiskCob3.Smoothing.IsCircleFree.disjoint_cell {B : Set ℂ} {S : DiskCob3 B}
    (hS : S.IsCircleFree) {J : Set ℂ} (hJ : cell J ⊆ ball 0 1) (hd : Disjoint S.curve J) :
    Disjoint S.curve (cell J) := by
  obtain ⟨𝒜, -, -, hc, hA⟩ := hS
  rw [hc] at hd ⊢
  refine disjoint_sUnion_left.2 fun A hA' => ?_
  obtain ⟨p, q, hL, hp, -, -⟩ := hA A hA'
  have hp' : p ∉ cell J := fun h1 => by
    have := mem_ball_zero_iff.1 (hJ h1)
    linarith
  refine (Jordan.disjoint_cell_outside J).symm.mono_left
    (Jordan.subset_outside_of_isPreconnected hL.isPreconnected (disjoint_sUnion_left.1 hd A hA')
      hL.left_mem ?_)
  exact (Jordan.mem_inside_or_mem_outside fun h => hp' (Or.inr h)).resolve_left fun h =>
    hp' (Or.inl h)

namespace ArcPicture

section Erase

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k) {J : Set ℂ}

/-- The picture `P` without the closed arc `J`. -/
def eraseArc (hJ : IsJordanCurve J) : ArcPicture ι ks k where
  toHoledDisc := P.toHoledDisc
  angle := P.angle
  angle_mem := P.angle_mem
  angle_outer := P.angle_outer
  angle_hole := P.angle_hole
  arcs := P.arcs \ {J}
  finite_arcs := P.finite_arcs.subset sdiff_subset
  disjoint_arcs := P.disjoint_arcs.subset sdiff_subset
  closed_or_ends A hA := P.closed_or_ends A hA.1
  exists_arc x := by
    obtain ⟨A, hA, hx⟩ := P.exists_arc x
    refine ⟨A, ⟨hA, fun h => ?_⟩, hx⟩
    obtain rfl : A = J := h
    exact (P.disjoint_inner_range _).notMem_of_mem_left (subset_inner_of_isJordanCurve hA hJ hx)
      (P.mark_mem x)

variable {P}

theorem sUnion_arcs_eq_union (hJ : IsJordanCurve J) (h : J ∈ P.arcs) :
    ⋃₀ P.arcs = ⋃₀ (P.eraseArc hJ).arcs ∪ J := by
  refine Subset.antisymm (fun z ⟨A, hA, hz⟩ => ?_)
    (union_subset (sUnion_subset_sUnion sdiff_subset) (subset_sUnion_of_mem h))
  by_cases hAJ : A = J
  exacts [Or.inr (hAJ ▸ hz), Or.inl ⟨A, ⟨hA, hAJ⟩, hz⟩]

theorem disjoint_eraseArc (hJ : IsJordanCurve J) (h : J ∈ P.arcs) :
    Disjoint (⋃₀ (P.eraseArc hJ).arcs) J :=
  disjoint_sUnion_left.2 fun _ hA => P.disjoint_arcs hA.1 h hA.2

theorem subset_ball_of_isJordanCurve (hJ : IsJordanCurve J) (h : J ∈ P.arcs) : J ⊆ ball 0 1 :=
  (subset_inner_of_isJordanCurve h hJ).trans sdiff_subset

theorem IsCollared.eraseArc [IsEmpty ι] (hP : P.IsCollared) (hJ : IsJordanCurve J)
    (h : J ∈ P.arcs) : (P.eraseArc hJ).IsCollared where
  start_none := hP.start_none
  exists_collar := by
    obtain ⟨ε, hε, h1, -⟩ := hP.exists_collar
    obtain ⟨r, hr, hr'⟩ := exists_lt_subset_ball hJ.isCompact.isClosed
      (subset_ball_of_isJordanCurve hJ h)
    refine ⟨min ε (1 - r), lt_min hε (by linarith), fun z hz hz' => ?_, fun i => isEmptyElim i⟩
    have h2 := min_le_left ε (1 - r)
    have h3 := min_le_right ε (1 - r)
    rw [← h1 z (by linarith) hz', sUnion_arcs_eq_union hJ h]
    exact (or_iff_left fun hzJ => by linarith [mem_ball_zero_iff.1 (hr' hzJ)]).symm

end Erase

section NoHoles

variable {k : ℕ} {F : ArcPicture (Fin 0) (fun _ => 4) k} {J : Set ℂ}

/-- Removing the only closed arc of a picture without holes leaves a smoothing without circles. -/
theorem exists_addsDisc {f : PlanarArcCode (Fin 0) (fun _ => 4) k} (hF : F.IsCollared)
    (hf : F.IsRecord f) (hJ : IsJordanCurve J) (h : J ∈ F.arcs)
    (hu : ∀ J' ∈ F.arcs, IsJordanCurve J' → J' = J) {T : DiskCob3 (circlePoints k)}
    (hT : T.curve = ⋃₀ F.arcs) :
    ∃ (f' : PlanarArcCode (Fin 0) (fun _ => 4) k) (S : DiskCob3 (circlePoints k)),
      (F.eraseArc hJ).IsRecord f' ∧ f'.toArcDiagram.loops = 0 ∧
        (∀ q, f'.toArcDiagram.pair (Sum.inl q) = f.toArcDiagram.pair (Sum.inl q)) ∧
          S.curve = ⋃₀ (F.eraseArc hJ).arcs ∧ S.IsCircleFree ∧
            DiskCob3.AddsDisc S T (cell J) := by
  obtain ⟨f', hf'⟩ := (F.eraseArc hJ).exists_isRecord
  have hl : f'.toArcDiagram.loops = 0 := by
    obtain ⟨L, R, h1⟩ := hf'
    by_contra hl
    obtain ⟨h2, h3⟩ := h1.closed_arcs.mapsTo (mem_univ ⟨0, Nat.pos_of_ne_zero hl⟩)
    exact h2.2 (hu _ h2.1 h3)
  have hS : (place (hF.eraseArc hJ h) fun i => i.elim0).curve = ⋃₀ (F.eraseArc hJ).arcs :=
    (congrArg (_ ∪ ·) (iUnion_of_empty _)).trans (union_empty _)
  have hfree := DiskCob3.isCircleFree_of_isRecord hf' hl hS
  refine ⟨f', _, hf', hl, fun q => ?_, hS, hfree, ?_⟩
  · obtain ⟨L, R, h1⟩ := hf
    obtain ⟨L', R', h1'⟩ := hf'
    obtain ⟨A, hA, h2⟩ := h1.pair (Sum.inl q)
    obtain ⟨A', hA', h2'⟩ := h1'.pair (Sum.inl q)
    exact partner_unique hA'.1 hA h2' h2
  · have hJb := subset_ball_of_isJordanCurve hJ h
    have hc : cell J ⊆ ball 0 1 :=
      union_subset (hJ.inside_subset_ball (hJb.trans ball_subset_closedBall)) hJb
    obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_cell_closedBall
    refine ⟨⟨Ψ.symm, ?_⟩, hc, hfree.disjoint_cell hc (hS ▸ disjoint_eraseArc hJ h), ?_⟩
    · rw [← hΨ, ← image_comp, Ψ.symm_comp_self, image_id]
    · rw [hT, hS, hJ.frontier_cell, sUnion_arcs_eq_union hJ h]

/-- A connected part of the arcs of a picture lies on one arc. -/
theorem subset_arc_of_isPreconnected {s A : Set ℂ} (hs : IsPreconnected s) (h : s ⊆ ⋃₀ F.arcs)
    (hA : A ∈ F.arcs) (hsA : (s ∩ A).Nonempty) : s ⊆ A := by
  obtain ⟨z, hz, hzA⟩ := hsA
  have hd : Disjoint A (⋃₀ (F.arcs \ {A})) := disjoint_sUnion_right.2 fun B hB =>
    F.disjoint_arcs hA hB.1 (Ne.symm hB.2)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hs A (⋃₀ (F.arcs \ {A}))
    (isCompact_of_mem_arcs hA).isClosed (isClosed_sUnion (P := F) sdiff_subset) (fun w hw => ?_)
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h' => disjoint_left.1 hd hzA (h' hz)
  obtain ⟨B, hB, hwB⟩ := h hw
  by_cases hBA : B = A
  exacts [Or.inl (hBA ▸ hwB), Or.inr ⟨B, ⟨hB, hBA⟩, hwB⟩]

end NoHoles

section States

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {P : ArcPicture ι (fun _ => 4) k}
  (hP : P.IsCollared) {c : PlanarArcCode ι (fun _ => 4) k} {t t' : ι → Bool} {i : ι}

omit [Fintype ι] [DecidableEq ι] in
/-- Off a crossing the smoothings do not depend on how it is smoothed. -/
theorem curve_state_subset [Finite ι] (h : ∀ j ≠ i, t j = t' j) :
    (state hP t).curve ⊆ (state hP t').curve ∪ closedBall (P.centre i) (P.radius i) := by
  rintro z (hz | hz)
  · exact Or.inl (Or.inl hz)
  · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hz
    by_cases hj : j = i
    · subst hj
      exact Or.inr ((P.coord_mem_closedBall j).2
        (mem_closedBall_zero_iff.1 ((DiskCob3.crossing true (t j)).subset_closedBall hw)))
    · have hw : w ∈ (DiskCob3.crossing true (t j)).curve := hw
      rw [h j hj] at hw
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, w, hw, rfl⟩))

omit [Fintype ι] [DecidableEq ι] in
/-- At a crossing a smoothing consists of two arcs. -/
theorem exists_arcs_at_crossing [Finite ι] (t : ι → Bool) (i : ι) :
    ∃ a b : Set ℂ, a.Nonempty ∧ b.Nonempty ∧ IsPreconnected a ∧ IsPreconnected b ∧
      (state hP t).curve ∩ closedBall (P.centre i) (P.radius i) = a ∪ b := by
  have hq : ∀ q, (DiskCob3.turnedArc q).Nonempty ∧ IsPreconnected (DiskCob3.turnedArc q) :=
    fun q => ⟨⟨_, mem_image_of_mem _ DiskCob3.isArc_rightArc.left_mem⟩,
      DiskCob3.isArc_rightArc.isPreconnected.image _ (by fun_prop)⟩
  have hc : (DiskCob3.crossing true (t i)).curve =
      DiskCob3.turnedArc (!t i).toNat ∪ DiskCob3.turnedArc ((!t i).toNat + 2) := by
    have h1 : {q | q % 2 = (!t i).toNat ∧ q < 4} = {(!t i).toNat, (!t i).toNat + 2} := by
      ext q
      have : (!t i).toNat < 2 := Bool.toNat_lt _
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      omega
    rw [← DiskCob3.sUnion_crossingPicture]
    change ⋃₀ (DiskCob3.turnedArc '' {q | q % 2 = (!t i).toNat ∧ q < 4}) = _
    rw [h1, image_pair, sUnion_pair]
  have hcont := (P.coordHomeomorph i).continuous
  refine ⟨P.coord i '' DiskCob3.turnedArc (!t i).toNat,
    P.coord i '' DiskCob3.turnedArc ((!t i).toNat + 2), (hq _).1.image _, (hq _).1.image _,
    (hq _).2.image _ hcont.continuousOn, (hq _).2.image _ hcont.continuousOn, ?_⟩
  rw [← image_union, ← hc]
  obtain ⟨r, hr, h⟩ := exists_radial fun j => DiskCob3.crossing true (t j)
  have hS := fits_of_radial (fun j => (DiskCob3.crossing true (t j)).subset_closedBall) hr h
  refine Subset.antisymm (fun z ⟨h1, h2⟩ => ?_) ?_
  · obtain ⟨w, rfl⟩ := (P.coordHomeomorph i).surjective z
    exact mem_image_of_mem _ ((coord_mem_actCurve hP hS ((P.coord_mem_closedBall i).1 h2)).1 h1)
  · rintro _ ⟨w, hw, rfl⟩
    have h2 := mem_closedBall_zero_iff.1 ((DiskCob3.crossing true (t i)).subset_closedBall hw)
    exact ⟨(coord_mem_actCurve hP hS h2).2 hw, (P.coord_mem_closedBall i).2 h2⟩

/-- **A smoothing with one circle at a crossing.**  The curves of the smoothing `t` are followed
from hole to hole.  When one of these walks is periodic, all walks end after the crossing `i` is
changed, and the curves join the same points of the outer circle before and after the change, then
the smoothing arises from one without circles by adding the boundary of a disc, which runs through
the crossing, and a homeomorphism carries this smoothing to the one after the change. -/
theorem exists_addsDisc_state (h : P.IsRecord c) (hl : c.toArcDiagram.loops = 0) {m n : ℕ}
    (ho : c.toArcDiagram.IsOpenState (Function.update t i !t i) m)
    (he : ∀ q, (c.toArcDiagram.fillStep (some ∘ t))^[m] (c.toArcDiagram.pair (Sum.inl q)) =
      (c.toArcDiagram.fillStep (some ∘ Function.update t i !t i))^[m]
        (c.toArcDiagram.pair (Sum.inl q)))
    {y : Σ _ : ι, Fin 4} (hn : (c.toArcDiagram.fillStep (some ∘ t))^[n + 1] (Sum.inr y) =
      Sum.inr y) :
    ∃ S D g, DiskCob3.AddsDisc S (state hP t) D ∧ S.IsCircleFree ∧
      DiskCob3.Carries g S (state hP (Function.update t i !t i)) ∧
        (frontier D ∩ closedBall (P.centre i) (P.radius i)).Nonempty ∧
          (S.curve ∩ closedBall (P.centre i) (P.radius i)).Nonempty := by
  obtain ⟨F, f, hFc, hf, hF, -, hl1, hp⟩ := exists_picture_state hP h hl t
  obtain ⟨F', f', hFc', hf', hF', hl', -, hp'⟩ :=
    exists_picture_state hP h hl (Function.update t i !t i)
  have hfree := isCircleFree_state hP h hl ho
  have ht : ∀ j ≠ i, t j = Function.update t i (!t i) j := fun j hj =>
    (Function.update_of_ne hj _ _).symm
  have hsub := curve_state_subset hP ht
  have hsub' := curve_state_subset hP fun j hj => (ht j hj).symm
  set H := closedBall (P.centre i) (P.radius i) with hH
  have hHb : H ⊆ ball 0 1 := P.closedBall_subset i
  -- every closed curve runs through the crossing
  have h1 : ∀ J ∈ F.arcs, IsJordanCurve J → (J ∩ H).Nonempty := by
    intro J hJ hJc
    by_contra hJH
    have hd : Disjoint J H := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hJH)
    have h2 := hfree.disjoint_of_subset_union (K := J) (K' := ⋃₀ (F.eraseArc hJc).arcs ∪ H)
      hJc.isCompact.isClosed ((isClosed_sUnion (P := F) sdiff_subset).union isClosed_closedBall)
      (disjoint_union_right.2 ⟨(disjoint_eraseArc hJc hJ).symm, hd⟩) (fun z hz => ?_)
      (subset_ball_of_isJordanCurve hJc hJ)
    · obtain ⟨z, hz⟩ := hJc.nonempty
      refine disjoint_left.1 h2 ((hsub ?_).resolve_right (disjoint_left.1 hd hz)) hz
      rw [hF]
      exact ⟨J, hJ, hz⟩
    · have h3 := hsub' hz
      rw [hF, sUnion_arcs_eq_union hJc hJ] at h3
      rcases h3 with (h3 | h3) | h3
      exacts [Or.inr (Or.inl h3), Or.inl h3, Or.inr (Or.inr h3)]
  -- and so does a curve with ends
  obtain ⟨A, hA, hAc, hAH⟩ : ∃ A ∈ F.arcs, ¬IsJordanCurve A ∧ (A ∩ H).Nonempty := by
    by_contra hno
    push Not at hno
    have h2 := hfree.disjoint_of_subset_union (K := ⋃₀ {A ∈ F.arcs | IsJordanCurve A} ∪ H)
      (K' := ⋃₀ {A ∈ F.arcs | ¬IsJordanCurve A})
      ((isClosed_sUnion (P := F) (sep_subset _ _)).union isClosed_closedBall)
      (isClosed_sUnion (P := F) (sep_subset _ _)) ?_ (fun z hz => ?_) ?_
    · obtain ⟨a, b, ⟨z, hz⟩, -, -, -, hab⟩ :=
        exists_arcs_at_crossing hP (Function.update t i !t i) i
      have hz' := hab.ge (Or.inl hz)
      exact disjoint_left.1 h2 hz'.1 (Or.inr hz'.2)
    · refine disjoint_union_left.2 ⟨?_, disjoint_sUnion_right.2 fun A hA => ?_⟩
      · exact disjoint_sUnion_left.2 fun J hJ => disjoint_sUnion_right.2 fun A hA =>
          F.disjoint_arcs hJ.1 hA.1 fun h => hA.2 (h ▸ hJ.2)
      · exact (disjoint_iff_inter_eq_empty.2 (hno A hA.1 hA.2)).symm
    · have h3 := hsub' hz
      rw [hF] at h3
      rcases h3 with ⟨A, hA, hzA⟩ | h3
      · by_cases hAc : IsJordanCurve A
        exacts [Or.inl (Or.inl ⟨A, ⟨hA, hAc⟩, hzA⟩), Or.inr ⟨A, ⟨hA, hAc⟩, hzA⟩]
      · exact Or.inl (Or.inr h3)
    · exact union_subset (sUnion_subset fun J hJ => subset_ball_of_isJordanCurve hJ.2 hJ.1) hHb
  -- there is only one closed curve
  obtain ⟨J, hJ, hJc⟩ : ∃ J ∈ F.arcs, IsJordanCurve J := by
    obtain ⟨L, R, hLR⟩ := hf
    obtain ⟨h2, h3⟩ := hLR.closed_arcs.mapsTo (mem_univ ⟨0, Nat.pos_of_ne_zero (hl1 y n hn)⟩)
    exact ⟨_, h2, h3⟩
  have hu : ∀ J' ∈ F.arcs, IsJordanCurve J' → J' = J := by
    obtain ⟨a, b, ⟨z, hz⟩, ⟨w, hw⟩, ha, hb, hab⟩ := exists_arcs_at_crossing hP t i
    have h2 : a ∪ b ⊆ ⋃₀ F.arcs := hab ▸ hF ▸ inter_subset_left
    obtain ⟨A₁, hA₁, hz₁⟩ := h2 (Or.inl hz)
    obtain ⟨A₂, hA₂, hw₂⟩ := h2 (Or.inr hw)
    have ha' := subset_arc_of_isPreconnected ha (subset_union_left.trans h2) hA₁ ⟨z, hz, hz₁⟩
    have hb' := subset_arc_of_isPreconnected hb (subset_union_right.trans h2) hA₂ ⟨w, hw, hw₂⟩
    have h3 : ∀ B ∈ F.arcs, (B ∩ H).Nonempty → B = A₁ ∨ B = A₂ := by
      rintro B hB ⟨v, hv, hvH⟩
      rcases hab.le ⟨hF ▸ ⟨B, hB, hv⟩, hvH⟩ with h4 | h4
      exacts [Or.inl (F.disjoint_arcs.elim_set hB hA₁ v hv (ha' h4)),
        Or.inr (F.disjoint_arcs.elim_set hB hA₂ v hv (hb' h4))]
    intro J' hJ' hJc'
    have h4 : ∀ B, IsJordanCurve B → B ≠ A := fun B hB h => hAc (h ▸ hB)
    rcases h3 A hA hAH with rfl | rfl
    · exact ((h3 J' hJ' (h1 J' hJ' hJc')).resolve_left (h4 _ hJc')).trans
        ((h3 J hJ (h1 J hJ hJc)).resolve_left (h4 _ hJc)).symm
    · exact ((h3 J' hJ' (h1 J' hJ' hJc')).resolve_right (h4 _ hJc')).trans
        ((h3 J hJ (h1 J hJ hJc)).resolve_right (h4 _ hJc)).symm
  obtain ⟨f'', S, hf'', hl'', hp'', hS, hSfree, hD⟩ := exists_addsDisc hFc hf hJc hJ hu hF
  obtain ⟨g, hg⟩ := exists_carries_of_pair_eq (hFc.eraseArc hJc hJ) hFc' hf'' hf' hl'' (hl' m ho)
    fun q => by
      obtain ⟨q', hq'⟩ := Sum.isLeft_iff.1 (ho (c.toArcDiagram.pair (Sum.inl q)))
      rw [hp'', hp m q q' ((he q).trans hq'), hp' m q q' hq']
  refine ⟨S, _, g, hD, hSfree, ⟨hg.isInner, by rw [hS, hF', hg.arcs]⟩, ?_, ?_⟩
  · rw [hJc.frontier_cell]
    exact h1 J hJ hJc
  · obtain ⟨z, hz, hz'⟩ := hAH
    refine ⟨z, ?_, hz'⟩
    rw [hS]
    exact ⟨A, ⟨hA, fun h => hAc (h ▸ hJc)⟩, hz⟩

end States

end ArcPicture

end BarNatan
