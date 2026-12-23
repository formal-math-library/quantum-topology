/-
The zones of a pushed pattern as parts of the lifted surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewBottom
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceArcs

/-!
# Zones on the lifted surface

An open zone is a connected bounded part of the lifted surface, open in it, off the boundary and
off all places and links seen on the surface.  Its frontier is in the two rungs, the top, which is
the pushed edge of its two faces or their one point, and the bottom, which lies in the place of
the label or between the places of the two labels; its closure reaches all of these.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.zone_spec`: a zone as a part of the surface.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.zone_notMem`: it is off places and links.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.joinZone_spec`: **the zone of an edge**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.changeZone_spec`: **the zone at a change**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)

include hrim hrv hbd in
/-- **A zone as a part of the surface.** -/
theorem zone_spec {C : P.Corner} {a d : ℝ × ℝ} (h : a.1 ≤ d.1 ∧ a.2 ≤ d.2)
    (hlt : a.1 + a.2 < d.1 + d.2) :
    let U := P.chart C '' quad a d
    IsPreconnected U ∧ U.Nonempty ∧ closure U = P.chart C '' closedQuad a d ∧
      IsCompact (closure U) ∧ closure U ⊆ p ⁻¹' c.C.surface ∧
      (∀ t ∈ U, p t ∉ boundary 3 X) ∧
      ∀ t ∈ U, ∀ᶠ w in 𝓝 t, p w ∈ c.C.surface → w ∈ closure U := by
  intro U
  have hsub : quad a d ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    quad_subset_strip.trans (prod_mono_right Ioo_subset_Icc_self)
  have hQc : IsCompact (closure (quad a d)) := by
    rw [closure_quad h hlt]
    exact isCompact_closedQuad h hlt
  have hclo : closure U = P.chart C '' closedQuad a d := by
    rw [P.base.closure_image_bandChart P.collar C hsub hQc, closure_quad h hlt]
  have hcsub : closedQuad a d ⊆ univ ×ˢ Icc (0 : ℝ) 1 := fun z hz => ⟨trivial, hz.1⟩
  refine ⟨(isPreconnected_quad h hlt).image _
      ((P.base.continuousOn_bandChart P.collar C).mono hsub),
    (quad_nonempty h hlt).image _, hclo, ?_, ?_, ?_, ?_⟩
  · rw [hclo]
    exact (isCompact_closedQuad h hlt).image_of_continuousOn
      ((P.base.continuousOn_bandChart P.collar C).mono hcsub)
  · rw [hclo, ← P.support_base]
    rintro _ ⟨z, hz, rfl⟩
    exact P.base.band_subset_support P.collar (P.base.bandChart_mem_band P.collar C hz.1)
  · rintro _ ⟨z, hz, rfl⟩ hn
    exact hz.1.1.ne' (P.level_eq_zero hrim hrv hbd (Ioo_subset_Icc_self hz.1) hn)
  · rintro _ ⟨z, hz, rfl⟩
    filter_upwards [P.base.eventually_mem_bandChart P.collar P.locallyFinite C
      (isOpen_quad (a := a) (b := d))
      ⟨z, ⟨hz, trivial, Ioo_subset_Ico_self hz.1⟩, rfl⟩] with w hw hwS
    obtain ⟨z', hz', e⟩ := hw (P.support_base.symm ▸ hwS)
    exact subset_closure ⟨z', hz'.1, e⟩

/-- **A zone is off the places and links seen on the surface.** -/
theorem zone_notMem {C : P.Corner} {a d : ℝ × ℝ}
    (hside : ∀ t' x' (n : ℤ), τ.rimTouch S hb hrim hrv hp hbd hX t' x' →
      (P.succ ^ n) C = P.foot (coarse x') →
      ((P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).1 ≤ a.1 ∧
        (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).2 ≤ a.2) ∨
      (d.1 ≤ (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).1 ∧
        d.2 ≤ (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).2))
    {w : W} (hw : w ∈ P.chart C '' quad a d) :
    w ∉ (P.base.shrink P.collar).support ∧ (∀ a', w ∉ P.basePlace a') ∧
      ∀ a' a'', SurfaceAdj (hp := hp) hrim hrv hbd hX a' a'' →
        w ∉ P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a' a'' := by
  obtain ⟨z, hz, rfl⟩ := hw
  have hshrink : P.chart C z ∉ (P.base.shrink P.collar).support :=
    P.base.bandChart_notMem_shrink P.collar ⟨hz.1.1.le, hz.1.2⟩
  have hbdz : p (P.chart C z) ∉ boundary 3 X := fun hn =>
    hz.1.1.ne' (P.level_eq_zero hrim hrv hbd (Ioo_subset_Icc_self hz.1) hn)
  refine ⟨hshrink, fun a' ha' => ?_, fun a' a'' h hl => ?_⟩
  · rcases a' with t | q
    · exact hbdz (c.labelPlace_subset_boundary st hbd t ha')
    · exact hshrink ((ha' : P.chart C z = P.drawing.point q) ▸ P.cell_subset_shrink
        (.inr (Finset.card_singleton q)) (P.point_mem_cell q (Finset.mem_singleton_self q)))
  have rungCase : ∀ t q, SurfaceAdj (hp := hp) hrim hrv hbd hX (.inl t) (.inr q) →
      P.chart C z ∉ P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) (.inl t) (.inr q) := by
    rintro t _ ⟨y, rfl, hy⟩ hl
    rw [P.linkAt_rim] at hl
    exact P.line_notMem_rung hrim hrv hbd hX hside ⟨y, rfl, hy⟩ hz hl
  rcases a' with t | q <;> rcases a'' with t' | q'
  · exact h
  · exact rungCase t q' h hl
  · exact rungCase t' q h (P.linkAt_comm _ _ _ ▸ hl)
  · obtain ⟨hadj, hl⟩ := mem_iUnion.1 hl
    exact hshrink (P.cell_subset_shrink (.inl (pair_mem_cliques hadj)) hl)

/-- **The zone of an edge.** -/
theorem joinZone_spec {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {d : ℤ}
    (hd : (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x)))
    (he : P.height (τ.fineNext S hb x) + d = P.rise x) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let t := τ.fineLabel S hb hrim hrv hp hbd hX x
    let U := P.chart (P.foot (coarse x)) ''
      quad (P.rungEnds lab t x 0) (P.rungEnds lab t (τ.fineNext S hb x) d)
    let L := P.rung lab t x ∪ P.rung lab t (τ.fineNext S hb x) ∪
      P.drawing.cell {(liftedRegion τ S hb).faceBoundary x,
        (liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)}
    closure U \ U ⊆ c.labelPlace st t ∪ L ∧ L ⊆ closure U ∧
      (closure U ∩ c.labelPlace st t).Nonempty := by
  intro lab t U L
  set C := P.foot (coarse x)
  obtain ⟨h₁, h₂⟩ := τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x
  have h0 : (P.succ ^ (0 : ℤ)) C = P.foot (coarse x) := rfl
  have htop : P.height x + ((0 : ℤ) : ℝ) < P.height (τ.fineNext S hb x) + d := by
    rw [he]
    simpa using P.height_lt_rise x
  have hlo := (P.rungEnds_mono hrim hrv hbd hX h₁ h₂ h0 hd htop).1
  have hab : (P.rungEnds lab t x 0).1 ≤ (P.rungEnds lab t (τ.fineNext S hb x) d).1 ∧
      (P.rungEnds lab t x 0).2 ≤ (P.rungEnds lab t (τ.fineNext S hb x) d).2 := ⟨hlo, htop.le⟩
  have hlt : (P.rungEnds lab t x 0).1 + (P.rungEnds lab t x 0).2 <
      (P.rungEnds lab t (τ.fineNext S hb x) d).1 + (P.rungEnds lab t (τ.fineNext S hb x) d).2 :=
    add_lt_add_of_le_of_lt hlo htop
  obtain ⟨-, -, hclo, -⟩ := P.zone_spec hrim hrv hbd (C := C) hab hlt
  refine ⟨?_, ?_, ?_⟩
  · rw [hclo]
    rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
    obtain ⟨hs, hcase⟩ := closedQuad_diff_quad hab hlt ⟨hz, fun hq => hn ⟨z, hq, rfl⟩⟩
    rcases hcase with e | e | ⟨e, hr⟩ | ⟨e, hr⟩
    · refine .inr (.inl (.inl ?_))
      rw [P.rung_eq_image lab t x h0]
      exact ⟨z.2, hs, congrArg (P.chart C) (Prod.ext e.symm rfl)⟩
    · refine .inr (.inl (.inr ?_))
      rw [P.rung_eq_image lab t _ hd]
      exact ⟨z.2, hs, congrArg (P.chart C) (Prod.ext e.symm rfl)⟩
    · left
      rw [show z = (z.1, (0 : ℝ)) from Prod.ext rfl e]
      exact P.join_bottom hrim hrv hbd hX he hd z.1 hr
    · refine .inr (.inr ?_)
      rw [P.cell_faceBoundary]
      refine mem_image_of_mem _ ⟨⟨?_, ?_⟩, e⟩
      · simpa [rungEnds] using hr.1
      · rw [← he]
        simpa [rungEnds] using hr.2
  · rw [hclo]
    refine union_subset (union_subset ?_ ?_) ?_
    · rw [P.rung_eq_image lab t x h0]
      rintro _ ⟨s, hs, rfl⟩
      exact mem_image_of_mem _ ⟨hs, le_rfl, line_le hab hs⟩
    · rw [P.rung_eq_image lab t _ hd]
      rintro _ ⟨s, hs, rfl⟩
      exact mem_image_of_mem _ ⟨hs, line_le hab hs, le_rfl⟩
    · rw [P.cell_faceBoundary]
      rintro _ ⟨⟨r, s⟩, ⟨hr, hs : s = 1⟩, rfl⟩
      subst hs
      refine mem_image_of_mem _ ⟨⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
      · simpa [rungEnds] using hr.1
      · simp only [line_one, rungEnds, he]
        exact hr.2
  · refine ⟨P.bottom C (P.rungEnds lab t x 0).1, ?_, P.join_bottom hrim hrv hbd hX he hd _
      ⟨le_rfl, hlo⟩⟩
    rw [hclo]
    exact mem_image_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, by simp, by simpa using hlo⟩

/-- **The zone at a change.** -/
theorem changeZone_spec {z : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (hne : τ.fineLabel S hb hrim hrv hp hbd hX z ≠
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z)) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let q := τ.fineNext S hb z
    let C := P.foot (coarse q)
    let t := τ.fineLabel S hb hrim hrv hp hbd hX z
    let t' := τ.fineLabel S hb hrim hrv hp hbd hX q
    let U := P.chart C '' quad (P.rungEnds lab t q 0) (P.rungEnds lab t' q 0)
    let L := P.rung lab t q ∪ P.rung lab t' q ∪ P.bottom C '' Icc (-(P.back C : ℝ)) 1
    closure U \ U ⊆ L ∧ L ⊆ closure U ∧
      P.drawing.point ((liftedRegion τ S hb).faceBoundary q) ∈ closure U ∧
      (P.rungEnds lab t q 0).1 = -(P.back C : ℝ) ∧ (P.rungEnds lab t' q 0).1 = 1 := by
  intro lab q C t t' U L
  obtain ⟨hy, -, -, -, he₁, he₂⟩ := P.change_facts hrim hrv hbd hX hne
  have ha : (P.rungEnds lab t q 0).1 = -(P.back C : ℝ) := by
    simp only [rungEnds, Int.cast_zero, add_zero]
    rw [he₁, show C = P.foot (coarse z) from congrArg P.foot hy]
  have hd : (P.rungEnds lab t' q 0).1 = 1 := by
    simp only [rungEnds, Int.cast_zero, add_zero]
    exact he₂
  have hlo := P.changeZone hrim hrv hbd hX hne
  have h0 : (P.succ ^ (0 : ℤ)) C = P.foot (coarse q) := rfl
  have hab : (P.rungEnds lab t q 0).1 ≤ (P.rungEnds lab t' q 0).1 ∧
      (P.rungEnds lab t q 0).2 ≤ (P.rungEnds lab t' q 0).2 := ⟨hlo.le, le_rfl⟩
  have hlt : (P.rungEnds lab t q 0).1 + (P.rungEnds lab t q 0).2 <
      (P.rungEnds lab t' q 0).1 + (P.rungEnds lab t' q 0).2 := add_lt_add_of_lt_of_le hlo le_rfl
  obtain ⟨-, -, hclo, -⟩ := P.zone_spec hrim hrv hbd (C := C) hab hlt
  have hL : L ⊆ closure U := by
    rw [hclo]
    refine union_subset (union_subset ?_ ?_) ?_
    · rw [P.rung_eq_image lab t q h0]
      rintro _ ⟨s, hs, rfl⟩
      exact mem_image_of_mem _ ⟨hs, le_rfl, line_le hab hs⟩
    · rw [P.rung_eq_image lab t' q h0]
      rintro _ ⟨s, hs, rfl⟩
      exact mem_image_of_mem _ ⟨hs, line_le hab hs, le_rfl⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact mem_image_of_mem _
        ⟨⟨le_rfl, zero_le_one⟩, by simpa [ha] using hr.1, by simpa [hd] using hr.2⟩
  refine ⟨?_, hL, hL (.inl (.inl ?_)), ha, hd⟩
  · rw [hclo]
    rintro _ ⟨⟨w, hw, rfl⟩, hn⟩
    obtain ⟨hs, hcase⟩ := closedQuad_diff_quad hab hlt ⟨hw, fun hq => hn ⟨w, hq, rfl⟩⟩
    rcases hcase with e | e | ⟨e, hr⟩ | ⟨e, hr⟩
    · refine .inl (.inl ?_)
      rw [P.rung_eq_image lab t q h0]
      exact ⟨w.2, hs, congrArg (P.chart C) (Prod.ext e.symm rfl)⟩
    · refine .inl (.inr ?_)
      rw [P.rung_eq_image lab t' q h0]
      exact ⟨w.2, hs, congrArg (P.chart C) (Prod.ext e.symm rfl)⟩
    · rw [ha, hd] at hr
      exact .inr ⟨w.1, hr, congrArg (P.chart C) (Prod.ext rfl e.symm : (w.1, (0 : ℝ)) = w)⟩
    · refine .inl (.inl ?_)
      rw [P.rung_eq_image lab t q h0]
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, congrArg (P.chart C) (Prod.ext ?_ e.symm)⟩
      simp only [rungEnds, line_one] at hr ⊢
      exact le_antisymm hr.1 hr.2
  · rw [P.rung_eq]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, P.rungPoint_one lab t q⟩

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
