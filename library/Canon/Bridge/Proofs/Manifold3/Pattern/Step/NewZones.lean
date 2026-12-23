/-
The zones between the rungs of a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceRungs
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedBand
import Canon.Lemmas.Combinatorics.FinePattern.Band.Quad

/-!
# Zones

Two consecutive faces of the rim have a label in common, the one of the edge between them, and the
two rungs from it bound a zone; at a change of label the two rungs at one face bound one.  Every
other rung is weakly to one side of both rungs of a zone, so a zone is off all of them, and every
point of the band strictly between bottom and top is on a rung or in a zone.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.rungEnds`: the ends of a rung in a shifted square.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_joinZone`,
  `Manifold3.Pattern.Cut.Triangulation.Pushed.changeZone`: **the two kinds of zones**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.line_notMem_rung`: a zone is off the rungs.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_rung_or_zone`: **they cover**.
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

namespace Cut.Triangulation

section

variable (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} (hb : IsBoundary (smallFaces τ.K) b next)

/-- The successor of the positions of the fine pattern. -/
abbrev fineNext : Equiv.Perm ((liftedRegion τ S hb).fineRegion.Pos × Bool) :=
  doublePerm (liftedRegion τ S hb).fineRegion.next

variable [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hp : Canon.IsUniversalCover p) (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)

/-- The label of an edge of the fine rim. -/
abbrev fineLabel (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) : F ⊕ NewSideLine c p :=
  (liftedRegion τ S hb).faceLabel (τ.rimLabel S hb hrim hrv hp hbd hX) x

/-- An edge of the fine rim touches its label at both ends. -/
theorem rimTouch_fineLabel (z : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    τ.rimTouch S hb hrim hrv hp hbd hX (τ.fineLabel S hb hrim hrv hp hbd hX z) z ∧
      τ.rimTouch S hb hrim hrv hp hbd hX (τ.fineLabel S hb hrim hrv hp hbd hX z)
        (τ.fineNext S hb z) := by
  refine ⟨?_, (touches_apply_iff (fineBoundary_injective _)).2 (.inl rfl)⟩
  obtain ⟨x, rfl⟩ := (τ.fineNext S hb).surjective z
  exact (touches_apply_iff (fineBoundary_injective _)).2 (.inr rfl)

/-- The label of an edge is that of its coarse edge before the middle, the next one after. -/
theorem fineLabel_cases (z : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    (τ.fineLabel S hb hrim hrv hp hbd hX z = τ.rimLabel S hb hrim hrv hp hbd hX z.1.1.1 ∧
        Pushed.subTime z 0 < 1 / 2 ∧ Pushed.subTime z 1 ≤ 1 / 2) ∨
      (τ.fineLabel S hb hrim hrv hp hbd hX z =
          τ.rimLabel S hb hrim hrv hp hbd hX (liftNext hb S.isCocycle z.1.1.1) ∧
        1 / 2 ≤ Pushed.subTime z 0 ∧ 1 / 2 < Pushed.subTime z 1) := by
  obtain ⟨⟨⟨y, _ | _⟩, _ | _⟩, _ | _⟩ := z <;>
    first
      | exact .inl ⟨rfl, by norm_num [Pushed.subTime], by norm_num [Pushed.subTime]⟩
      | exact .inr ⟨rfl, by norm_num [Pushed.subTime], by norm_num [Pushed.subTime]⟩

end

namespace Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W]

/-- The ends of a rung, read in a square some squares back. -/
def rungEnds (lab : G × Pos → F ⊕ NewSideLine c p) (t : F ⊕ NewSideLine c p)
    (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) (n : ℤ) : ℝ × ℝ :=
  (P.lowEnd lab t x + n, P.height x + n)

/-- **A rung in a shifted square.** -/
theorem rung_eq_image (lab : G × Pos → F ⊕ NewSideLine c p) (t : F ⊕ NewSideLine c p)
    (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) {C : P.Corner} {n : ℤ}
    (hn : (P.succ ^ n) C = P.foot (coarse x)) :
    P.rung lab t x =
      (fun s => P.chart C (line (P.rungEnds lab t x n) s, s)) '' Icc (0 : ℝ) 1 := by
  rw [rung, image_image]
  refine image_congr fun s _ => ?_
  simp only [← hn, chart, Drawing.bandChart_shift, rungEnds, line]
  congr 2
  ring

/-- The square of the next face. -/
theorem exists_shift (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    ∃ d : ℤ, (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x)) ∧
      P.height (τ.fineNext S hb x) + d = P.rise x ∧ (d = 0 ∨ d = 1 ∧ P.rise x = 1) := by
  rcases (P.height_next x).2 with ⟨e, e'⟩ | ⟨e, e', e''⟩
  · exact ⟨0, by simpa using e.symm, by simpa using e', .inl rfl⟩
  · refine ⟨1, by simpa using e'.symm, ?_, .inr ⟨rfl, e⟩⟩
    rw [e'', e]
    simp

/-- **No face is strictly between two consecutive ones.** -/
theorem height_le_or_rise_le {x x' : (liftedRegion τ S hb).fineRegion.Pos × Bool} {C : P.Corner}
    {a n : ℤ} (ha : (P.succ ^ a) C = P.foot (coarse x)) (hn : (P.succ ^ n) C = P.foot (coarse x')) :
    P.height x' + n ≤ P.height x + a ∨ P.rise x + a ≤ P.height x' + n := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  set r := P.height x' + n - a
  have hr : r ∈ Ioo (P.height x) (P.rise x) := ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hI : Icc (P.height x) (P.rise x) ⊆ Icc (P.time (coarse x)) (P.stop (coarse x)) :=
    Icc_subset_Icc (P.height_mem x).1 (P.rise_le_stop x)
  have hpt : P.drawing.point ((liftedRegion τ S hb).faceBoundary x') =
      P.chart (P.foot (coarse x)) (r, 1) := by
    rw [P.point_faceBoundary, ← hn, ← ha]
    simp only [chart, Drawing.bandChart_shift]
    congr 2
    simp only [r]
    ring
  have hv : P.drawing.point ((liftedRegion τ S hb).faceBoundary x') ∈
      P.drawing.openCell {(liftedRegion τ S hb).faceBoundary x'} :=
    ⟨_, ⟨single_mem_weights (Finset.mem_singleton_self _), fun v hv => by
      simp [Finset.mem_singleton.1 hv]⟩, rfl⟩
  have hcell : P.drawing.point ((liftedRegion τ S hb).faceBoundary x') ∈ P.drawing.cell
      {(liftedRegion τ S hb).faceBoundary x,
        (liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)} := by
    rw [P.cell_faceBoundary, hpt]
    exact mem_image_of_mem _ ⟨Ioo_subset_Icc_self hr, rfl⟩
  have hmem := P.drawing.subset_of_openCell_inter_cell (.inr (Finset.card_singleton _))
    (.inl ((liftedRegion τ S hb).subdivide.subdivide.subdivide.isBoundary.edge_mem x)) hv hcell
    (Finset.mem_singleton_self _)
  replace hmem : (liftedRegion τ S hb).faceBoundary x' = (liftedRegion τ S hb).faceBoundary x ∨
      (liftedRegion τ S hb).faceBoundary x' =
        (liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x) :=
    (Finset.mem_insert.1 hmem).imp id Finset.mem_singleton.1
  have key : ∀ r' ∈ ({P.height x, P.rise x} : Set ℝ),
      P.chart (P.foot (coarse x)) (r, 1) ≠ P.chart (P.foot (coarse x)) (r', 1) := by
    intro r' hr' h
    have hr'I : r' ∈ Icc (P.height x) (P.rise x) := by
      rcases hr' with rfl | rfl
      exacts [left_mem_Icc.2 (P.height_lt_rise x).le, right_mem_Icc.2 (P.height_lt_rise x).le]
    have := P.injOn_chart (coarse x) ⟨zero_le_one, le_rfl⟩ (hI (Ioo_subset_Icc_self hr))
      (hI hr'I) h
    rcases hr' with rfl | rfl
    exacts [hr.1.ne' this, hr.2.ne this]
  rcases hmem with e | e
  · exact key _ (.inl rfl) (hpt.symm.trans (e ▸ P.point_faceBoundary x))
  · exact key _ (.inr rfl) (hpt.symm.trans (e ▸ P.point_faceBoundary_next x))

variable [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)

/-- The lower end of the label of the edge from a face is the last there. -/
theorem lowEnd_le_fineLabel {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) :
    P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t x ≤
      P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) (τ.fineLabel S hb hrim hrv hp hbd hX x) x := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  rcases P.lowEnd_cases hrim hrv hbd hX (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x).1 with
    ⟨e, -⟩ | ⟨-, -, e, -, -⟩
  · suffices t = τ.fineLabel S hb hrim hrv hp hbd hX x by rw [this]
    rcases rimTouch_cases (hp := hp) hrim hrv hbd hX h with ⟨ht, -⟩ | ⟨ht, hh⟩
    · exact ht.trans e
    · rcases τ.fineLabel_cases S hb hrim hrv hp hbd hX x with ⟨-, hx, -⟩ | ⟨hx, -, -⟩
      · linarith
      · exact ht.trans hx.symm
  · rw [e]
    obtain ⟨l, hl, e'⟩ := P.lowEnd_eq_intCast hrim hrv hbd hX h
    rw [e']
    exact_mod_cast hl

/-- The lower end of the label of the edge to a face is the first there. -/
theorem fineLabel_le_lowEnd {t : F ⊕ NewSideLine c p}
    {z : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t (τ.fineNext S hb z)) :
    P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) (τ.fineLabel S hb hrim hrv hp hbd hX z)
        (τ.fineNext S hb z) ≤
      P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t (τ.fineNext S hb z) := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  rcases P.lowEnd_cases hrim hrv hbd hX (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX z).2 with
    ⟨-, e⟩ | ⟨hne, -, -, -, hhalf⟩
  · rw [e]
    rcases P.lowEnd_cases hrim hrv hbd hX h with ⟨-, e'⟩ | ⟨-, -, e', -, -⟩ <;> rw [e']
    linarith [Nat.cast_nonneg (α := ℝ) (P.back (P.foot (coarse (τ.fineNext S hb z))))]
  · suffices t = τ.fineLabel S hb hrim hrv hp hbd hX z by rw [this]
    rcases subTime_next z with ⟨ey, -⟩ | ⟨-, -, -, e₀⟩
    swap
    · rw [e₀] at hhalf
      linarith
    rcases τ.fineLabel_cases S hb hrim hrv hp hbd hX z with ⟨hz, -, -⟩ | ⟨hz, -, hz'⟩
    · exact absurd ((congrArg lab ey).trans hz.symm) hne
    · rcases (touches_apply_iff (fineBoundary_injective _)).1 h with e | e
      · exact e
      rcases τ.fineLabel_cases S hb hrim hrv hp hbd hX (τ.fineNext S hb z) with
        ⟨-, hN, -⟩ | ⟨hN, -, -⟩
      · linarith
      · exact e.trans (hN.trans ((congrArg (fun y => lab (liftNext hb S.isCocycle y)) ey).trans
          hz.symm))

/-- **At a change of label** the two rungs at the face come from the last mark and the next
corner. -/
theorem change_facts {z : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (hne : τ.fineLabel S hb hrim hrv hp hbd hX z ≠
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z)) :
    coarse (τ.fineNext S hb z) = coarse z ∧
      τ.rimLabel S hb hrim hrv hp hbd hX (coarse z) = τ.fineLabel S hb hrim hrv hp hbd hX z ∧
      τ.rimLabel S hb hrim hrv hp hbd hX (liftNext hb S.isCocycle (coarse z)) =
        τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z) ∧
      P.stop (coarse z) = 1 ∧
      P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) (τ.fineLabel S hb hrim hrv hp hbd hX z)
        (τ.fineNext S hb z) = -(P.back (P.foot (coarse z)) : ℝ) ∧
      P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX)
        (τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z)) (τ.fineNext S hb z) = 1 := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  rcases subTime_next z with ⟨ey, et⟩ | ⟨ey, -, e₁, e₀⟩
  · rcases τ.fineLabel_cases S hb hrim hrv hp hbd hX z with ⟨hz, -, hz'⟩ | ⟨hz, -, hz'⟩ <;>
      rcases τ.fineLabel_cases S hb hrim hrv hp hbd hX (τ.fineNext S hb z) with
        ⟨hN, hN', -⟩ | ⟨hN, hN', -⟩
    · exact absurd (hz.trans (hN.trans (congrArg lab ey)).symm) hne
    · have h₂ : lab (liftNext hb S.isCocycle (coarse z)) =
          τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z) :=
        ((congrArg (fun y => lab (liftNext hb S.isCocycle y)) ey).symm).trans hN.symm
      refine ⟨ey, hz.symm, h₂, (P.label_change hrim hrv hbd hX
        (y := coarse z) (fun e => hne (hz.trans (e.trans h₂)))).1, ?_, ?_⟩
      · rw [lowEnd, if_pos ((congrArg lab ey).trans hz.symm), ey]
      · rw [lowEnd, if_neg fun e => hne (hz.trans (((congrArg lab ey).symm.trans e)))]
    · linarith
    · exact absurd (hz.trans (hN.trans
        (congrArg (fun y => lab (liftNext hb S.isCocycle y)) ey)).symm) hne
  · rcases τ.fineLabel_cases S hb hrim hrv hp hbd hX z with ⟨-, -, hz'⟩ | ⟨hz, -, -⟩
    · linarith
    rcases τ.fineLabel_cases S hb hrim hrv hp hbd hX (τ.fineNext S hb z) with ⟨hN, -, -⟩ | ⟨-, hN, -⟩
    · exact absurd (hz.trans (hN.trans (congrArg lab ey)).symm) hne
    · linarith

/-- The order of rungs, read in one square. -/
theorem rungEnds_mono {t t' : F ⊕ NewSideLine c p}
    {x x' : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) (h' : τ.rimTouch S hb hrim hrv hp hbd hX t' x')
    {C : P.Corner} {a n : ℤ} (ha : (P.succ ^ a) C = P.foot (coarse x))
    (hn : (P.succ ^ n) C = P.foot (coarse x')) (hlt : P.height x + a < P.height x' + n) :
    (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t x a).1 ≤
        (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).1 ∧
      (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t x a).2 ≤
        (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).2 := by
  refine ⟨?_, hlt.le⟩
  have h := P.lowEnd_mono hrim hrv hbd hX h h' (n := n - a)
    (by rw [← ha, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hn])
    (by push_cast; linarith)
  push_cast at h
  simp only [rungEnds]
  linarith

/-- **Every rung is weakly to one side of the zone of an edge.** -/
theorem joinZone_side {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {d : ℤ}
    (hd : (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x)))
    (he : P.height (τ.fineNext S hb x) + d = P.rise x) {t' : F ⊕ NewSideLine c p}
    {x' : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h' : τ.rimTouch S hb hrim hrv hp hbd hX t' x') {n : ℤ}
    (hn : (P.succ ^ n) (P.foot (coarse x)) = P.foot (coarse x')) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let t := τ.fineLabel S hb hrim hrv hp hbd hX x
    ((P.rungEnds lab t' x' n).1 ≤ (P.rungEnds lab t x 0).1 ∧
        (P.rungEnds lab t' x' n).2 ≤ (P.rungEnds lab t x 0).2) ∨
      ((P.rungEnds lab t (τ.fineNext S hb x) d).1 ≤ (P.rungEnds lab t' x' n).1 ∧
        (P.rungEnds lab t (τ.fineNext S hb x) d).2 ≤ (P.rungEnds lab t' x' n).2) := by
  intro lab t
  obtain ⟨h₁, h₂⟩ := τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x
  have h0 : (P.succ ^ (0 : ℤ)) (P.foot (coarse x)) = P.foot (coarse x) := rfl
  rcases P.height_le_or_rise_le h0 hn with hle | hle
  · left
    rcases hle.lt_or_eq with hlt | heq
    · exact P.rungEnds_mono hrim hrv hbd hX h' h₁ hn h0 hlt
    · push_cast at heq
      obtain ⟨rfl, rfl⟩ := P.eq_of_height_eq hn (show P.height x = P.height x' + n by linarith)
      exact ⟨add_le_add_left (P.lowEnd_le_fineLabel hrim hrv hbd hX h') _ |>.trans_eq rfl, le_rfl⟩
  · right
    have hle' : P.height (τ.fineNext S hb x) + d ≤ P.height x' + n := by
      push_cast at hle
      linarith
    rcases hle'.lt_or_eq with hlt | heq
    · exact P.rungEnds_mono hrim hrv hbd hX h₂ h' hd hn hlt
    · obtain ⟨rfl, hnd⟩ := P.eq_of_height_eq (x := τ.fineNext S hb x) (x' := x') (n := n - d)
        (by rw [← hd, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hn])
        (by push_cast; linarith)
      obtain rfl : n = d := by omega
      exact ⟨by
        simp only [rungEnds]
        linarith [P.fineLabel_le_lowEnd hrim hrv hbd hX h'], le_rfl⟩

/-- **The zone of an edge.** -/
theorem exists_joinZone (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    ∃ d : ℤ, (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x)) ∧
      P.height (τ.fineNext S hb x) + d = P.rise x ∧ (d = 0 ∨ d = 1 ∧ P.rise x = 1) ∧
      (let lab := τ.rimLabel S hb hrim hrv hp hbd hX
       let t := τ.fineLabel S hb hrim hrv hp hbd hX x
       (P.rungEnds lab t x 0).1 ≤ (P.rungEnds lab t (τ.fineNext S hb x) d).1 ∧
         (P.rungEnds lab t x 0).2 < (P.rungEnds lab t (τ.fineNext S hb x) d).2) := by
  obtain ⟨d, hd, he, hcase⟩ := P.exists_shift x
  obtain ⟨h₁, h₂⟩ := τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x
  have hlt : P.height x + ((0 : ℤ) : ℝ) < P.height (τ.fineNext S hb x) + d := by
    rw [he]
    simpa using P.height_lt_rise x
  exact ⟨d, hd, he, hcase,
    (P.rungEnds_mono hrim hrv hbd hX h₁ h₂ (C := P.foot (coarse x)) (a := 0) rfl hd hlt).1, hlt⟩

/-- **Every rung is weakly to one side of the zone at a change.** -/
theorem changeZone_side {z : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    {t' : F ⊕ NewSideLine c p} {x' : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h' : τ.rimTouch S hb hrim hrv hp hbd hX t' x') {n : ℤ}
    (hn : (P.succ ^ n) (P.foot (coarse (τ.fineNext S hb z))) = P.foot (coarse x')) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let q := τ.fineNext S hb z
    let a := P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX z) q 0
    let b := P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX q) q 0
    ((P.rungEnds lab t' x' n).1 ≤ a.1 ∧ (P.rungEnds lab t' x' n).2 ≤ a.2) ∨
      (b.1 ≤ (P.rungEnds lab t' x' n).1 ∧ b.2 ≤ (P.rungEnds lab t' x' n).2) := by
  intro lab q a b
  have h₁ := (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX z).2
  have h₂ := (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX q).1
  rcases lt_trichotomy (P.height x' + n) (P.height q + ((0 : ℤ) : ℝ)) with hlt | heq | hlt
  · exact .inl (P.rungEnds_mono hrim hrv hbd hX h' h₁ hn rfl hlt)
  · push_cast at heq
    obtain ⟨rfl, rfl⟩ := P.eq_of_height_eq hn (show P.height q = P.height x' + n by linarith)
    rcases (touches_apply_iff (fineBoundary_injective _)).1 h' with rfl | rfl
    · exact .inl ⟨le_rfl, le_rfl⟩
    · exact .inr ⟨le_rfl, le_rfl⟩
  · exact .inr (P.rungEnds_mono hrim hrv hbd hX h₂ h' rfl hn hlt)

/-- **The zone at a change.** -/
theorem changeZone {z : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (hne : τ.fineLabel S hb hrim hrv hp hbd hX z ≠
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z)) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let q := τ.fineNext S hb z
    (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX z) q 0).1 <
      (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX q) q 0).1 := by
  obtain ⟨-, -, -, -, e₁, e₂⟩ := P.change_facts hrim hrv hbd hX hne
  simp only [rungEnds, e₁, e₂]
  linarith [Nat.cast_nonneg (α := ℝ) (P.back (P.foot (coarse z)))]

/-- **What is strictly between two rungs that all rungs avoid is on none.** -/
theorem line_notMem_rung {C : P.Corner} {a b : ℝ × ℝ}
    (hside : ∀ t' x' (n : ℤ), τ.rimTouch S hb hrim hrv hp hbd hX t' x' →
      (P.succ ^ n) C = P.foot (coarse x') →
      ((P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).1 ≤ a.1 ∧
        (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).2 ≤ a.2) ∨
      (b.1 ≤ (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).1 ∧
        b.2 ≤ (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' n).2))
    {t' : F ⊕ NewSideLine c p} {x' : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h' : τ.rimTouch S hb hrim hrv hp hbd hX t' x') {q : ℝ × ℝ} (hq : q ∈ quad a b) :
    P.chart C q ∉ P.rung (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' := by
  rw [P.rung_eq_image _ t' x' (C := P.foot (coarse x')) (n := 0) rfl]
  rintro ⟨s, hs, he⟩
  obtain ⟨n, hn, h₁, h₂⟩ := (P.base.bandChart_eq_iff P.collar
    (z := q) (z' := (line (P.rungEnds (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' 0) s, s))
    (Ioo_subset_Icc_self hq.1) hs).1 he.symm
  refine line_ne_of_mem_quad (hside t' x' n h' hn) hq ?_
  dsimp only at h₁ h₂
  rw [h₁, h₂, rungEnds, rungEnds, ← line_add]
  simp only [line]
  ring_nf

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- A square some squares away has a face at its start, and bounded rungs from it. -/
theorem exists_face_at (C : P.Corner) (M : ℤ) :
    ∃ z : (liftedRegion τ S hb).fineRegion.Pos × Bool,
      (P.succ ^ M) C = P.foot (coarse (τ.fineNext S hb z)) ∧
        P.height (τ.fineNext S hb z) = 0 := by
  obtain ⟨y, hy, hy0⟩ := P.exists_seat ((P.succ ^ M) C)
  obtain ⟨z, hz⟩ := (τ.fineNext S hb).surjective (((y, false), false), false)
  refine ⟨z, by rw [hz]; exact hy.symm, ?_⟩
  rw [hz, P.height_eq]
  refine (congrArg (P.rimTime y) ?_).trans ((P.rimTime_zero y).trans hy0)
  norm_num [subTime]

/-- The faces whose tops are in a bounded part of a line are finitely many. -/
theorem finite_faces (C : P.Corner) (m M : ℤ) :
    {i : ((liftedRegion τ S hb).fineRegion.Pos × Bool) × ℤ |
      (P.succ ^ i.2) C = P.foot (coarse i.1) ∧ P.height i.1 + i.2 ∈ Icc (m : ℝ) M}.Finite := by
  refine ((finite_Icc (m - 1) M).biUnion fun n _ => (((P.finite_seats ((P.succ ^ n) C)).prod
    (finite_univ (α := Bool))).prod (finite_univ (α := Bool))).prod (finite_univ (α := Bool))
      |>.prod (finite_singleton n)).subset ?_
  rintro ⟨⟨⟨⟨y, i⟩, j⟩, k⟩, n⟩ ⟨hf, h₁, h₂⟩
  have hh := P.height_mem (((y, i), j), k)
  have h0 := (P.time_mem y).1.trans hh.1
  have h1 : P.height (((y, i), j), k) < 1 := (P.height_lt_stop _).trans_le (P.stop_le_one _)
  change (m : ℝ) ≤ P.height (((y, i), j), k) + (n : ℝ) at h₁
  change P.height (((y, i), j), k) + (n : ℝ) ≤ M at h₂
  refine mem_iUnion₂.2 ⟨n, ⟨?_, ?_⟩, ⟨⟨⟨hf.symm, trivial⟩, trivial⟩, trivial⟩, rfl⟩
  · have : ((m - 1 : ℤ) : ℝ) < n := by push_cast; linarith
    exact (Int.cast_lt.1 this).le
  · have : (n : ℝ) ≤ M := by linarith
    exact_mod_cast this

/-- **Every point strictly between bottom and top is on a rung or in a zone.** -/
theorem exists_rung_or_zone (C : P.Corner) {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (0 : ℝ) 1) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    (∃ t x, τ.rimTouch S hb hrim hrv hp hbd hX t x ∧ P.chart C q ∈ P.rung lab t x) ∨
      (∃ x, ∃ d : ℤ, (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x)) ∧
        P.height (τ.fineNext S hb x) + d = P.rise x ∧
        P.chart C q ∈ P.chart (P.foot (coarse x)) '' quad
          (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX x) x 0)
          (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX x) (τ.fineNext S hb x) d)) ∨
      ∃ z, τ.fineLabel S hb hrim hrv hp hbd hX z ≠
          τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z) ∧
        P.chart C q ∈ P.chart (P.foot (coarse (τ.fineNext S hb z))) '' quad
          (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX z) (τ.fineNext S hb z) 0)
          (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb z))
            (τ.fineNext S hb z) 0) := by
  intro lab
  obtain ⟨r, s⟩ := q
  simp only at hq
  -- the first rung at a face
  set first : ((liftedRegion τ S hb).fineRegion.Pos × Bool) → ℤ → ℝ := fun z n =>
    line (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX z) (τ.fineNext S hb z) n) s
  have htouch := fun z => (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX z).2
  set m : ℤ := ⌊r⌋ - 1
  obtain ⟨z₀, hz₀, hh₀⟩ := P.exists_face_at C m
  have hm : first z₀ m ≤ r := by
    obtain ⟨l, hl, e⟩ := P.lowEnd_eq_intCast hrim hrv hbd hX (htouch z₀)
    have hl' : (l : ℝ) ≤ 1 := by exact_mod_cast hl
    simp only [first, rungEnds, line, e, hh₀, lab]
    have hr := Int.floor_le r
    have hm' : (m : ℝ) = ⌊r⌋ - 1 := by simp [m]
    nlinarith [hq.1, hq.2, mul_le_mul_of_nonneg_left hl' (sub_nonneg.2 hq.2.le)]
  set L := (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX z₀) (τ.fineNext S hb z₀) m).1
  obtain ⟨M, hmM, hM⟩ : ∃ M : ℤ, m < M ∧ r < (1 - s) * L + s * M := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max (m : ℝ) ((r - (1 - s) * L) / s))
    refine ⟨k, ?_, ?_⟩
    · exact_mod_cast (le_max_left _ _).trans_lt hk
    · have := (div_lt_iff₀ hq.1).1 ((le_max_right _ _).trans_lt hk)
      push_cast
      linarith
  obtain ⟨z₁, hz₁, hh₁⟩ := P.exists_face_at C M
  have hM' : r < first z₁ M := by
    refine hM.trans_le ?_
    have := (P.rungEnds_mono hrim hrv hbd hX (htouch z₀) (htouch z₁) hz₀ hz₁
      (by rw [hh₀, hh₁]; simpa using hmM)).1
    show _ ≤ (1 - s) * _ + s * (P.height (τ.fineNext S hb z₁) + M)
    rw [hh₁, zero_add]
    linarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hq.2.le)]
  -- the last face with first rung at most at the point
  let T : Set (((liftedRegion τ S hb).fineRegion.Pos × Bool) × ℤ) :=
    {i | (P.succ ^ i.2) C = P.foot (coarse (τ.fineNext S hb i.1)) ∧
      P.height (τ.fineNext S hb i.1) + i.2 ∈ Icc (m : ℝ) M ∧ first i.1 i.2 ≤ r}
  have hT : T.Finite := by
    have hinj : Function.Injective
        fun i : ((liftedRegion τ S hb).fineRegion.Pos × Bool) × ℤ => (τ.fineNext S hb i.1, i.2) :=
      fun i j h => Prod.ext ((τ.fineNext S hb).injective (congrArg Prod.fst h))
        (congrArg Prod.snd h :)
    exact ((P.finite_faces C m M).preimage hinj.injOn).subset fun i hi => ⟨hi.1, hi.2.1⟩
  have hne : T.Nonempty :=
    ⟨(z₀, m), hz₀, ⟨by simp [hh₀], by rw [hh₀, zero_add]; exact_mod_cast hmM.le⟩, hm⟩
  obtain ⟨⟨z, n⟩, ⟨hzC, hzI, hzr⟩, hmax⟩ :=
    T.exists_max_image (fun i => P.height (τ.fineNext S hb i.1) + i.2) hT hne
  simp only at hzC hzI hzr hmax
  set x := τ.fineNext S hb z
  have hxC : P.chart C (r, s) = P.chart (P.foot (coarse x)) (r - n, s) := by
    simp only [← hzC, chart, Drawing.bandChart_shift, sub_add_cancel]
  set last := line (P.rungEnds lab (τ.fineLabel S hb hrim hrv hp hbd hX x) x n) s
  have hline : ∀ t k, P.rungEnds lab t x k = ((P.rungEnds lab t x 0).1 + k,
      (P.rungEnds lab t x 0).2 + k) := fun t k => by simp [rungEnds]
  have onRung : ∀ t, τ.rimTouch S hb hrim hrv hp hbd hX t x →
      r = line (P.rungEnds lab t x n) s → P.chart C (r, s) ∈ P.rung lab t x := fun t _ e => by
    rw [P.rung_eq_image lab t x hzC]
    exact ⟨s, Ioo_subset_Icc_self hq, by rw [e]⟩
  rcases hzr.eq_or_lt with e | hlt
  · exact .inl ⟨_, x, htouch z, onRung _ (htouch z) e.symm⟩
  rcases lt_trichotomy r last with hr | hr | hr
  · -- in the zone of a change
    have hne' : τ.fineLabel S hb hrim hrv hp hbd hX z ≠
        τ.fineLabel S hb hrim hrv hp hbd hX x := fun e => by
      simp only [first, last, e] at hlt hr
      linarith
    refine .inr (.inr ⟨z, hne', (r - n, s), ⟨hq, ?_, ?_⟩, hxC.symm⟩)
    · simp only [first] at hlt
      rw [hline _ n, line_add] at hlt
      show line _ s < r - n
      linarith
    · simp only [last] at hr
      rw [hline _ n, line_add] at hr
      show r - n < line _ s
      linarith
  · exact .inl ⟨_, x, (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x).1,
      onRung _ (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x).1 hr⟩
  -- in the zone of the edge from the face
  obtain ⟨d, hd, he, -, -⟩ := P.exists_joinZone hrim hrv hbd hX x
  have hnx : P.height x + n < M := by
    refine lt_of_le_of_ne hzI.2 fun e => ?_
    obtain ⟨hx₁, hnM⟩ := P.eq_of_height_eq (x := x) (x' := τ.fineNext S hb z₁) (n := M - n)
      (by rw [← hzC, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hz₁])
      (by rw [hh₁]; push_cast; linarith)
    obtain rfl : n = M := by omega
    have := (τ.fineNext S hb).injective hx₁
    subst this
    exact absurd hzr hM'.not_ge
  have hrise : P.rise x + n ≤ M := by
    rcases P.height_le_or_rise_le hzC hz₁ with h | h <;> rw [hh₁] at h <;> linarith
  have hnext : r < first x (n + d) := lt_of_not_ge fun h => by
    have hmem : (x, n + d) ∈ T := ⟨by rw [add_comm, zpow_add, Equiv.Perm.mul_apply, hzC, hd],
      ⟨by push_cast; linarith [hzI.1, P.height_lt_rise x], by push_cast; linarith⟩, h⟩
    have := hmax _ hmem
    push_cast at this
    linarith [P.height_lt_rise x]
  refine .inr (.inl ⟨x, d, hd, he, (r - n, s), ⟨hq, ?_, ?_⟩, hxC.symm⟩)
  · simp only [last] at hr
    rw [hline _ n, line_add] at hr
    show line _ s < r - n
    linarith
  · simp only [first, rungEnds, line] at hnext
    show r - n < line _ s
    simp only [rungEnds, line]
    push_cast at hnext
    linarith

end Pushed

end Cut.Triangulation

end Manifold3.Pattern

end
