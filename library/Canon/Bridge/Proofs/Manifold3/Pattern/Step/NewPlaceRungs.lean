/-
The rungs from the labels to the pushed rim.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceBand

/-!
# Rungs

The marked corners of the band are those at places and on new sides.  A rung from a label to a face
that touches it starts at a corner in the place of the label, with no marked corner between that
corner and the face, so the lower ends follow the order of the upper ends and rungs do not cross.

## Main definitions and results

* `Manifold3.Pattern.Cut.labelPlace`: the place of a label.
* `Manifold3.Pattern.Cut.Triangulation.rimTouch`: touching at a position.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.lowEnd_mem_labelPlace`: **rungs start in places**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.lowEnd_mono`: **rungs keep their order**.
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

/-- The place of a label: that of its face, or its line. -/
def Cut.labelPlace (c : Cut m m') (st : Stage m p G D) : F ⊕ NewSideLine c p → Set W :=
  Sum.elim st.place (·.1)

namespace Cut.Triangulation

section

variable (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} (hb : IsBoundary (smallFaces τ.K) b next)
  [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hp : Canon.IsUniversalCover p) (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)

/-- The labels along the lifted rim. -/
abbrev rimLabel : G × Pos → F ⊕ NewSideLine c p :=
  (τ.liftedRim S hb hrim hrv hp hbd).label hp hX hbd

/-- A label that a face on the rim touches. -/
abbrev rimTouch (t : F ⊕ NewSideLine c p) (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    Prop :=
  Touches (liftedRegion τ S hb).faceBoundary (doublePerm (liftedRegion τ S hb).fineRegion.next)
    ((liftedRegion τ S hb).faceLabel (τ.rimLabel S hb hrim hrv hp hbd hX))
    ((liftedRegion τ S hb).faceBoundary x) t

end

namespace Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp)

omit [DecidableEq G] in
/-- The places and new sides hold the place of each label. -/
theorem _root_.Manifold3.Pattern.Cut.labelPlace_subset (c : Cut m m') (st : Stage m p G D)
    (t : F ⊕ NewSideLine c p) :
    c.labelPlace st t ⊆ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := by
  rcases t with u | ⟨l, w, hw, rfl⟩
  · exact (subset_iUnion st.place u).trans subset_union_left
  · exact (connectedComponentIn_subset _ _).trans subset_union_right

/-- Going back, no marked corner comes before the last one. -/
theorem notMem_of_lt_back {x : P.Corner} {k : ℕ} (h : k < P.back x) :
    P.chart x (-(k : ℝ), 0) ∉ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides :=
  Nat.notMem_of_lt_sInf h

theorem back_eq_zero {x : P.Corner}
    (h : P.chart x (0, 0) ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides) : P.back x = 0 :=
  Nat.sInf_eq_zero.2 (.inl (by simpa using h))

/-- Past an unmarked corner the last mark is one corner further back. -/
theorem back_succ {x : P.Corner}
    (hne : P.chart x (-(P.back x : ℝ), 0) ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides)
    (h : P.chart (P.succ x) (0, 0) ∉ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides) :
    P.back (P.succ x) = P.back x + 1 := by
  have shift : ∀ k : ℕ, P.chart (P.succ x) (-((k + 1 : ℕ) : ℝ), 0) = P.chart x (-(k : ℝ), 0) :=
    fun k => by
      have e := P.base.bandChart_shift P.collar x 1 (-((k + 1 : ℕ) : ℝ)) 0
      rw [zpow_one] at e
      rw [chart, e]
      congr 2
      push_cast
      ring
  have mem : ∀ k : ℕ,
      P.chart (P.succ x) (-((k + 1 : ℕ) : ℝ), 0) ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides ↔
        P.chart x (-(k : ℝ), 0) ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := fun k => by
    rw [shift k]
  have hmem : P.back x + 1 ∈ {k : ℕ | P.chart (P.succ x) (-(k : ℝ), 0) ∈
      (⋃ u, st.place u) ∪ p ⁻¹' c.newSides} := (mem (P.back x)).2 hne
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro (_ | k) hk
  · exact absurd (show P.chart (P.succ x) (0, 0) ∈ _ by simpa using hk) h
  · exact Nat.succ_le_succ (Nat.sInf_le ((mem k).1 hk))

variable [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)

/-- **At the last mark back from a run of a label is its place.** -/
theorem back_mem_labelPlace (y : G × Pos) :
    P.chart (P.foot y) (-(P.back (P.foot y) : ℝ), 0) ∈
      c.labelPlace st (τ.rimLabel S hb hrim hrv hp hbd hX y) := by
  classical
  set Q := τ.liftedRim S hb hrim hrv hp hbd
  rcases hl : τ.rimLabel S hb hrim hrv hp hbd hX y with u | l
  · have hr := (Q.label_eq_inl_iff hp hX hbd).1 hl
    suffices ∀ {r}, Q.pt r ∈ st.place u → ∀ {z}, Relation.ReflTransGen
        (fun a b => Q.root hp hX hbd b = Q.root hp hX hbd a ∧ b = Q.next a) r z →
        Q.root hp hX hbd z = r ∧ P.chart (P.foot z) (-(P.back (P.foot z) : ℝ), 0) = Q.pt r by
      rw [(this hr (reflTransGen_lastMarked Q.next Q.Marked
        (Q.exists_back_marked hp hX hbd) y)).2]
      exact hr
    intro r hr
    have start : Q.root hp hX hbd r = r ∧
        P.chart (P.foot r) (-(P.back (P.foot r) : ℝ), 0) = Q.pt r := by
      refine ⟨lastMarked_of_marked Q.next Q.Marked (Q.exists_back_marked hp hX hbd)
        (.inl ⟨u, hr⟩), ?_⟩
      have hpt : Q.pt r = P.chart (P.foot r) (0, 0) :=
        (P.rimPoint_eq r).trans (by rw [P.time_place r u hr])
      rw [P.back_eq_zero (hpt ▸ .inl (mem_iUnion.2 ⟨u, hr⟩)), hpt]
      simp
    intro z hz
    induction hz with
    | refl => exact start
    | @tail a d _ had ih =>
      obtain ⟨had, rfl⟩ := had
      refine ⟨had.trans ih.1, ?_⟩
      by_cases hm : Q.Marked (Q.next a)
      · have hd : Q.next a = r := ((lastMarked_of_marked Q.next Q.Marked
          (Q.exists_back_marked hp hX hbd) hm).symm.trans had).trans ih.1
        rw [hd]
        exact start.2
      rcases (P.next_cases a).2 with ⟨e, -⟩ | ⟨-, e, e'⟩
      · rw [show P.foot (Q.next a) = P.foot a from e]
        exact ih.2
      have hpt : Q.pt (Q.next a) = P.chart (P.succ (P.foot a)) (0, 0) :=
        (P.rimPoint_eq (liftNext hb S.isCocycle a)).trans (by rw [e, e'])
      rw [show P.foot (Q.next a) = P.succ (P.foot a) from e,
        P.back_succ (ih.2 ▸ .inl (mem_iUnion.2 ⟨u, hr⟩)) fun h => hm ?_]
      · rw [← ih.2, chart]
        have h := P.base.bandChart_shift P.collar (P.foot a) 1
          (-((P.back (P.foot a) + 1 : ℕ) : ℝ)) 0
        rw [zpow_one] at h
        rw [h]
        congr 2
        push_cast
        ring
      · rcases hpt ▸ h with h | h
        · exact .inl (mem_iUnion.1 h)
        · exact .inr h
  obtain ⟨hy, hyl⟩ := Q.label_eq_inr hp hX hbd hl
  have hseg : P.chart (P.foot y) (0, 0) ∈ connectedComponentIn (p ⁻¹' c.newSides) (Q.pt y) := by
    have hc : ContinuousOn (fun r : ℝ => P.chart (P.foot y) (r, 0)) (uIcc 0 (P.time y)) :=
      (P.base.continuousOn_bandChart P.collar (P.foot y)).comp
        (Continuous.continuousOn (by fun_prop)) fun r _ => ⟨mem_univ _, le_rfl, zero_le_one⟩
    exact LiftedRim.subset_line hp hX (isPreconnected_uIcc.image _ hc)
      (image_subset_iff.2 fun r _ => P.bottom_mem_rim hrim hrv hbd (P.foot y) r)
      ⟨P.time y, right_mem_uIcc, (P.rimPoint_eq y).symm⟩ hy ⟨0, left_mem_uIcc, rfl⟩
  rw [P.back_eq_zero (.inr (connectedComponentIn_subset (p ⁻¹' c.newSides) _ hseg))]
  show P.chart (P.foot y) (_, 0) ∈ l.1
  rw [← hyl]
  simpa using hseg

/-- Where the label changes the next position is a corner in the place of its label. -/
theorem label_change {y : G × Pos}
    (h : τ.rimLabel S hb hrim hrv hp hbd hX y ≠
      τ.rimLabel S hb hrim hrv hp hbd hX (liftNext hb S.isCocycle y)) :
    P.stop y = 1 ∧ P.chart (P.foot y) (1, 0) ∈
      c.labelPlace st (τ.rimLabel S hb hrim hrv hp hbd hX (liftNext hb S.isCocycle y)) := by
  classical
  set Q := τ.liftedRim S hb hrim hrv hp hbd
  by_cases hm : Q.Marked (Q.next y)
  · rcases hm with ⟨u, hu⟩ | hn
    · have ht : P.time (liftNext hb S.isCocycle y) = 0 := P.time_place _ u hu
      have hs : P.stop y = 1 := by
        rcases (P.next_cases y).2 with ⟨-, e⟩ | ⟨e, -, -⟩
        · linarith [P.time_lt_stop y, (P.time_mem y).1]
        · exact e
      refine ⟨hs, ?_⟩
      have hl : τ.rimLabel S hb hrim hrv hp hbd hX (liftNext hb S.isCocycle y) = .inl u := by
        refine (Q.label_eq_inl_iff hp hX hbd).2 ?_
        rw [show liftNext hb S.isCocycle y = Q.next y from rfl]
        rw [LiftedRim.root, lastMarked_of_marked Q.next Q.Marked
          (Q.exists_back_marked hp hX hbd) (show Q.Marked (Q.next y) from .inl ⟨u, hu⟩)]
        exact hu
      rw [hl, ← hs, ← P.rimPoint_next]
      exact hu
    · refine absurd ?_ h
      show Q.label hp hX hbd y = Q.label hp hX hbd (Q.next y)
      rw [Q.label_of_line hp hX hbd hn, Q.label_of_line hp hX hbd ((Q.line_next hp hX y).1.1 hn)]
      simp only [(Q.line_next hp hX y).2 ((Q.line_next hp hX y).1.1 hn)]
  · refine absurd ?_ h
    show Q.label hp hX hbd y = Q.label hp hX hbd (Q.next y)
    simp only [LiftedRim.label, LiftedRim.root,
      lastMarked_apply Q.next Q.Marked (Q.exists_back_marked hp hX hbd) hm]
    rfl

/-- A face touches the label of its coarse position up to the middle of that edge, and the next
one from there on. -/
theorem rimTouch_cases {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) :
    (t = τ.rimLabel S hb hrim hrv hp hbd hX (coarse x) ∧ subTime x 0 ≤ 1 / 2) ∨
      (t = τ.rimLabel S hb hrim hrv hp hbd hX (liftNext hb S.isCocycle (coarse x)) ∧
        1 / 2 ≤ subTime x 0) := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  have hlab : ∀ z : (liftedRegion τ S hb).fineRegion.Pos × Bool,
      (z.1.1.2 = false → (liftedRegion τ S hb).faceLabel lab z = lab (coarse z) ∧
        subTime z 0 ≤ 1 / 2 ∧ subTime z 1 ≤ 1 / 2) ∧
      (z.1.1.2 = true → (liftedRegion τ S hb).faceLabel lab z =
        lab (liftNext hb S.isCocycle (coarse z)) ∧ 1 / 2 ≤ subTime z 0 ∧ 1 / 2 ≤ subTime z 1) := by
    rintro ⟨⟨⟨y, _ | _⟩, _ | _⟩, _ | _⟩ <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;>
      first
        | exact absurd e Bool.noConfusion
        | exact ⟨rfl, by norm_num [subTime], by norm_num [subTime]⟩
  obtain ⟨z, hz, hzt⟩ := h
  obtain rfl := fineBoundary_injective (liftedRegion τ S hb).fineRegion.isBoundary hz
  obtain ⟨h₃, h₄⟩ := hlab z
  obtain ⟨g₃, g₄⟩ := hlab (doublePerm (liftedRegion τ S hb).fineRegion.next z)
  rcases hzt with rfl | rfl
  · rcases subTime_next z with ⟨e, e'⟩ | ⟨e, hlast, -, e'⟩
    · rw [e, e']
      rcases Bool.eq_false_or_eq_true z.1.1.2 with hi | hi
      · exact .inr ⟨(h₄ hi).1, (h₄ hi).2.2⟩
      · exact .inl ⟨(h₃ hi).1, (h₃ hi).2.2⟩
    · exact .inl ⟨e ▸ (h₄ hlast).1, by rw [e']; norm_num⟩
  · rcases Bool.eq_false_or_eq_true
      (doublePerm (liftedRegion τ S hb).fineRegion.next z).1.1.2 with hi | hi
    · exact .inr ⟨(g₄ hi).1, (g₄ hi).2.1⟩
    · exact .inl ⟨(g₃ hi).1, (g₃ hi).2.1⟩

/-- The two kinds of rungs. -/
theorem lowEnd_cases {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) :
    (τ.rimLabel S hb hrim hrv hp hbd hX (coarse x) = t ∧
      P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t x = -(P.back (P.foot (coarse x)) : ℝ)) ∨
    (τ.rimLabel S hb hrim hrv hp hbd hX (coarse x) ≠ t ∧
      τ.rimLabel S hb hrim hrv hp hbd hX (liftNext hb S.isCocycle (coarse x)) = t ∧
      P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t x = 1 ∧ P.stop (coarse x) = 1 ∧
      1 / 2 ≤ subTime x 0) := by
  by_cases e : τ.rimLabel S hb hrim hrv hp hbd hX (coarse x) = t
  · exact .inl ⟨e, if_pos e⟩
  rcases rimTouch_cases (hp := hp) hrim hrv hbd hX h with ⟨h', -⟩ | ⟨h', h''⟩
  · exact absurd h'.symm e
  exact .inr ⟨e, h'.symm, if_neg e,
    (P.label_change hrim hrv hbd hX (h' ▸ e)).1, h''⟩

/-- **A rung starts in the place of its label.** -/
theorem lowEnd_mem_labelPlace {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) :
    P.chart (P.foot (coarse x)) (P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t x, 0) ∈
      c.labelPlace st t := by
  rcases P.lowEnd_cases hrim hrv hbd hX h with ⟨e, e'⟩ | ⟨e, e₁, e', -, -⟩
  · rw [e']
    exact e ▸ P.back_mem_labelPlace hrim hrv hbd hX (coarse x)
  · rw [e']
    exact e₁ ▸ (P.label_change hrim hrv hbd hX (e₁ ▸ e)).2

/-- It starts at a corner. -/
theorem lowEnd_eq_intCast {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) :
    ∃ l : ℤ, l ≤ 1 ∧ P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t x = l := by
  rcases P.lowEnd_cases hrim hrv hbd hX h with ⟨-, e⟩ | ⟨-, -, e, -, -⟩
  · exact ⟨-(P.back (P.foot (coarse x)) : ℤ), by omega, by rw [e]; push_cast; rfl⟩
  · exact ⟨1, le_rfl, by rw [e]; norm_num⟩

/-- **No mark lies between the start of a rung and its end.** -/
theorem notMem_between {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) {j : ℤ}
    (h₁ : P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t x < j) (h₂ : (j : ℝ) ≤ P.height x) :
    P.chart (P.foot (coarse x)) ((j : ℝ), 0) ∉ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := by
  have hlt : P.height x < 1 := (P.height_lt_stop x).trans_le (P.stop_le_one _)
  have hj : j ≤ 0 := by
    have : (j : ℝ) < (1 : ℤ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  rcases P.lowEnd_cases hrim hrv hbd hX h with ⟨-, e⟩ | ⟨-, -, e, -, -⟩
  · rw [e] at h₁
    have hk : -j < (P.back (P.foot (coarse x)) : ℤ) := by
      have : ((-(P.back (P.foot (coarse x))) : ℤ) : ℝ) < (j : ℝ) := by push_cast; exact h₁
      have := Int.cast_lt.1 this
      omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -(k : ℤ) := ⟨(-j).toNat, by omega⟩
    push_cast
    exact P.notMem_of_lt_back (by omega)
  · linarith

/-- **Rungs keep their order.** -/
theorem lowEnd_mono {t t' : F ⊕ NewSideLine c p}
    {x x' : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) (h' : τ.rimTouch S hb hrim hrv hp hbd hX t' x')
    {n : ℤ} (hf : (P.succ ^ n) (P.foot (coarse x)) = P.foot (coarse x'))
    (hlt : P.height x < P.height x' + n) :
    P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t x ≤
      P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' + n := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  by_contra hn
  rw [not_le] at hn
  obtain ⟨l, hl₁, hl⟩ := P.lowEnd_eq_intCast hrim hrv hbd hX h
  have hmark : P.chart (P.foot (coarse x')) (((l - n : ℤ) : ℝ), 0) ∈
      (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := by
    rw [← hf, chart, Drawing.bandChart_shift]
    push_cast
    rw [sub_add_cancel, ← hl]
    exact c.labelPlace_subset st t (P.lowEnd_mem_labelPlace hrim hrv hbd hX h)
  have hx' : P.height x' < ((l - n : ℤ) : ℝ) := lt_of_not_ge fun hle =>
    P.notMem_between hrim hrv hbd hX h' (by push_cast; linarith) hle hmark
  push_cast at hx'
  have h0 : 0 ≤ P.height x := (P.time_mem _).1.trans (P.height_mem x).1
  rcases P.lowEnd_cases hrim hrv hbd hX h with ⟨-, e⟩ | ⟨hxt, -, e, hstop, hhalf⟩
  · have : (P.lowEnd lab t x) ≤ 0 := by rw [e]; simp
    linarith
  rw [hl] at e
  have hn0 : n = 0 := by
    have h0' : 0 ≤ P.height x' := (P.time_mem _).1.trans (P.height_mem x').1
    have h1 : P.height x' < 1 := (P.height_lt_stop x').trans_le (P.stop_le_one _)
    have hn1 : (n : ℝ) < 1 := by linarith
    have hn2 : (-1 : ℝ) < n := by linarith
    have hn1' : n < 1 := by exact_mod_cast hn1
    have hn2' : (-1 : ℤ) < n := by exact_mod_cast hn2
    omega
  subst hn0
  simp only [zpow_zero, Equiv.Perm.one_apply] at hf
  simp only [Int.cast_zero, add_zero, sub_zero] at hlt hn hx'
  have hy : coarse x = coarse x' := P.eq_of_time_mem hf
    (r := P.height x') ⟨(P.height_mem x).1.trans hlt.le, by rw [hstop]; linarith⟩
    ⟨(P.height_mem x').1, P.height_lt_stop x'⟩
  have hsub := (P.height_lt_iff hy).1 hlt
  rcases P.lowEnd_cases hrim hrv hbd hX h' with ⟨e'', -⟩ | ⟨-, -, e'', -, -⟩
  · rcases rimTouch_cases (hp := hp) hrim hrv hbd hX h' with ⟨-, hh⟩ | ⟨ht, -⟩
    · linarith
    · obtain ⟨-, hxt'⟩ : lab (coarse x) ≠ t ∧ lab (liftNext hb S.isCocycle (coarse x)) = t := by
        rcases P.lowEnd_cases hrim hrv hbd hX h with ⟨ha, -⟩ | ⟨ha, hb', -⟩
        · exact absurd ha hxt
        · exact ⟨ha, hb'⟩
      exact hxt (by rw [hy, e'', ht, ← hy]; exact hxt')
  · linarith

end Pushed

end Cut.Triangulation

end Manifold3.Pattern

end
