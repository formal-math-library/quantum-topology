/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Sites

/-!
# Sheets with a middle level

A sheet has two families of pits, the left ones at smaller and the right ones at larger `x`. At a
middle level it lies between them: it has passed the right pits, but not the left ones. There the
surface over the left pits has a convex rim.

## Main definitions

* `AdditionalLemmas.CircleCore.Middle X`: middle levels of sheets with pits `X`.
* `AdditionalLemmas.CircleCore.Stack.pair`: the pits of the sheets over a surface with a middle level.

## Main results

* `AdditionalLemmas.CircleCore.Middle.IsPart.isPart_pair`: parts of such sheets.
* `AdditionalLemmas.CircleCore.Middle.isPart_over`, `AdditionalLemmas.CircleCore.Middle.isPart_right`,
  `AdditionalLemmas.CircleCore.Middle.isPart_left`: the sheet without the middle level, the part below
  it, and the sheet over the left pits alone.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open SimplexCategory (δ)
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a a' b b' : ℕ}

/-- **A middle level** of sheets with pits `X` in two families: before `x = lo` and after `x = hi`.
At this level the sheet lies between `x = mid` and `x = hi`, and over the left pits the surface has
a rim: it is below the level in `below` and above it in `above`, and in `rim` it is convex. -/
structure Middle (X : Site a) where
  /-- The left pits lie before this line. -/
  lo : ℝ
  /-- At the middle level the sheet lies after this line. -/
  mid : ℝ
  /-- The right pits lie after this line. -/
  hi : ℝ
  lo_lt : lo < mid
  lt_hi : mid < hi
  split : ∀ q ∈ X.pit, q.1 < lo ∨ hi < q.1
  /-- What the middle level has passed of the left pits. -/
  below : Set (ℝ × ℝ)
  /-- What the middle level has not reached of the left pits. -/
  above : Set (ℝ × ℝ)
  /-- What lies between. -/
  rim : Set (ℝ × ℝ)
  isOpen_rim : IsOpen rim
  rim_subset : rim ⊆ X.pit ∩ {q | q.1 < lo}
  cover : X.pit ∩ {q | q.1 < lo} ⊆ below ∪ above ∪ rim
  nonempty : below.Nonempty

namespace Middle

variable {X : Site a} (S : Middle X)

/-- The condition at the middle level. -/
def level : Level X.pit :=
  .rim (D := {q | q.1 < S.lo → q ∈ S.below}) (T := {q | q.1 < S.lo ∧ q ∈ S.above}) (A := S.rim)
    (fun q hq => by
      by_cases h : q.1 < S.lo
      · exact (S.cover ⟨hq, h⟩).imp_left fun h' => h'.imp (fun e _ => e) fun e => ⟨h, e⟩
      · exact .inl (.inl fun e => absurd e h)) S.isOpen_rim S.nonempty

/-- The left pits. -/
def leftSite : Site a where
  pit := X.pit ∩ {q | q.1 ≤ S.lo}
  ground := X.ground
  left := X.left
  right := X.right
  R := X.R
  isCompact := X.isCompact.inter_right (isClosed_le continuous_fst continuous_const)
  subset := inter_subset_left.trans X.subset
  bounded := X.bounded
  left_or_right j q hq := X.left_or_right j q hq.1

/-- The right pits. -/
def rightSite : Site a where
  pit := X.pit ∩ {q | S.hi ≤ q.1}
  ground := X.ground ∩ {q | S.hi ≤ q.1}
  left := X.left
  right := X.right
  R := X.R
  isCompact := X.isCompact.inter_right (isClosed_le continuous_const continuous_fst)
  subset := inter_subset_inter_left _ X.subset
  bounded := X.bounded.imp fun _ h => ⟨h.1, h.2.1, fun q hq => h.2.2 q hq.1⟩
  left_or_right j q hq := X.left_or_right j q hq.1

/-- The middle level with the left pits alone. -/
def leftMiddle : Middle S.leftSite where
  lo := S.lo
  mid := S.mid
  hi := S.hi
  lo_lt := S.lo_lt
  lt_hi := S.lt_hi
  split q hq := S.split q hq.1
  below := S.below
  above := S.above
  rim := S.rim
  isOpen_rim := S.isOpen_rim
  rim_subset _ hq :=
    ⟨⟨(S.rim_subset hq).1, (show _ < S.lo from (S.rim_subset hq).2).le⟩, (S.rim_subset hq).2⟩
  cover _ hq := S.cover ⟨hq.1.1, hq.2⟩
  nonempty := S.nonempty

end Middle

namespace Stack

variable {X : Site a} (Z : Stack b) (S : Middle X)

/-- **The pits of the sheets over a surface with a middle level.** -/
def pair : Pits (steps a (b + 2)) where
  pit := X.pit
  left := X.left
  right := X.right
  low := Fin.snoc (α := fun _ : Fin (b + 3) => Set (ℝ × ℝ))
    (Fin.snoc (α := fun _ : Fin (b + 2) => Set (ℝ × ℝ)) (fun _ => ∅) {q | S.hi ≤ q.1}) X.ground
  high := Fin.snoc (α := fun _ : Fin (b + 3) => Set (ℝ × ℝ))
    (Fin.snoc (α := fun _ : Fin (b + 2) => Set (ℝ × ℝ)) (fun _ => X.ground) {q | q.1 ≤ S.mid}) ∅
  level := Fin.snoc (α := fun _ : Fin (b + 3) => Level X.pit)
    (Fin.snoc (α := fun _ : Fin (b + 2) => Level X.pit) (fun j =>
      .window X.pit Z.M (Z.c 0) (Z.c (Fin.last b) + 1) (Z.c j) (Z.mono (Fin.zero_le j))
        (add_le_add_left (Z.mono (Fin.le_last j)) 1) fun q _ => Z.regular j q) S.level)
      (.passed X.pit)
  R := X.R
  isClosed := X.isCompact.isClosed
  bounded q hq :=
    (X.bounded.choose_spec.2.2 q (X.subset hq)).trans X.bounded.choose_spec.1.le
  left_or_right := X.left_or_right

@[simp]
theorem pair_low_last : (Z.pair S).low (Fin.last (b + 2)) = X.ground := by
  simp [pair]

@[simp]
theorem pair_low_mid : (Z.pair S).low (Fin.last (b + 1)).castSucc = {q | S.hi ≤ q.1} := by
  simp [pair]

@[simp]
theorem pair_low_castSucc (j : Fin (b + 1)) : (Z.pair S).low j.castSucc.castSucc = ∅ := by
  simp [pair]

@[simp]
theorem pair_high_last : (Z.pair S).high (Fin.last (b + 2)) = ∅ := by
  simp [pair]

@[simp]
theorem pair_high_mid : (Z.pair S).high (Fin.last (b + 1)).castSucc = {q | q.1 ≤ S.mid} := by
  simp [pair]

@[simp]
theorem pair_high_castSucc (j : Fin (b + 1)) :
    (Z.pair S).high j.castSucc.castSucc = X.ground := by
  simp [pair]

@[simp]
theorem pair_level_last : (Z.pair S).level (Fin.last (b + 2)) = .passed X.pit := by
  simp [pair]

@[simp]
theorem pair_level_mid : (Z.pair S).level (Fin.last (b + 1)).castSucc = S.level := by
  simp [pair]

@[simp]
theorem pair_level_castSucc (j : Fin (b + 1)) : (Z.pair S).level j.castSucc.castSucc =
    .window X.pit Z.M (Z.c 0) (Z.c (Fin.last b) + 1) (Z.c j) (Z.mono (Fin.zero_le j))
      (add_le_add_left (Z.mono (Fin.le_last j)) 1) fun q _ => Z.regular j q := by
  simp [pair]

variable {Z S} {c : (∀ i : Fin 3, Fin (steps a (b + 2) i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}

theorem levels_pair (hc : (Z.pair S).IsSurface c) (j : Fin (b + 1)) :
    (c.1 1 j.castSucc.castSucc).1 = Z.c j ∧ (c.1 1 j.castSucc.castSucc).2 = Z.c j + 1 := by
  have h := hc.level j.castSucc.castSucc
  rw [pair_level_castSucc] at h
  exact ⟨h.1, (hc.one _).trans (congrArg (· + 1) h.1)⟩

theorem agree_pair (hc : (Z.pair S).IsSurface c) :
    Agree X.pit Z.M (Z.c 0) (Z.c (Fin.last b) + 1) c.2 := by
  have h := hc.level (Fin.castSucc (n := b + 2) (Fin.castSucc (n := b + 1) 0))
  rw [pair_level_castSucc] at h
  exact h.2

/-- The surface `Z'` is the part of `Z` over the pits `P`. -/
structure IsPiece (Z : Stack b) (P : Set (ℝ × ℝ)) (Z' : Stack b) : Prop where
  c_eq : Z'.c = Z.c
  agree : Agree P Z'.M (Z.c 0) (Z.c (Fin.last b) + 1) Z.M
  isInside : Z'.IsInside P

end Stack

/-- Heights agree with a surface in some pits if they agree with a height that does so. -/
theorem Agree.of_eq {P P' : Set (ℝ × ℝ)} {M M' u w : ℝ × ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (h : Agree P M A B u) (h' : Agree (P ∩ P') M' A B M)
    (hin : ∀ q ∈ P', M' q ≤ B → q ∈ P ∩ interior P') (hw : ∀ q ∈ P', w q = u q)
    (hout : ∀ q ∈ P', q ∉ P → B < u q) : Agree P' M' A B w where
  eq q hq hM := by
    have h1 := (hin q hq hM.2).1
    have h2 := h'.eq q ⟨h1, hq⟩ hM
    exact (hw q hq).trans ((h.eq q h1 (h2 ▸ hM)).trans h2)
  hasFDerivAt q hq hM := by
    obtain ⟨h1, h2⟩ := hin q hq hM.2
    have h3 := h'.eq q ⟨h1, hq⟩ hM
    have h4 := (h'.hasFDerivAt q ⟨h1, hq⟩ hM).fderiv
    exact (h4 ▸ h.hasFDerivAt q h1 (h3 ▸ hM)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 h2) hw)
  lt q hq hM := by
    have h1 := hin q hq (hM.le.trans hAB)
    exact (hw q hq).trans_lt (h.lt q h1.1 (h'.lt q ⟨h1.1, hq⟩ hM))
  gt q hq hM := by
    by_cases h1 : q ∈ P
    · exact (h.gt q h1 (h'.gt q ⟨h1, hq⟩ hM)).trans_eq (hw q hq).symm
    · exact (hout q hq h1).trans_eq (hw q hq).symm

namespace Middle

variable {X : Site a} {X' : Site a'}

/-- The surface `Z'` with the middle level `S'` is the part of `Z` with the middle level `S` between
some of its lines and some of its lower levels: `g` selects them. Where `S'` has other pits than `S`
the sheet is plain. -/
structure IsPart (Z : Stack b) (S : Middle X)
    (g : ∀ i, Fin (steps a' (b' + 2) i + 1) →o Fin (steps a (b + 2) i + 1))
    (β : Fin (b' + 1) → Fin (b + 1)) (Z' : Stack b') (S' : Middle X') : Prop where
  castSucc : ∀ j : Fin (b' + 1), g 1 j.castSucc.castSucc = (β j).castSucc.castSucc
  middle : g 1 (Fin.last (b' + 1)).castSucc = (Fin.last (b + 1)).castSucc
  last : g 1 (Fin.last (b' + 2)) = Fin.last (b + 2)
  c_eq : ∀ j, Z'.c j = Z.c (β j)
  agree : Agree (X.pit ∩ X'.pit) Z'.M (Z'.c 0) (Z'.c (Fin.last _) + 1) Z.M
  mem : ∀ q ∈ X'.pit, Z'.M q ≤ Z'.c (Fin.last _) + 1 → q ∈ X.pit ∩ interior X'.pit
  isClosed : IsClosed (X.pit \ X'.pit)
  le : X.R ≤ X'.R
  ground : X'.ground ⊆ X.ground
  left : ∀ j, X'.left j ⊆ X.left (g 0 j)
  right : ∀ j, X'.right j ⊆ X.right (g 0 j)
  mid_le : S'.mid ≤ S.mid
  le_hi : S.hi ≤ S'.hi
  below : S'.below ⊆ S.below
  mem_pit : ∀ q ∈ X'.pit, q.1 < S'.lo → q ∈ S'.below → q ∈ X.pit
  above : ∀ q ∈ X.pit ∩ X'.pit, q.1 < S'.lo → q ∈ S'.above → q ∈ S.above
  rim : S'.rim ⊆ S.rim

/-- **Parts of sheets with a middle level.** -/
theorem IsPart.isPart_pair {Z : Stack b} {S : Middle X}
    {g : ∀ i, Fin (steps a' (b' + 2) i + 1) →o Fin (steps a (b + 2) i + 1)}
    {β : Fin (b' + 1) → Fin (b + 1)} {Z' : Stack b'} {S' : Middle X'} (h : IsPart Z S g β Z' S') :
    (Z.pair S).IsPart g (Z'.pair S') := by
  have h₁ (j : Fin (b' + 3)) : (Z'.pair S').low j ⊆ (Z.pair S).low (g 1 j) ∧
      (Z'.pair S').high j ⊆ (Z.pair S).high (g 1 j) := by
    induction j using Fin.lastCases with
    | last =>
      have e : g 1 (Fin.last (b' + 2)) = Fin.last (b + 2) := h.last
      simp [e, h.ground]
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        have e : g 1 (Fin.last (b' + 1)).castSucc = (Fin.last (b + 1)).castSucc := h.middle
        rw [e, Stack.pair_low_mid, Stack.pair_low_mid, Stack.pair_high_mid, Stack.pair_high_mid]
        exact ⟨fun q hq => h.le_hi.trans hq, fun q hq => le_trans hq h.mid_le⟩
      | cast j =>
        have e : g 1 j.castSucc.castSucc = (β j).castSucc.castSucc := h.castSucc j
        simp [e, h.ground]
  refine
    { isClosed := h.isClosed
      le := h.le
      left_subset := h.left
      right_subset := h.right
      low_subset := fun j => (h₁ j).1
      high_subset := fun j => (h₁ j).2
      level := fun c hc w hw => ?_ }
  have hs := hc.sheet_eq.2.2.2
  have hp {q : ℝ × ℝ} (hq : q ∈ X'.pit) (hq' : q ∉ X.pit) :
      w q = (Z.pair S).position c.2 - (Z.pair S).slope c.2 * q.1 :=
    (hw q hq).trans (hs.1 q hq')
  have key (j : Fin (b' + 3)) : ((c.1 1 (g 1 j)).1, w) ∈ ((Z'.pair S').level j).carrier := by
    induction j using Fin.lastCases with
    | last =>
      have e : g 1 (Fin.last (b' + 2)) = Fin.last (b + 2) := h.last
      rw [e, Stack.pair_level_last]
      intro q hq
      by_cases hq' : q ∈ X.pit
      · have h' := hc.level (Fin.last (b + 2))
        rw [Stack.pair_level_last] at h'
        exact (hw q hq).trans_lt (h' q hq')
      · refine (hp hq hq').trans_lt ((hs.2 (Fin.last (b + 2))).1 q ?_)
        rw [Stack.pair_low_last]
        exact h.ground (X'.subset hq)
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        have e : g 1 (Fin.last (b' + 1)).castSucc = (Fin.last (b + 1)).castSucc := h.middle
        have h' := hc.level (Fin.last (b + 1)).castSucc
        have h'' := hs.2 (Fin.last (b + 1)).castSucc
        rw [Stack.pair_level_mid] at h'
        rw [Stack.pair_low_mid, Stack.pair_high_mid] at h''
        rw [e, Stack.pair_level_mid]
        obtain ⟨hD, hT, v, hv, hv', hv'', hA⟩ := h'
        refine ⟨fun q hq => ?_, fun q hq => ?_, v, hv, hv', fun q hq => hv'' q (h.below hq),
          fun q hq => ?_⟩
        · rcases S'.split q hq.1 with h1 | h1
          · exact (hw q hq.1).trans_lt
              (hD q ⟨h.mem_pit q hq.1 h1 (hq.2 h1), fun _ => h.below (hq.2 h1)⟩)
          · have h2 : S.hi < q.1 := h.le_hi.trans_lt h1
            by_cases hq' : q ∈ X.pit
            · exact (hw q hq.1).trans_lt (hD q ⟨hq', fun h3 =>
                absurd (h2.trans h3) (S.lo_lt.trans S.lt_hi).not_gt⟩)
            · exact (hp hq.1 hq').trans_lt (h''.1 q h2.le)
        · have h1 : q.1 ≤ S.mid := (hq.2.1.trans S'.lo_lt).le.trans h.mid_le
          by_cases hq' : q ∈ X.pit
          · refine (hT q ⟨hq', ?_, h.above q ⟨hq', hq.1⟩ hq.2.1 hq.2.2⟩).trans_eq (hw q hq.1).symm
            exact (S.split q hq').resolve_right fun h2 => (h1.trans_lt S.lt_hi).not_gt h2
          · exact ((hc.one _).symm.trans_lt (h''.2 q h1)).trans_eq (hp hq.1 hq').symm
        · exact (hw q (S'.rim_subset hq).1).trans (hA q (h.rim hq))
      | cast j =>
        have e : g 1 j.castSucc.castSucc = (β j).castSucc.castSucc := h.castSucc j
        have hB : Z'.c (Fin.last b') + 1 ≤ Z.c (Fin.last b) + 1 := by
          rw [h.c_eq]
          exact add_le_add_left (Z.mono (Fin.le_last _)) 1
        have hAB : Z'.c 0 ≤ Z'.c (Fin.last b') + 1 :=
          (Z'.mono (Fin.zero_le _)).trans (lt_add_one _).le
        rw [e, Stack.pair_level_castSucc]
        refine ⟨(Stack.levels_pair hc (β j)).1.trans (h.c_eq j).symm, Agree.of_eq hAB
          ((Stack.agree_pair hc).mono (by rw [h.c_eq]; exact Z.mono (Fin.zero_le _)) hAB hB)
            h.agree h.mem hw fun q hq hq' => ?_⟩
        have h2 := (hs.2 (β (Fin.last b')).castSucc.castSucc).2 q (by
          rw [Stack.pair_high_castSucc]
          exact h.ground (X'.subset hq))
        rw [(Stack.levels_pair hc _).2, ← h.c_eq] at h2
        exact h2.trans_eq (hs.1 q hq').symm
  exact key

variable {Z : Stack b} (S : Middle X)

/-- The levels of the sheet without its middle level. -/
theorem δ_mid_apply (j : Fin (b + 1)) :
    levelMap a (δ (Fin.last (b + 1)).castSucc) 1 j.castSucc = j.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last j))

theorem δ_mid_last :
    levelMap a (δ (Fin.last (b + 1)).castSucc) 1 (Fin.last (b + 1)) = Fin.last (b + 2) :=
  Fin.succAbove_of_le_castSucc _ _ le_rfl

/-- **The sheet without its middle level.** -/
theorem isPart_over (hZ : Z.IsInside X.pit) :
    (Z.pair S).IsPart (levelMap a (δ (Fin.last (b + 1)).castSucc)) (Z.over X) := by
  have h₁ (j : Fin (b + 2)) :
      (Z.over X).low j ⊆ (Z.pair S).low (levelMap a (δ (Fin.last (b + 1)).castSucc) 1 j) ∧
        (Z.over X).high j ⊆ (Z.pair S).high (levelMap a (δ (Fin.last (b + 1)).castSucc) 1 j) := by
    induction j using Fin.lastCases with
    | last => simp [δ_mid_last]
    | cast j => simp [δ_mid_apply]
  refine
    { isClosed := (Set.sdiff_self : X.pit \ X.pit = ∅) ▸ isClosed_empty
      le := le_rfl
      left_subset := fun _ => subset_rfl
      right_subset := fun _ => subset_rfl
      low_subset := fun j => (h₁ j).1
      high_subset := fun j => (h₁ j).2
      level := fun c hc w hw => ?_ }
  have key (j : Fin (b + 2)) :
      ((c.1 1 (levelMap a (δ (Fin.last (b + 1)).castSucc) 1 j)).1, w) ∈
        ((Z.over X).level j).carrier := by
    induction j using Fin.lastCases with
    | last =>
      have h := hc.level (Fin.last (b + 2))
      rw [Stack.pair_level_last] at h
      rw [δ_mid_last, Stack.over_level_last]
      exact fun q hq => (hw q hq).trans_lt (h q hq)
    | cast j =>
      rw [δ_mid_apply, Stack.over_level_castSucc]
      exact ⟨(Stack.levels_pair hc j).1, (Stack.agree_pair hc).of_eq
        ((Z.mono (Fin.zero_le _)).trans (lt_add_one _).le)
          (agree_self (Z.contDiff.differentiable (by simp))) (fun q hq h => ⟨hq, hZ q h⟩) hw
            fun q hq h => absurd hq h⟩
  exact key

theorem pit_diff_rightSite : X.pit \ S.rightSite.pit = S.leftSite.pit := by
  ext q
  refine ⟨fun hq => ⟨hq.1, ?_⟩, fun hq => ⟨hq.1, fun h' => ?_⟩⟩
  · exact ((S.split q hq.1).resolve_right fun h' => hq.2 ⟨hq.1, h'.le⟩).le
  · exact ((S.lo_lt.trans S.lt_hi).trans_le h'.2).not_ge hq.2

theorem pit_diff_leftSite : X.pit \ S.leftSite.pit = S.rightSite.pit := by
  ext q
  refine ⟨fun hq => ⟨hq.1, ?_⟩, fun hq => ⟨hq.1, fun h' => ?_⟩⟩
  · exact ((S.split q hq.1).resolve_left fun h' => hq.2 ⟨hq.1, h'.le⟩).le
  · exact ((S.lo_lt.trans S.lt_hi).trans_le hq.2).not_ge h'.2

theorem union_pit : S.leftSite.pit ∪ S.rightSite.pit = X.pit :=
  S.pit_diff_leftSite ▸ union_sdiff_cancel inter_subset_left

/-- **The sheet below its middle level** passes the right pits. -/
theorem isPart_right {Z' : Stack b} (h : Z.IsPiece S.rightSite.pit Z') :
    (Z.pair S).IsPart (levelMap a (δ (Fin.last (b + 2)))) (Z'.over S.rightSite) := by
  have e (j : Fin (b + 2)) : levelMap a (δ (Fin.last (b + 2))) 1 j = j.castSucc :=
    Fin.succAbove_last_apply j
  have h₁ (j : Fin (b + 2)) :
      (Z'.over S.rightSite).low j ⊆ (Z.pair S).low (levelMap a (δ (Fin.last (b + 2))) 1 j) ∧
        (Z'.over S.rightSite).high j ⊆
          (Z.pair S).high (levelMap a (δ (Fin.last (b + 2))) 1 j) := by
    rw [e]
    induction j using Fin.lastCases with
    | last =>
      rw [Stack.over_low_last, Stack.over_high_last, Stack.pair_low_mid]
      exact ⟨inter_subset_right, empty_subset _⟩
    | cast j =>
      rw [Stack.over_low_castSucc, Stack.over_high_castSucc, Stack.pair_high_castSucc]
      exact ⟨empty_subset _, inter_subset_left⟩
  refine
    { isClosed := ?_
      le := le_rfl
      left_subset := fun _ => subset_rfl
      right_subset := fun _ => subset_rfl
      low_subset := fun j => (h₁ j).1
      high_subset := fun j => (h₁ j).2
      level := fun c hc w hw => ?_ }
  · exact S.pit_diff_rightSite ▸ S.leftSite.isCompact.isClosed
  have key (j : Fin (b + 2)) : ((c.1 1 (levelMap a (δ (Fin.last (b + 2))) 1 j)).1, w) ∈
      ((Z'.over S.rightSite).level j).carrier := by
    rw [e]
    induction j using Fin.lastCases with
    | last =>
      have h' := hc.level (Fin.last (b + 1)).castSucc
      rw [Stack.pair_level_mid] at h'
      rw [Stack.over_level_last]
      exact fun q hq => (hw q hq).trans_lt (h'.1 q ⟨hq.1, fun h'' =>
        absurd h'' ((S.lo_lt.trans S.lt_hi).trans_le hq.2).not_gt⟩)
    | cast j =>
      rw [Stack.over_level_castSucc]
      refine ⟨(Stack.levels_pair hc j).1.trans (congrFun h.c_eq j).symm, ?_⟩
      rw [h.c_eq]
      exact (Stack.agree_pair hc).of_eq ((Z.mono (Fin.zero_le _)).trans (lt_add_one _).le)
        (h.agree.subset inter_subset_right) (fun q hq h' => ⟨hq.1, h.isInside q (h.c_eq ▸ h')⟩) hw
        fun q hq h' => absurd hq.1 h'
  exact key

/-- **The sheet over the left pits alone.** -/
theorem isPart_left {Z' : Stack b} (h : Z.IsPiece S.leftSite.pit Z') :
    IsPart Z S (fun _ => OrderHom.id) id Z' S.leftMiddle where
  castSucc _ := rfl
  middle := rfl
  last := rfl
  c_eq j := congrFun h.c_eq j
  agree := h.c_eq ▸ h.agree.subset inter_subset_right
  mem q hq h' := ⟨hq.1, h.isInside q h'⟩
  isClosed := S.pit_diff_leftSite ▸ S.rightSite.isCompact.isClosed
  le := le_rfl
  ground := subset_rfl
  left _ := subset_rfl
  right _ := subset_rfl
  mid_le := le_rfl
  le_hi := le_rfl
  below := subset_rfl
  mem_pit _ hq _ _ := hq.1
  above _ _ _ h' := h'
  rim := subset_rfl

end Middle

end AdditionalLemmas.CircleCore

end
