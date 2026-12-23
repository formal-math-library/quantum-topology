/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex

/-!
# Pasting systems of tetrahedra

Two spaces are put into a third by injective maps that meet only in points of the free faces; the
free faces that meet are equal vertex by vertex in pairs, the strand leaving by one and entering
by the other.  Then the tetrahedra of systems in the two spaces make one system, in which these
pairs are glued.  This covers disjoint unions and gluings of bordisms along an end.

## Main definitions

* `DefectTQFT.TetraSystem.IsSeamPair`: two free faces that meet.
* `DefectTQFT.TetraSystem.CanPaste`: the conditions on the two maps.
* `DefectTQFT.TetraSystem.CanPaste.paste`: the pasted system.
-/

open Set Function

noncomputable section

namespace DefectTQFT.TetraSystem

variable {W₁ W₂ W : Type} [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W]
  {B₁ : Set W₁} {B₂ : Set W₂}

/-- A free face `a` of the first system and a free face `b` of the second are one triangle of the
third space, and the strand leaves by one and enters by the other. -/
def IsSeamPair (T₁ : TetraSystem W₁ B₁) (T₂ : TetraSystem W₂ B₂) (j₁ : W₁ → W) (j₂ : W₂ → W)
    (a : Fin T₁.card × Fin 4) (b : Fin T₂.card × Fin 4) : Prop :=
  T₁.mate a = none ∧ T₂.mate b = none ∧ T₁.outgoing a = !T₂.outgoing b ∧
    ∀ q : stdSimplex ℝ (Fin 3), j₁ (T₁.cell a.1 (stdSimplex.map a.2.succAbove q)) =
      j₂ (T₂.cell b.1 (stdSimplex.map b.2.succAbove q))

variable {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂} {j₁ : C(W₁, W)} {j₂ : C(W₂, W)}

/-- The maps `j₁`, `j₂` cover the space and meet only outside `B`, in free faces that pair; the
other free faces go into `B`, and only they do. -/
structure CanPaste (T₁ : TetraSystem W₁ B₁) (T₂ : TetraSystem W₂ B₂) (j₁ : C(W₁, W))
    (j₂ : C(W₂, W)) (B : Set W) : Prop where
  injective₁ : Injective j₁
  injective₂ : Injective j₂
  cover : range j₁ ∪ range j₂ = univ
  meet : ∀ x y, j₁ x = j₂ y → x ∈ B₁ ∧ y ∈ B₂ ∧ j₁ x ∉ B
  mem₁ : ∀ x, j₁ x ∈ B → x ∈ B₁
  mem₂ : ∀ y, j₂ y ∈ B → y ∈ B₂
  free₁ : ∀ a, T₁.mate a = none →
    (∀ q, j₁ (T₁.cell a.1 (stdSimplex.map a.2.succAbove q)) ∈ B) ∨
      ∃ b, IsSeamPair T₁ T₂ j₁ j₂ a b
  free₂ : ∀ b, T₂.mate b = none →
    (∀ q, j₂ (T₂.cell b.1 (stdSimplex.map b.2.succAbove q)) ∈ B) ∨
      ∃ a, IsSeamPair T₁ T₂ j₁ j₂ a b

/-- The face of a tetrahedron at a point with one zero coordinate at most. -/
theorem exists_eq_map_succAbove {y : stdSimplex ℝ (Fin 4)} {j : Fin 4} (hj : y j = 0) :
    ∃ q, stdSimplex.map j.succAbove q = y :=
  stdSimplex.exists_map_succAbove_eq j y hj

/-- The barycentre of a face has one zero coordinate. -/
theorem exists_card_zero_le_one (j : Fin 4) : ∃ q : stdSimplex ℝ (Fin 3),
    (Finset.univ.filter fun i => stdSimplex.map j.succAbove q i = 0).card ≤ 1 ∧
      ∀ i, stdSimplex.map j.succAbove q i = 0 → i = j := by
  let q : stdSimplex ℝ (Fin 3) :=
    ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
  have h : ∀ i, stdSimplex.map j.succAbove q i = 0 → i = j := fun i hi => by
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
    · rfl
    · have e := stdSimplex.map_succAbove_apply j q m
      change stdSimplex.map j.succAbove q (j.succAbove m) = 1 / 3 at e
      rw [hi] at e
      norm_num at e
  exact ⟨q, Finset.card_le_one.2 fun i hi i' hi' =>
    (h i (Finset.mem_filter.1 hi).2).trans (h i' (Finset.mem_filter.1 hi').2).symm, h⟩

/-- Corresponding points of two faces have as many zero coordinates. -/
theorem card_zero_le_one_face {j j' : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (h : (Finset.univ.filter fun i => stdSimplex.map j.succAbove q i = 0).card ≤ 1) :
    (Finset.univ.filter fun i => stdSimplex.map j'.succAbove q i = 0).card ≤ 1 := by
  have key : ∀ l, stdSimplex.map j'.succAbove q l = 0 → l = j' := fun l hl => by
    rcases Fin.eq_self_or_eq_succAbove j' l with rfl | ⟨m, rfl⟩
    · rfl
    · exact absurd (Finset.card_le_one.1 h _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (stdSimplex.map_succAbove_apply j q m).trans
          ((stdSimplex.map_succAbove_apply j' q m).symm.trans hl)⟩) j
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self j q⟩))
        (Fin.succAbove_ne j m)
  exact Finset.card_le_one.2 fun i hi i' hi' =>
    (key i (Finset.mem_filter.1 hi).2).trans (key i' (Finset.mem_filter.1 hi').2).symm

/-- Free faces of one system that are the same triangle are one face. -/
theorem eq_of_free_face_eq {a b : Fin T₁.card × Fin 4} (ha : T₁.mate a = none)
    (h : ∀ q : stdSimplex ℝ (Fin 3), T₁.cell a.1 (stdSimplex.map a.2.succAbove q) =
      T₁.cell b.1 (stdSimplex.map b.2.succAbove q)) : a = b := by
  obtain ⟨q, hq, hz⟩ := exists_card_zero_le_one a.2
  rcases T₁.cell_injective _ _ _ _ hq (h q) with ⟨e₁, e₂⟩ | ⟨j, j', hm, hj, -, -⟩
  · refine Prod.ext e₁ (hz b.2 ?_).symm
    rw [e₂]
    exact stdSimplex.map_succAbove_apply_self b.2 q
  · obtain rfl := hz j hj
    rw [ha] at hm
    exact absurd hm (Option.some_ne_none _).symm

theorem IsSeamPair.symm {a : Fin T₁.card × Fin 4} {b : Fin T₂.card × Fin 4}
    (h : IsSeamPair T₁ T₂ j₁ j₂ a b) : IsSeamPair T₂ T₁ j₂ j₁ b a :=
  ⟨h.2.1, h.1, by simp [h.2.2.1], fun q => (h.2.2.2 q).symm⟩

theorem IsSeamPair.right_unique (hj : Injective j₂) {a : Fin T₁.card × Fin 4}
    {b b' : Fin T₂.card × Fin 4} (h : IsSeamPair T₁ T₂ j₁ j₂ a b)
    (h' : IsSeamPair T₁ T₂ j₁ j₂ a b') : b = b' :=
  eq_of_free_face_eq h.2.1 fun q => hj ((h.2.2.2 q).symm.trans (h'.2.2.2 q))

open Classical in
/-- Some element with a property, if there is one. -/
def someWith {α : Type} (P : α → Prop) : Option α :=
  if e : ∃ a, P a then some e.choose else none

theorem someWith_eq_some {α : Type} {P : α → Prop} (hu : ∀ a a', P a → P a' → a = a') {a : α} :
    someWith P = some a ↔ P a := by
  classical
  constructor
  · intro h
    unfold someWith at h
    split at h
    next e => exact Option.some.inj h ▸ e.choose_spec
    next => exact absurd h (Option.some_ne_none _).symm
  · intro h
    have e : ∃ a, P a := ⟨a, h⟩
    rw [someWith, dif_pos e]
    exact congrArg some (hu _ _ e.choose_spec h)

namespace CanPaste

variable {B : Set W}

theorem symm (h : CanPaste T₁ T₂ j₁ j₂ B) : CanPaste T₂ T₁ j₂ j₁ B where
  injective₁ := h.injective₂
  injective₂ := h.injective₁
  cover := (union_comm _ _).trans h.cover
  meet x y e := ⟨(h.meet y x e.symm).2.1, (h.meet y x e.symm).1, e ▸ (h.meet y x e.symm).2.2⟩
  mem₁ := h.mem₂
  mem₂ := h.mem₁
  free₁ b hb := (h.free₂ b hb).imp id fun ⟨a, ha⟩ => ⟨a, ha.symm⟩
  free₂ a ha := (h.free₁ a ha).imp id fun ⟨b, hb⟩ => ⟨b, hb.symm⟩

/-- A point of a piece with one zero coordinate at most that goes to the seam is on a paired
face. -/
theorem exists_pair (h : CanPaste T₁ T₂ j₁ j₂ B) {t : Fin T₁.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) {z : W₂}
    (e : j₁ (T₁.cell t y) = j₂ z) :
    ∃ j b q, IsSeamPair T₁ T₂ j₁ j₂ (t, j) b ∧ stdSimplex.map j.succAbove q = y ∧
      z = T₂.cell b.1 (stdSimplex.map b.2.succAbove q) := by
  obtain ⟨hx, -, hB⟩ := h.meet _ _ e
  obtain ⟨j, hj, hm⟩ := (T₁.mem_boundary t y hy).1 hx
  obtain ⟨q, rfl⟩ := exists_eq_map_succAbove hj
  obtain ⟨b, hb⟩ := (h.free₁ (t, j) hm).resolve_left fun hf => hB (hf q)
  exact ⟨j, b, q, hb, rfl, h.injective₂ (e.symm.trans (hb.2.2.2 q))⟩

/-- A point of a piece with one zero coordinate at most goes into `B` exactly on a free face
without a partner. -/
theorem mem_iff (h : CanPaste T₁ T₂ j₁ j₂ B) {t : Fin T₁.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    j₁ (T₁.cell t y) ∈ B ↔
      ∃ j, y j = 0 ∧ T₁.mate (t, j) = none ∧ ¬ ∃ b, IsSeamPair T₁ T₂ j₁ j₂ (t, j) b := by
  constructor
  · intro hB
    obtain ⟨j, hj, hm⟩ := (T₁.mem_boundary t y hy).1 (h.mem₁ _ hB)
    refine ⟨j, hj, hm, fun ⟨b, hb⟩ => ?_⟩
    obtain ⟨q, rfl⟩ := exists_eq_map_succAbove hj
    exact (h.meet _ _ (hb.2.2.2 q)).2.2 hB
  · rintro ⟨j, hj, hm, hn⟩
    obtain ⟨q, rfl⟩ := exists_eq_map_succAbove hj
    exact (h.free₁ (t, j) hm).resolve_right hn q

variable (T₁ T₂) in
/-- A face of the first system as a face of the pasted one. -/
def left (a : Fin T₁.card × Fin 4) : Fin (T₁.card + T₂.card) × Fin 4 :=
  (Fin.castAdd T₂.card a.1, a.2)

variable (T₁ T₂) in
/-- A face of the second system as a face of the pasted one. -/
def right (b : Fin T₂.card × Fin 4) : Fin (T₁.card + T₂.card) × Fin 4 :=
  (Fin.natAdd T₁.card b.1, b.2)

theorem left_injective : Injective (left T₁ T₂) := fun _ _ e =>
  Prod.ext (Fin.castAdd_injective _ _ (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

theorem right_injective : Injective (right T₁ T₂) := fun _ _ e =>
  Prod.ext (Fin.natAdd_injective _ _ (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

theorem left_ne_right (a : Fin T₁.card × Fin 4) (b : Fin T₂.card × Fin 4) :
    left T₁ T₂ a ≠ right T₁ T₂ b := fun e => by
  have h := congrArg Fin.val (Prod.ext_iff.1 e).1
  simp [left, right] at h
  omega

/-- Every face of the pasted system is one of the first or one of the second. -/
theorem left_or_right (c : Fin (T₁.card + T₂.card) × Fin 4) :
    (∃ a, left T₁ T₂ a = c) ∨ ∃ b, right T₁ T₂ b = c := by
  obtain ⟨t, j⟩ := c
  induction t using Fin.addCases with
  | left t => exact Or.inl ⟨(t, j), rfl⟩
  | right t => exact Or.inr ⟨(t, j), rfl⟩

variable (T₁ T₂ j₁ j₂) in
/-- The face glued to a face in the pasted system. -/
def pasteMate (c : Fin (T₁.card + T₂.card) × Fin 4) :
    Option (Fin (T₁.card + T₂.card) × Fin 4) :=
  Fin.addCases
    (fun t => (T₁.mate (t, c.2)).elim
      ((someWith (IsSeamPair T₁ T₂ j₁ j₂ (t, c.2))).map (right T₁ T₂))
      fun a => some (left T₁ T₂ a))
    (fun t => (T₂.mate (t, c.2)).elim
      ((someWith (IsSeamPair T₁ T₂ j₁ j₂ · (t, c.2))).map (left T₁ T₂))
      fun b => some (right T₁ T₂ b)) c.1

theorem pasteMate_left (h : CanPaste T₁ T₂ j₁ j₂ B) (a : Fin T₁.card × Fin 4)
    (c : Fin (T₁.card + T₂.card) × Fin 4) :
    pasteMate T₁ T₂ j₁ j₂ (left T₁ T₂ a) = some c ↔
      (∃ a', T₁.mate a = some a' ∧ c = left T₁ T₂ a') ∨
        ∃ b, IsSeamPair T₁ T₂ j₁ j₂ a b ∧ c = right T₁ T₂ b := by
  obtain ⟨t, j⟩ := a
  simp only [pasteMate, left, Fin.addCases_left]
  cases hm : T₁.mate (t, j) with
  | some a' =>
    simp only [Option.elim, Option.some.injEq]
    exact ⟨fun e => Or.inl ⟨a', rfl, e.symm⟩, fun e => e.elim
      (fun ⟨a'', e₁, e₂⟩ => e₁.symm ▸ e₂.symm) fun ⟨b, hb, _⟩ => by
        rw [hb.1] at hm; exact absurd hm (Option.some_ne_none _).symm⟩
  | none =>
    simp only [Option.elim, reduceCtorEq, false_and, exists_false, false_or]
    rw [Option.map_eq_some_iff]
    exact exists_congr fun b => and_congr (someWith_eq_some (fun _ _ hb hb' => hb.right_unique h.injective₂ hb'))
      eq_comm

theorem pasteMate_right (h : CanPaste T₁ T₂ j₁ j₂ B) (b : Fin T₂.card × Fin 4)
    (c : Fin (T₁.card + T₂.card) × Fin 4) :
    pasteMate T₁ T₂ j₁ j₂ (right T₁ T₂ b) = some c ↔
      (∃ b', T₂.mate b = some b' ∧ c = right T₁ T₂ b') ∨
        ∃ a, IsSeamPair T₁ T₂ j₁ j₂ a b ∧ c = left T₁ T₂ a := by
  obtain ⟨t, j⟩ := b
  simp only [pasteMate, right, Fin.addCases_right]
  cases hm : T₂.mate (t, j) with
  | some b' =>
    simp only [Option.elim, Option.some.injEq]
    exact ⟨fun e => Or.inl ⟨b', rfl, e.symm⟩, fun e => e.elim
      (fun ⟨b'', e₁, e₂⟩ => e₁.symm ▸ e₂.symm) fun ⟨a, ha, _⟩ => by
        rw [ha.2.1] at hm; exact absurd hm (Option.some_ne_none _).symm⟩
  | none =>
    simp only [Option.elim, reduceCtorEq, false_and, exists_false, false_or]
    rw [Option.map_eq_some_iff]
    exact exists_congr fun a => and_congr (someWith_eq_some (fun _ _ ha ha' => ha.symm.right_unique h.injective₁ ha'.symm))
      eq_comm

theorem pasteMate_left_eq_none (h : CanPaste T₁ T₂ j₁ j₂ B) (a : Fin T₁.card × Fin 4) :
    pasteMate T₁ T₂ j₁ j₂ (left T₁ T₂ a) = none ↔
      T₁.mate a = none ∧ ¬ ∃ b, IsSeamPair T₁ T₂ j₁ j₂ a b := by
  constructor
  · intro hn
    refine ⟨?_, fun ⟨b, hb⟩ => ?_⟩
    · cases hm : T₁.mate a with
      | none => rfl
      | some a' =>
        rw [(h.pasteMate_left a _).2 (Or.inl ⟨a', hm, rfl⟩)] at hn
        exact absurd hn (Option.some_ne_none _)
    · rw [(h.pasteMate_left a _).2 (Or.inr ⟨b, hb, rfl⟩)] at hn
      exact absurd hn (Option.some_ne_none _)
  · rintro ⟨hm, hn⟩
    by_contra hs
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hs
    rcases (h.pasteMate_left a c).1 hc with ⟨a', ha, -⟩ | ⟨b, hb, -⟩
    · rw [hm] at ha; exact absurd ha (Option.some_ne_none _).symm
    · exact hn ⟨b, hb⟩

theorem pasteMate_right_eq_none (h : CanPaste T₁ T₂ j₁ j₂ B) (b : Fin T₂.card × Fin 4) :
    pasteMate T₁ T₂ j₁ j₂ (right T₁ T₂ b) = none ↔
      T₂.mate b = none ∧ ¬ ∃ a, IsSeamPair T₁ T₂ j₁ j₂ a b := by
  constructor
  · intro hn
    refine ⟨?_, fun ⟨a, ha⟩ => ?_⟩
    · cases hm : T₂.mate b with
      | none => rfl
      | some b' =>
        rw [(h.pasteMate_right b _).2 (Or.inl ⟨b', hm, rfl⟩)] at hn
        exact absurd hn (Option.some_ne_none _)
    · rw [(h.pasteMate_right b _).2 (Or.inr ⟨a, ha, rfl⟩)] at hn
      exact absurd hn (Option.some_ne_none _)
  · rintro ⟨hm, hn⟩
    by_contra hs
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hs
    rcases (h.pasteMate_right b c).1 hc with ⟨b', hb, -⟩ | ⟨a, ha, -⟩
    · rw [hm] at hb; exact absurd hb (Option.some_ne_none _).symm
    · exact hn ⟨a, ha⟩

/-- **The pasted system.** -/
def paste (h : CanPaste T₁ T₂ j₁ j₂ B) : TetraSystem W B where
  card := T₁.card + T₂.card
  cell := Fin.addCases (fun t => j₁.comp (T₁.cell t)) fun t => j₂.comp (T₂.cell t)
  positive := Fin.addCases T₁.positive T₂.positive
  mate := pasteMate T₁ T₂ j₁ j₂
  mate_symm c d e := by
    rcases left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases (h.pasteMate_left a d).1 e with ⟨a', ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact (h.pasteMate_left a' _).2 (Or.inl ⟨a, T₁.mate_symm _ _ ha, rfl⟩)
      · exact (h.pasteMate_right b _).2 (Or.inr ⟨a, hb, rfl⟩)
    · rcases (h.pasteMate_right b d).1 e with ⟨b', hb, rfl⟩ | ⟨a, ha, rfl⟩
      · exact (h.pasteMate_right b' _).2 (Or.inl ⟨b, T₂.mate_symm _ _ hb, rfl⟩)
      · exact (h.pasteMate_left a _).2 (Or.inr ⟨b, ha, rfl⟩)
  mate_ne c e := by
    rcases left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases (h.pasteMate_left a _).1 e with ⟨a', ha, e'⟩ | ⟨b, -, e'⟩
      · exact T₁.mate_ne a (left_injective e' ▸ ha)
      · exact left_ne_right a b e'
    · rcases (h.pasteMate_right b _).1 e with ⟨b', hb, e'⟩ | ⟨a, -, e'⟩
      · exact T₂.mate_ne b (right_injective e' ▸ hb)
      · exact left_ne_right a b e'.symm
  cell_face c d e q := by
    rcases left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases (h.pasteMate_left a d).1 e with ⟨a', ha, rfl⟩ | ⟨b, hb, rfl⟩
      · simpa [left] using congrArg j₁ (T₁.cell_face a a' ha q)
      · simpa [left, right] using hb.2.2.2 q
    · rcases (h.pasteMate_right b d).1 e with ⟨b', hb, rfl⟩ | ⟨a, ha, rfl⟩
      · simpa [right] using congrArg j₂ (T₂.cell_face b b' hb q)
      · simpa [left, right] using (ha.2.2.2 q).symm
  direction c d e := by
    rcases left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases (h.pasteMate_left a d).1 e with ⟨a', ha, rfl⟩ | ⟨b, hb, rfl⟩
      · simpa [left] using T₁.direction a a' ha
      · simpa [left, right, outgoing] using hb.2.2.1
    · rcases (h.pasteMate_right b d).1 e with ⟨b', hb, rfl⟩ | ⟨a, ha, rfl⟩
      · simpa [right] using T₂.direction b b' hb
      · simpa [left, right, outgoing] using ha.symm.2.2.1
  cell_injective t t' y y' hy e := by
    induction t using Fin.addCases with
    | left t =>
      induction t' using Fin.addCases with
      | left t' =>
        simp only [Fin.addCases_left, ContinuousMap.comp_apply] at e
        rcases T₁.cell_injective t t' y y' hy (h.injective₁ e) with
          ⟨rfl, rfl⟩ | ⟨j, j', hm, hj, hj', hc⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨j, j', (h.pasteMate_left (t, j) _).2 (Or.inl ⟨_, hm, rfl⟩), hj, hj', hc⟩
      | right t' =>
        simp only [Fin.addCases_left, Fin.addCases_right, ContinuousMap.comp_apply] at e
        obtain ⟨j, b, q, hp, rfl, hz⟩ := h.exists_pair hy e
        have hc : (Finset.univ.filter fun i => stdSimplex.map b.2.succAbove q i = 0).card ≤ 1 :=
          card_zero_le_one_face hy
        rcases T₂.cell_injective b.1 t' _ y' hc hz.symm with ⟨rfl, rfl⟩ | ⟨l, l', hm, hl, -, -⟩
        · refine Or.inr ⟨j, b.2, (h.pasteMate_left (t, j) _).2 (Or.inr ⟨b, hp, rfl⟩),
            stdSimplex.map_succAbove_apply_self j q, stdSimplex.map_succAbove_apply_self b.2 q,
            fun i => (stdSimplex.map_succAbove_apply j q i).trans
              (stdSimplex.map_succAbove_apply b.2 q i).symm⟩
        · obtain rfl := Finset.card_le_one.1 hc l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)
            b.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self b.2 q⟩)
          rw [hp.2.1] at hm
          exact absurd hm (Option.some_ne_none _).symm
    | right t =>
      induction t' using Fin.addCases with
      | right t' =>
        simp only [Fin.addCases_right, ContinuousMap.comp_apply] at e
        rcases T₂.cell_injective t t' y y' hy (h.injective₂ e) with
          ⟨rfl, rfl⟩ | ⟨j, j', hm, hj, hj', hc⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨j, j', (h.pasteMate_right (t, j) _).2 (Or.inl ⟨_, hm, rfl⟩), hj, hj', hc⟩
      | left t' =>
        simp only [Fin.addCases_left, Fin.addCases_right, ContinuousMap.comp_apply] at e
        obtain ⟨j, a, q, hp, rfl, hz⟩ := h.symm.exists_pair hy e
        have hc : (Finset.univ.filter fun i => stdSimplex.map a.2.succAbove q i = 0).card ≤ 1 :=
          card_zero_le_one_face hy
        rcases T₁.cell_injective a.1 t' _ y' hc hz.symm with ⟨rfl, rfl⟩ | ⟨l, l', hm, hl, -, -⟩
        · refine Or.inr ⟨j, a.2, (h.pasteMate_right (t, j) _).2 (Or.inr ⟨a, hp.symm, rfl⟩),
            stdSimplex.map_succAbove_apply_self j q, stdSimplex.map_succAbove_apply_self a.2 q,
            fun i => (stdSimplex.map_succAbove_apply j q i).trans
              (stdSimplex.map_succAbove_apply a.2 q i).symm⟩
        · obtain rfl := Finset.card_le_one.1 hc l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)
            a.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self a.2 q⟩)
          rw [hp.2.1] at hm
          exact absurd hm (Option.some_ne_none _).symm
  cell_surjective z := by
    rcases (h.cover ▸ mem_univ z : z ∈ range j₁ ∪ range j₂) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨t, y, rfl⟩ := T₁.cell_surjective x
      exact ⟨Fin.castAdd _ t, y, by simp⟩
    · obtain ⟨t, y, rfl⟩ := T₂.cell_surjective x
      exact ⟨Fin.natAdd _ t, y, by simp⟩
  mem_boundary t y hy := by
    induction t using Fin.addCases with
    | left t =>
      simp only [Fin.addCases_left, ContinuousMap.comp_apply, h.mem_iff hy]
      exact exists_congr fun j => and_congr_right fun _ => (h.pasteMate_left_eq_none (t, j)).symm
    | right t =>
      simp only [Fin.addCases_right, ContinuousMap.comp_apply, h.symm.mem_iff hy]
      refine exists_congr fun j => and_congr_right fun _ => Iff.trans ?_
        (h.pasteMate_right_eq_none (t, j)).symm
      exact and_congr_right fun _ => not_congr
        ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

variable (h : CanPaste T₁ T₂ j₁ j₂ B)

theorem outgoing_paste_left (a : Fin T₁.card × Fin 4) :
    h.paste.outgoing (left T₁ T₂ a) = T₁.outgoing a := by
  simp [paste, outgoing, left]

theorem outgoing_paste_right (b : Fin T₂.card × Fin 4) :
    h.paste.outgoing (right T₁ T₂ b) = T₂.outgoing b := by
  simp [paste, outgoing, right]

theorem chart_paste_left (t : Fin T₁.card) (p : ℝ × ℝ × ℝ) :
    h.paste.chart (Fin.castAdd T₂.card t) p = j₁ (T₁.chart t p) := by
  simp only [chart]
  split <;> simp [paste]

theorem chart_paste_right (t : Fin T₂.card) (p : ℝ × ℝ × ℝ) :
    h.paste.chart (Fin.natAdd T₁.card t) p = j₂ (T₂.chart t p) := by
  simp only [chart]
  split <;> simp [paste]

theorem legPoint_paste_left (a : Fin T₁.card × Fin 4) (s : ℝ) :
    h.paste.legPoint (left T₁ T₂ a) s = j₁ (T₁.legPoint a s) :=
  h.chart_paste_left _ _

theorem legPoint_paste_right (b : Fin T₂.card × Fin 4) (s : ℝ) :
    h.paste.legPoint (right T₁ T₂ b) s = j₂ (T₂.legPoint b s) :=
  h.chart_paste_right _ _

end CanPaste

end DefectTQFT.TetraSystem

end
