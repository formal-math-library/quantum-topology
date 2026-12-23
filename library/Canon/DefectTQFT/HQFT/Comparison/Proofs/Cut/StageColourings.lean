/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.System
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.StageColourings

/-!
# Colourings of the stages of a layering cut along triangles of the seam

A set `S` of triangles of the last stage cuts the seam of a layering: the faces of flips that
reach these triangles, from below or from above, are free.  A colour on every face that is the
same on the faces still glued is the same as a colour on every triangle of every stage that is
kept by the flips away from the triangle and carried by the closing outside `S`; the free faces
have the colours of the last stage on `S` and of the first stage on the image of `S`.

## Main definitions

* `FieldTheoryResults.CutBook.IsCutColouring`: the colourings of the stages.
* `FieldTheoryResults.CutBook.lastFace`, `FieldTheoryResults.CutBook.firstFace`: the free faces of a triangle of `S`.

## Main results

* `FieldTheoryResults.CutBook.isCut_iff`: the free faces are those of the triangles of `S`.
* `FieldTheoryResults.CutBook.sum_cutColourings`: a sum over the colourings of the faces is a product of
  steps between the stages with the ends on `S` left open.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FieldTheoryResults.CutBook

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) (S : Set (Fin L.size))

/-- A face next to a triangle, not through the seam at `S`. -/
def AtSide (k : ℕ) (i : Fin L.size) (a : Fin L.flips × Fin 4) : Prop :=
  L.AtStage k i a ∨
    ((∀ l : Fin L.flips, k ≤ l → L.Keeps l i) ∧ i ∉ S ∧ L.AtStage 0 (L.closing i) a) ∨
    ((∀ l : Fin L.flips, (l : ℕ) < k → L.Keeps l i) ∧ L.closing.symm i ∉ S ∧
      L.AtStage L.flips (L.closing.symm i) a)

variable {L S}

theorem AtSide.atFace {k : ℕ} {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (h : AtSide L S k i a) : L.AtFace k i a := by
  rcases h with h | ⟨hk, -, h⟩ | ⟨hk, -, h⟩
  exacts [Or.inl h, Or.inr (Or.inl ⟨hk, h⟩), Or.inr (Or.inr ⟨hk, h⟩)]

/-- A lower face next to a triangle is one of the next flip at it. -/
theorem atStage_lower {k : ℕ} {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (h : L.AtStage k i a) (hl : L.IsLower a) :
    k ≤ a.1 ∧ (L.stageOf a).2 = i ∧ ¬ L.Keeps a.1 i := by
  obtain ⟨j, l⟩ := a
  dsimp only [Layering.AtStage] at h
  rcases h with ⟨b, rfl, hb, hk, -⟩ | ⟨b, rfl, -⟩
  · refine ⟨hk, ?_, fun hK => hK b hb⟩
    rw [L.stageOf_lowerFace]
    exact hb
  · obtain ⟨b', hb'⟩ := hl
    exact absurd hb'.symm (lowerFace_ne_upperFace _ _ _)

/-- An upper face next to a triangle is one of the flip before at it. -/
theorem atStage_upper {k : ℕ} {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (h : L.AtStage k i a) (hl : ¬ L.IsLower a) :
    (a.1 : ℕ) < k ∧ (L.stageOf a).2 = i ∧ ¬ L.Keeps a.1 i := by
  obtain ⟨j, l⟩ := a
  dsimp only [Layering.AtStage] at h
  rcases h with ⟨b, rfl, -⟩ | ⟨b, rfl, hb, hk, -⟩
  · exact absurd ⟨b, rfl⟩ hl
  · refine ⟨hk, ?_, fun hK => hK b hb⟩
    rw [L.stageOf_upperFace]
    exact hb

variable (L S)

/-- Every triangle is next to a face of its own side of the seam. -/
theorem exists_atStage (k : ℕ) (i : Fin L.size) : ∃ a, L.AtStage k i a := by
  obtain ⟨a, ha, hal⟩ := L.exists_lower k i
  obtain ⟨c, hc, hcl⟩ := L.exists_upper k i
  rcases ha with ha | ⟨hK, -⟩ | ⟨-, ha⟩
  · exact ⟨a, ha⟩
  · rcases hc with hc | ⟨-, hc⟩ | ⟨hK', -⟩
    · exact ⟨c, hc⟩
    · exact absurd (atStage_upper hc hcl).1 (Nat.not_lt_zero _)
    · obtain ⟨l, hl⟩ := L.exists_not_keeps i
      exact absurd ((le_or_gt k (l : ℕ)).elim (hK l) (hK' l)) hl
  · exact absurd (atStage_lower ha hal).1 (not_le.2 a.1.isLt)

/-- A face next to a triangle on its own side of the seam. -/
def sideFace (k : ℕ) (i : Fin L.size) : Fin L.flips × Fin 4 :=
  (exists_atStage L k i).choose

theorem atStage_sideFace (k : ℕ) (i : Fin L.size) : L.AtStage k i (sideFace L k i) :=
  (exists_atStage L k i).choose_spec

theorem atSide_stageOf (a : Fin L.flips × Fin 4) :
    AtSide L S (L.stageOf a).1 (L.stageOf a).2 a := by
  obtain ⟨j, l⟩ := a
  rcases eq_lowerFace_or_eq_upperFace (L.order j) l with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [L.stageOf_lowerFace]
    exact Or.inl (Or.inl ⟨b, rfl, rfl, le_rfl, fun l h₁ h₂ => absurd h₂ (not_lt.2 h₁)⟩)
  · rw [L.stageOf_upperFace]
    exact Or.inl (Or.inr ⟨b, rfl, rfl, Nat.lt_succ_self _, fun l h₁ h₂ =>
      absurd h₁ (not_lt.2 (Nat.lt_succ_iff.1 h₂))⟩)

variable {L S}

/-- A face on the same side of the seam stays so at the next stage of a kept triangle. -/
theorem AtSide.succ {k : Fin L.flips} {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (h : AtSide L S (k : ℕ) i a) (hk : L.Keeps k i) : AtSide L S ((k : ℕ) + 1) i a := by
  rcases h with (⟨b, e, hb, hka, hK⟩ | ⟨b, e, hb, hak, hK⟩) | ⟨hK, hi, h⟩ | ⟨hK, hi, h⟩
  · refine Or.inl (Or.inl ⟨b, e, hb, ?_, fun l h₁ h₂ => hK l (by omega) h₂⟩)
    rcases hka.lt_or_eq with h | h
    · exact h
    · exact absurd (Fin.ext h : k = a.1) fun e' => (e' ▸ hk) b hb
  · refine Or.inl (Or.inr ⟨b, e, hb, by omega, fun l h₁ h₂ => ?_⟩)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h₂ with h | h
    · exact hK l h₁ h
    · obtain rfl : l = k := Fin.ext h
      exact hk
  · exact Or.inr (Or.inl ⟨fun l hl => hK l (by omega), hi, h⟩)
  · refine Or.inr (Or.inr ⟨fun l hl => ?_, hi, h⟩)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
    · exact hK l h
    · obtain rfl : l = k := Fin.ext h
      exact hk

/-- A lower and an upper face on one side of the seam at a triangle are not free. -/
theorem not_isCut_of_atSide {k : ℕ} {i : Fin L.size} {a b : Fin L.flips × Fin 4}
    (ha : AtSide L S k i a) (hb : AtSide L S k i b) (hab : ¬ (L.IsLower a ↔ L.IsLower b)) :
    ¬ L.IsCut S b := by
  rintro (⟨hl, hK, hS⟩ | ⟨hl, hK, hS⟩)
  · have hla : ¬ L.IsLower a := fun h => hab (iff_of_true h hl)
    rcases hb with hb | ⟨-, hi, hb⟩ | ⟨-, -, hb⟩
    · obtain ⟨hkb, e, -⟩ := atStage_lower hb hl
      rw [e] at hK hS
      rcases ha with ha | ⟨-, -, ha⟩ | ⟨-, hn, -⟩
      · obtain ⟨hak, -, hn⟩ := atStage_upper ha hla
        exact hn (hK a.1 (by omega))
      · exact absurd (atStage_upper ha hla).1 (Nat.not_lt_zero _)
      · exact hn hS
    · rw [(atStage_lower hb hl).2.1, L.closing.symm_apply_apply] at hS
      exact hi hS
    · exact absurd (atStage_lower hb hl).1 (not_le.2 b.1.isLt)
  · have hla : L.IsLower a := by_contra fun h => hab (iff_of_false h hl)
    rcases hb with hb | ⟨-, -, hb⟩ | ⟨-, hi, hb⟩
    · obtain ⟨hbk, e, -⟩ := atStage_upper hb hl
      rw [e] at hK hS
      rcases ha with ha | ⟨-, hn, -⟩ | ⟨-, -, ha⟩
      · obtain ⟨hka, -, hn⟩ := atStage_lower ha hla
        exact hn (hK a.1 (Fin.lt_def.2 (by omega)))
      · exact hn hS
      · exact absurd (atStage_lower ha hla).1 (not_le.2 a.1.isLt)
    · exact absurd (atStage_upper hb hl).1 (Nat.not_lt_zero _)
    · rw [(atStage_upper hb hl).2.1] at hS
      exact hi hS

/-- A glued face is on the same side of the seam. -/
theorem atSide_partner {a : Fin L.flips × Fin 4} (ha : ¬ L.IsCut S a) :
    AtSide L S (L.stageOf a).1 (L.stageOf a).2 (L.partner a) := by
  rcases (L.partner_spec a).2.1 with h | ⟨hK, h⟩ | ⟨hK, h⟩
  · exact Or.inl h
  · obtain ⟨j, l⟩ := a
    rcases eq_lowerFace_or_eq_upperFace (L.order j) l with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [L.stageOf_lowerFace] at hK
      exact absurd rfl (hK j le_rfl b)
    · refine Or.inr (Or.inl ⟨hK, fun hi => ha (Or.inr ⟨?_, fun l h => hK l ?_, hi⟩), h⟩)
      · rintro ⟨b', e⟩
        exact lowerFace_ne_upperFace _ _ _ e.symm
      · rw [L.stageOf_upperFace]
        exact Fin.lt_def.1 h
  · obtain ⟨j, l⟩ := a
    rcases eq_lowerFace_or_eq_upperFace (L.order j) l with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · refine Or.inr (Or.inr ⟨hK, fun hi => ha (Or.inl ⟨⟨b, rfl⟩, fun l h => hK l ?_, hi⟩), h⟩)
      rw [L.stageOf_lowerFace]
      exact h
    · simp only [L.stageOf_upperFace] at hK
      exact absurd rfl (hK j (Nat.lt_succ_self _) b)

variable (L S)

/-- The free face under a triangle of the last stage. -/
def lastFace (i : Fin L.size) : Fin L.flips × Fin 4 :=
  sideFace L L.flips i

/-- The free face above the image in the first stage of a triangle of the last one. -/
def firstFace (i : Fin L.size) : Fin L.flips × Fin 4 :=
  sideFace L 0 (L.closing i)

/-- **The free faces are those of the triangles of `S`**. -/
theorem isCut_iff (a : Fin L.flips × Fin 4) :
    L.IsCut S a ↔ ∃ i ∈ S, a = lastFace L i ∨ a = firstFace L i := by
  constructor
  · rintro (⟨hl, hK, hS⟩ | ⟨hl, hK, hS⟩)
    · refine ⟨_, hS, Or.inr ?_⟩
      rw [firstFace, L.closing.apply_symm_apply]
      set i := (L.stageOf a).2 with hi
      obtain ⟨b, e⟩ := hl
      have hsa : L.stageOf a = ((a.1 : ℕ), L.pair a.1 b) := by
        rw [show a = (a.1, lowerFace (L.order a.1) b) from Prod.ext rfl e, L.stageOf_lowerFace]
      have hb : L.pair a.1 b = i := by rw [hi, hsa]
      have h0 : L.AtStage 0 i a :=
        Or.inl ⟨b, e, hb, Nat.zero_le _, fun l _ h => hK l (Fin.lt_def.1 h)⟩
      have h1 := atStage_sideFace L 0 i
      have hl1 : L.IsLower (sideFace L 0 i) :=
        by_contra fun h => Nat.not_lt_zero _ (atStage_upper h1 h).1
      exact L.atFace_unique (Or.inl h0) (Or.inl h1) (iff_of_true ⟨b, e⟩ hl1)
    · refine ⟨_, hS, Or.inl ?_⟩
      rw [lastFace]
      set i := (L.stageOf a).2 with hi
      obtain ⟨b, e⟩ : ∃ b, a.2 = upperFace (L.order a.1) b :=
        (eq_lowerFace_or_eq_upperFace _ _).resolve_left hl
      have hsa : L.stageOf a = ((a.1 : ℕ) + 1, L.pair a.1 b) := by
        rw [show a = (a.1, upperFace (L.order a.1) b) from Prod.ext rfl e, L.stageOf_upperFace]
      have hb : L.pair a.1 b = i := by rw [hi, hsa]
      have h0 : L.AtStage L.flips i a :=
        Or.inr ⟨b, e, hb, a.1.isLt, fun l h _ => hK l h⟩
      have h1 := atStage_sideFace L L.flips i
      have hl1 : ¬ L.IsLower (sideFace L L.flips i) :=
        fun h => absurd (atStage_lower h1 h).1 (not_le.2 (sideFace L L.flips i).1.isLt)
      exact L.atFace_unique (Or.inl h0) (Or.inl h1) (iff_of_false hl hl1)
  · rintro ⟨i, hi, rfl | rfl⟩
    · have h1 : L.AtStage L.flips i (lastFace L i) := atStage_sideFace L L.flips i
      set a := lastFace L i with ha
      have hl : ¬ L.IsLower a := fun h => absurd (atStage_lower h1 h).1 (not_le.2 a.1.isLt)
      obtain ⟨-, e, -⟩ := atStage_upper h1 hl
      rcases h1 with ⟨b, hb, -⟩ | ⟨b, -, -, -, hK⟩
      · exact absurd ⟨b, hb⟩ hl
      · exact Or.inr ⟨hl, fun l h => e.symm ▸ hK l h l.isLt, e.symm ▸ hi⟩
    · have h1 : L.AtStage 0 (L.closing i) (firstFace L i) := atStage_sideFace L 0 (L.closing i)
      set a := firstFace L i with ha
      have hl : L.IsLower a := by_contra fun h => Nat.not_lt_zero _ (atStage_upper h1 h).1
      obtain ⟨-, e, -⟩ := atStage_lower h1 hl
      rcases h1 with ⟨b, -, -, -, hK⟩ | ⟨b, -, -, hk, -⟩
      · refine Or.inl ⟨hl, fun l h => e.symm ▸ hK l (Nat.zero_le _) (Fin.lt_def.2 h), ?_⟩
        rw [e, L.closing.symm_apply_apply]
        exact hi
      · exact absurd hk (Nat.not_lt_zero _)

variable {α : Type*}

/-- A colouring of the stages of a cut layering: a flip keeps the colours of the other triangles,
and the closing carries the last stage to the first outside `S`. -/
def IsCutColouring (c : Fin (L.flips + 1) → Fin L.size → α) : Prop :=
  (∀ (k : Fin L.flips) i, L.Keeps k i → c k.succ i = c k.castSucc i) ∧
    ∀ i, i ∉ S → c (Fin.last L.flips) i = c 0 (L.closing i)

/-- The colours of the stages of a colouring of the faces. -/
def toStages (φ : Fin L.flips × Fin 4 → α) (k : Fin (L.flips + 1)) (i : Fin L.size) : α :=
  φ (sideFace L k i)

variable {L S}

/-- Colours kept between two stages while the triangle is. -/
theorem eq_of_keeps {c : Fin (L.flips + 1) → Fin L.size → α}
    (hc : ∀ (k : Fin L.flips) i, L.Keeps k i → c k.succ i = c k.castSucc i) {i : Fin L.size}
    {j k : Fin (L.flips + 1)} (hjk : j ≤ k)
    (hkeep : ∀ l : Fin L.flips, (j : ℕ) ≤ l → (l : ℕ) < k → L.Keeps l i) : c k i = c j i := by
  suffices key : ∀ m, ∀ hm : m < L.flips + 1, (j : ℕ) ≤ m →
      (∀ l : Fin L.flips, (j : ℕ) ≤ l → (l : ℕ) < m → L.Keeps l i) → c ⟨m, hm⟩ i = c j i from
    key k k.isLt hjk hkeep
  intro m hm hle
  induction m, hle using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ m hle ih =>
    intro hK
    exact (hc ⟨m, Nat.lt_of_succ_lt_succ hm⟩ i (hK _ hle (Nat.lt_succ_self m))).trans
      (ih (Nat.lt_of_succ_lt hm) fun l h₁ h₂ => hK l h₁ (Nat.lt_succ_of_lt h₂))

/-- **The colour of a face** is that of the triangles next to it on its side of the seam. -/
theorem ofStages_atSide {c : Fin (L.flips + 1) → Fin L.size → α} (hc : IsCutColouring L S c)
    {k : Fin (L.flips + 1)} {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : AtSide L S (k : ℕ) i a) : L.ofStages c a = c k i := by
  have stage : ∀ {k : Fin (L.flips + 1)} {i : Fin L.size}, L.AtStage k i a →
      L.ofStages c a = c k i := by
    obtain ⟨j, l⟩ := a
    intro k i h
    dsimp only [Layering.AtStage] at h
    rcases h with ⟨b, rfl, rfl, hkj, hK⟩ | ⟨b, rfl, rfl, hjk, hK⟩
    · simp only [Layering.ofStages, Layering.faceStage, L.stageOf_lowerFace]
      exact eq_of_keeps hc.1 hkj fun l h₁ h₂ => hK l h₁ h₂
    · simp only [Layering.ofStages, Layering.faceStage, L.stageOf_upperFace]
      exact (eq_of_keeps hc.1 (j := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (Nat.succ_le_of_lt hjk) fun l h₁ h₂ => hK l (Fin.lt_def.2 h₁) h₂).symm
  rcases ha with ha | ⟨hK, hi, ha⟩ | ⟨hK, hi, ha⟩
  · exact stage ha
  · rw [stage (k := 0) ha, ← hc.2 i hi, eq_of_keeps hc.1 (Fin.le_last k) fun l h _ => hK l h]
  · rw [stage (k := Fin.last _) ha, hc.2 _ hi, L.closing.apply_symm_apply]
    exact (eq_of_keeps hc.1 (Fin.zero_le k) fun l _ h => hK l h).symm

variable (L S)

/-- Glued faces that are not free have one colour. -/
def AgreesOffCut (φ : Fin L.flips × Fin 4 → α) : Prop :=
  ∀ a, ¬ L.IsCut S a → φ (L.partner a) = φ a

variable {L S}

theorem agreesOffCut_ofStages {c : Fin (L.flips + 1) → Fin L.size → α}
    (hc : IsCutColouring L S c) : AgreesOffCut L S (L.ofStages c) := fun a ha =>
  (ofStages_atSide hc (k := (L.faceStage a).1) (atSide_partner ha)).trans
    (ofStages_atSide hc (k := (L.faceStage a).1) (atSide_stageOf L S a)).symm

variable {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

include hf in
/-- The faces on one side of the seam at a triangle have one colour. -/
theorem eq_of_atSide {φ : Fin L.flips × Fin 4 → α} (hφ : AgreesOffCut L S φ) {k : ℕ}
    (hk : k ≤ L.flips) {i : Fin L.size} {a b : Fin L.flips × Fin 4} (ha : AtSide L S k i a)
    (hb : AtSide L S k i b) : φ a = φ b := by
  by_cases hab : L.IsLower a ↔ L.IsLower b
  · rw [L.atFace_unique ha.atFace hb.atFace hab]
  · rcases L.eq_or_eq_partner hf hk ha.atFace hb.atFace with e | e
    · rw [e]
    · rw [e]
      exact hφ b (not_isCut_of_atSide ha hb hab)

include hf in
theorem isCutColouring_toStages {φ : Fin L.flips × Fin 4 → α} (hφ : AgreesOffCut L S φ) :
    IsCutColouring L S (toStages L φ) := by
  refine ⟨fun k i hk => ?_, fun i hi => ?_⟩
  · exact eq_of_atSide hf hφ (k := (k : ℕ) + 1) k.isLt (Or.inl (atStage_sideFace L _ i))
      (AtSide.succ (Or.inl (atStage_sideFace L _ i)) hk)
  · refine eq_of_atSide hf hφ (k := 0) (i := L.closing i) (Nat.zero_le _)
      (Or.inr (Or.inr ⟨fun l h => absurd h (Nat.not_lt_zero _), ?_, ?_⟩))
      (Or.inl (atStage_sideFace L _ _))
    · rwa [L.closing.symm_apply_apply]
    · rw [L.closing.symm_apply_apply]
      exact atStage_sideFace L _ i

include hf in
/-- **Colourings of the faces equal on the glued faces are colourings of the stages.** -/
def cutEquiv : {φ : Fin L.flips × Fin 4 → α // AgreesOffCut L S φ} ≃
    {c : Fin (L.flips + 1) → Fin L.size → α // IsCutColouring L S c} where
  toFun φ := ⟨toStages L φ.1, isCutColouring_toStages hf φ.2⟩
  invFun c := ⟨L.ofStages c.1, agreesOffCut_ofStages c.2⟩
  left_inv φ := Subtype.ext <| funext fun a =>
    eq_of_atSide hf φ.2 (L.stageOf_le a) (Or.inl (atStage_sideFace L _ _))
      (atSide_stageOf L S a)
  right_inv c := Subtype.ext <| funext fun _ => funext fun _ =>
    ofStages_atSide c.2 (Or.inl (atStage_sideFace L _ _))

theorem ofStages_lastFace {c : Fin (L.flips + 1) → Fin L.size → α} (hc : IsCutColouring L S c)
    (i : Fin L.size) : L.ofStages c (lastFace L i) = c (Fin.last L.flips) i :=
  ofStages_atSide hc (k := Fin.last L.flips) (Or.inl (atStage_sideFace L _ i))

theorem ofStages_firstFace {c : Fin (L.flips + 1) → Fin L.size → α} (hc : IsCutColouring L S c)
    (i : Fin L.size) : L.ofStages c (firstFace L i) = c 0 (L.closing i) :=
  ofStages_atSide hc (k := 0) (Or.inl (atStage_sideFace L _ (L.closing i)))

variable {R : Type*} [CommSemiring R]

open scoped Classical in
include hf in
/-- **A sum over the colourings of the faces of a cut layering is a product of steps**: colours
equal on glued faces, weighted by a function of the colours of the free faces, give the products
of the steps of the flips, weighted by the colours of the two ends on `S`. -/
theorem sum_cutColourings (A : Fin (L.flips + 1) → Fin L.size → Finset α)
    (hA : ∀ k i a, AtSide L S ((k : Fin (L.flips + 1)) : ℕ) i a →
      A k i = A (L.faceStage a).1 (L.faceStage a).2)
    (F : Fin L.flips → (Fin 4 → α) → R) (Ψ : (S → α) → (S → α) → R) :
    ∑ φ ∈ (Fintype.piFinset fun a => A (L.faceStage a).1 (L.faceStage a).2).filter
        (AgreesOffCut L S),
      Ψ (fun i => φ (lastFace L i)) (fun i => φ (firstFace L i)) *
        ∏ k, F k (fun j => φ (k, j)) =
    ∑ c ∈ (Fintype.piFinset fun k => Fintype.piFinset (A k)).filter
        (fun c => ∀ i, i ∉ S → c (Fin.last L.flips) i = c 0 (L.closing i)),
      Ψ (fun i => c (Fin.last L.flips) i) (fun i => c 0 (L.closing i)) *
        ∏ k, L.transfer F k (c k.castSucc) (c k.succ) := by
  have hcol : ∀ c : Fin (L.flips + 1) → Fin L.size → α,
      (∀ i, i ∉ S → c (Fin.last L.flips) i = c 0 (L.closing i)) →
      Ψ (fun i => c (Fin.last L.flips) i) (fun i => c 0 (L.closing i)) *
        ∏ k, L.transfer F k (c k.castSucc) (c k.succ) ≠ 0 → IsCutColouring L S c :=
    fun c hc h0 => ⟨fun k i hk => by
      by_contra h
      exact h0 (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k)
        (if_neg fun h' => h (h' i hk)))), hc⟩
  refine (Finset.sum_bij_ne_zero (fun c _ _ => L.ofStages c) ?_ ?_ ?_ ?_).symm
  · intro c hc hne
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hc ⊢
    exact ⟨fun a => hc.1 _ _, agreesOffCut_ofStages (hcol c hc.2 hne)⟩
  · intro c hc hne c' hc' hne' e
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hc hc'
    exact congrArg Subtype.val ((cutEquiv hf (α := α) (S := S)).symm.injective
      (a₁ := ⟨c, hcol c hc.2 hne⟩) (a₂ := ⟨c', hcol c' hc'.2 hne'⟩) (Subtype.ext e))
  · intro φ hφ hne
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hφ
    have hc := isCutColouring_toStages hf hφ.2
    have he : L.ofStages (toStages L φ) = φ :=
      congrArg Subtype.val ((cutEquiv hf).symm_apply_apply ⟨φ, hφ.2⟩)
    refine ⟨toStages L φ, ?_, ?_, he⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun k i => hA k i _ (Or.inl (atStage_sideFace L _ i)) ▸ hφ.1 _, hc.2⟩
    · convert hne using 1
      refine congrArg₂ (· * ·) (congrArg₂ Ψ (funext fun i => ?_) (funext fun i => ?_))
        (Finset.prod_congr rfl fun k _ => ?_)
      · rfl
      · rfl
      · rw [Layering.transfer, if_pos (hc.1 k)]
        exact congrArg (F k) (funext fun j =>
          (L.ofStages_flip _ k j).symm.trans (congrFun he (k, j)))
  · intro c hc hne
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hc
    have hc' := hcol c hc.2 hne
    refine congrArg₂ (· * ·) (congrArg₂ Ψ (funext fun i => ?_) (funext fun i => ?_))
      (Finset.prod_congr rfl fun k _ => ?_)
    · exact (ofStages_lastFace hc' i).symm
    · exact (ofStages_firstFace hc' i).symm
    · rw [Layering.transfer, if_pos (hc'.1 k)]
      exact congrArg (F k) (funext fun j => (L.ofStages_flip c k j).symm)

end FieldTheoryResults.CutBook

end
