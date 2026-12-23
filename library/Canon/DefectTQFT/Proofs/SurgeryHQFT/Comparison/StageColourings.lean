/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Colours
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Colourings of the stages of a layering

A colour on every face of the tetrahedra of a layering that is the same on glued faces is the same
as a colour on every triangle of every stage that is kept by the flips away from the triangle and
carried by the closing.  So a sum over the colourings of the faces, of products over the
tetrahedra, is the trace of a product of one transfer step for each flip.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsStageColouring`: the colourings of the stages.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.stageEquiv`: the equivalence.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.transfer`: the step of a flip.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.sum_faceColourings`: the trace.
-/

open Set Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

include hf in
/-- A face next to a triangle is next to every triangle with the same open points. -/
theorem atFace_of_stagePoint_eq {k k' : ℕ} (hk : k ≤ L.flips) (hk' : k' ≤ L.flips)
    {i i' : Fin L.size} {a : Fin L.flips × Fin 4} (ha : L.AtFace k i a)
    (h : ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
      L.stagePoint f k i q = L.stagePoint f k' i' q) : L.AtFace k' i' a := by
  obtain ⟨q, hq⟩ := exists_pos_simplex
  obtain ⟨a', ha', hj, hy⟩ :=
    L.exists_atFace hf hk' hq ((L.stagePoint_atFace hf hk ha hq).trans (h q hq))
  obtain rfl : a = a' := Prod.ext hj.symm (face_eq_face hq hy).1
  exact ha'

include hf in
/-- Two faces next to one triangle are equal or glued. -/
theorem eq_or_eq_partner {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size}
    {a b : Fin L.flips × Fin 4} (ha : L.AtFace k i a) (hb : L.AtFace k i b) :
    a = b ∨ a = L.partner b := by
  have ha' := L.atFace_of_stagePoint_eq hf hk (L.stageOf_le b) ha fun q hq =>
    (L.stagePoint_atFace hf hk hb hq).symm.trans
      (L.stagePoint_atFace hf (L.stageOf_le b) (L.atFace_stageOf b) hq)
  obtain ⟨-, hp, hl⟩ := L.partner_spec b
  by_cases h : L.IsLower a ↔ L.IsLower b
  · exact Or.inl (L.atFace_unique ha' (L.atFace_stageOf b) h)
  · exact Or.inr (L.atFace_unique ha' hp (by tauto))

/-- The stage and the triangle of a face. -/
def faceStage (a : Fin L.flips × Fin 4) : Fin (L.flips + 1) × Fin L.size :=
  (⟨(L.stageOf a).1, Nat.lt_succ_of_le (L.stageOf_le a)⟩, (L.stageOf a).2)

variable {α : Type*}

/-- A colouring of the stages: a flip keeps the colours of the other triangles, and the closing
carries the last stage to the first. -/
def IsStageColouring (S : Fin (L.flips + 1) → Fin L.size → α) : Prop :=
  (∀ (k : Fin L.flips) i, L.Keeps k i → S k.succ i = S k.castSucc i) ∧
    ∀ i, S (Fin.last L.flips) i = S 0 (L.closing i)

/-- The colours of the faces of a colouring of the stages. -/
def ofStages (S : Fin (L.flips + 1) → Fin L.size → α) (a : Fin L.flips × Fin 4) : α :=
  S (L.faceStage a).1 (L.faceStage a).2

/-- The colours of the stages of a colouring of the faces. -/
def toStages (φ : Fin L.flips × Fin 4 → α) (k : Fin (L.flips + 1)) (i : Fin L.size) : α :=
  φ (L.nextFace k i)

variable {L}

/-- A colouring is kept between two stages while its triangle is. -/
theorem IsStageColouring.eq_of_keeps {S : Fin (L.flips + 1) → Fin L.size → α}
    (hS : L.IsStageColouring S) {i : Fin L.size} {j k : Fin (L.flips + 1)} (hjk : j ≤ k)
    (hkeep : ∀ l : Fin L.flips, (j : ℕ) ≤ l → (l : ℕ) < k → L.Keeps l i) :
    S k i = S j i := by
  suffices key : ∀ m, ∀ hm : m < L.flips + 1, (j : ℕ) ≤ m →
      (∀ l : Fin L.flips, (j : ℕ) ≤ l → (l : ℕ) < m → L.Keeps l i) → S ⟨m, hm⟩ i = S j i from
    key k k.isLt hjk hkeep
  intro m
  induction m with
  | zero =>
    intro hm hle _
    exact congrArg (S · i) (Fin.ext (Nat.le_zero.1 hle).symm)
  | succ m ih =>
    intro hm hle hK
    rcases hle.lt_or_eq with h | h
    · exact (hS.1 ⟨m, by omega⟩ i (hK ⟨m, by omega⟩ (Nat.le_of_lt_succ h) (Nat.lt_succ_self m))).trans
        (ih (by omega) (by omega) fun l h₁ h₂ => hK l h₁ (by omega))
    · exact congrArg (S · i) (Fin.ext h.symm)

/-- **The colour of a face** is that of every triangle next to it. -/
theorem IsStageColouring.ofStages_atFace {S : Fin (L.flips + 1) → Fin L.size → α}
    (hS : L.IsStageColouring S) {k : Fin (L.flips + 1)} {i : Fin L.size}
    {a : Fin L.flips × Fin 4} (ha : L.AtFace k i a) : L.ofStages S a = S k i := by
  have stage : ∀ {k : Fin (L.flips + 1)} {i : Fin L.size}, L.AtStage k i a →
      L.ofStages S a = S k i := by
    obtain ⟨j, l⟩ := a
    intro k i h
    dsimp only [AtStage] at h
    rcases h with ⟨b, rfl, rfl, hkj, hkeep⟩ | ⟨b, rfl, rfl, hjk, hkeep⟩
    · simp only [ofStages, faceStage, stageOf_lowerFace]
      exact hS.eq_of_keeps hkj fun l h₁ h₂ => hkeep l h₁ h₂
    · simp only [ofStages, faceStage, stageOf_upperFace]
      exact (hS.eq_of_keeps (j := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (Nat.succ_le_of_lt hjk) fun l h₁ h₂ =>
        hkeep l (Fin.lt_def.2 h₁) h₂).symm
  rcases ha with ha | ⟨hkeep, ha⟩ | ⟨hkeep, ha⟩
  · exact stage ha
  · rw [stage (k := 0) ha, ← hS.2, hS.eq_of_keeps (Fin.le_last k) fun l h _ => hkeep l h]
  · rw [stage (k := Fin.last _) ha, hS.2, L.closing.apply_symm_apply]
    exact (hS.eq_of_keeps (Fin.zero_le k) fun l _ h => hkeep l h).symm

theorem IsStageColouring.ofStages_partner {S : Fin (L.flips + 1) → Fin L.size → α}
    (hS : L.IsStageColouring S) (a : Fin L.flips × Fin 4) :
    L.ofStages S (L.partner a) = L.ofStages S a :=
  hS.ofStages_atFace (k := (L.faceStage a).1) (L.partner_spec a).2.1

variable (L)

include hf in
/-- The colours of glued faces are those of all faces next to a triangle. -/
theorem eq_toStages {φ : Fin L.flips × Fin 4 → α} (hφ : ∀ a, φ (L.partner a) = φ a)
    {k : Fin (L.flips + 1)} {i : Fin L.size} {a : Fin L.flips × Fin 4} (ha : L.AtFace k i a) :
    φ a = L.toStages φ k i := by
  rcases L.eq_or_eq_partner hf (Nat.le_of_lt_succ k.isLt) ha (L.nextFace_spec k i).1 with e | e
  · exact congrArg φ e
  · rw [e, hφ]
    rfl

include hf in
theorem isStageColouring_toStages {φ : Fin L.flips × Fin 4 → α}
    (hφ : ∀ a, φ (L.partner a) = φ a) : L.IsStageColouring (L.toStages φ) := by
  refine ⟨fun k i hk => ?_, fun i => congrArg φ (L.nextFace_flips i)⟩
  exact (L.eq_toStages hf hφ (k := k.succ) (L.atFace_of_stagePoint_eq hf k.isLt.le k.isLt
    (L.nextFace_spec k i).1 fun q hq => L.stagePoint_eq_of_keeps f (Nat.le_succ _) k.isLt
      (fun l h₁ h₂ => by obtain rfl : l = k := Fin.ext (by omega); exact hk) hq)).symm

include hf in
/-- **Colourings of the faces equal on glued faces are colourings of the stages.** -/
def stageEquiv : {φ : Fin L.flips × Fin 4 → α // ∀ a, φ (L.partner a) = φ a} ≃
    {S : Fin (L.flips + 1) → Fin L.size → α // L.IsStageColouring S} where
  toFun φ := ⟨L.toStages φ.1, L.isStageColouring_toStages hf φ.2⟩
  invFun S := ⟨L.ofStages S.1, S.2.ofStages_partner⟩
  left_inv φ := Subtype.ext <| funext fun a =>
    (L.eq_toStages hf φ.2 (k := (L.faceStage a).1) (L.atFace_stageOf a)).symm
  right_inv S := Subtype.ext <| funext fun k => funext fun i =>
    S.2.ofStages_atFace (L.nextFace_spec k i).1

/-- The colours at the four faces of the tetrahedron of a flip between two stages. -/
def flipColours (k : Fin L.flips) (σ σ' : Fin L.size → α) (j : Fin 4) : α :=
  open scoped Classical in
  if L.IsLower (k, j) then σ (L.stageOf (k, j)).2 else σ' (L.stageOf (k, j)).2

theorem ofStages_flip (S : Fin (L.flips + 1) → Fin L.size → α) (k : Fin L.flips) (j : Fin 4) :
    L.ofStages S (k, j) = L.flipColours k (S k.castSucc) (S k.succ) j := by
  rcases eq_lowerFace_or_eq_upperFace (L.order k) j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [flipColours, if_pos ⟨b, rfl⟩]
    simp only [ofStages, faceStage, stageOf_lowerFace]
    rfl
  · rw [flipColours, if_neg fun ⟨b', e⟩ => lowerFace_ne_upperFace _ _ _ e.symm]
    simp only [ofStages, faceStage, stageOf_upperFace]
    rfl

variable {R : Type*} [CommSemiring R]

open scoped Classical in
/-- **The step of a flip**: the other triangles keep their colours, and the tetrahedron weighs by
the colours at its faces. -/
def transfer (F : Fin L.flips → (Fin 4 → α) → R) (k : Fin L.flips) (σ σ' : Fin L.size → α) : R :=
  if ∀ i, L.Keeps k i → σ' i = σ i then F k (L.flipColours k σ σ') else 0

open scoped Classical in
include hf in
/-- **A sum over the colourings of the faces is a trace of steps**: colours equal on glued faces,
in sets that are the same next to one triangle, give the closed product of the steps of the
flips. -/
theorem sum_faceColourings (A : Fin (L.flips + 1) → Fin L.size → Finset α)
    (hA : ∀ k i a, L.AtFace (k : Fin (L.flips + 1)) i a →
      A k i = A (L.faceStage a).1 (L.faceStage a).2)
    (F : Fin L.flips → (Fin 4 → α) → R) :
    ∑ φ ∈ (Fintype.piFinset fun a => A (L.faceStage a).1 (L.faceStage a).2).filter
        (fun φ => ∀ a, φ (L.partner a) = φ a),
      ∏ k, F k (fun j => φ (k, j)) =
    ∑ S ∈ (Fintype.piFinset fun k => Fintype.piFinset (A k)).filter
        (fun S => ∀ i, S (Fin.last L.flips) i = S 0 (L.closing i)),
      ∏ k, L.transfer F k (S k.castSucc) (S k.succ) := by
  refine (Finset.sum_bij_ne_zero (fun S _ _ => L.ofStages S) ?_ ?_ ?_ ?_).symm
  · intro S hS hne
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hS ⊢
    have hc : L.IsStageColouring S := ⟨fun k i hk => by
      by_contra h
      exact hne (Finset.prod_eq_zero (Finset.mem_univ k)
        (if_neg fun h' => h (h' i hk))), hS.2⟩
    exact ⟨fun a => hS.1 _ _, hc.ofStages_partner⟩
  · intro S hS hne S' hS' hne' e
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hS hS'
    have hc : ∀ T : Fin (L.flips + 1) → Fin L.size → α,
        (∀ i, T (Fin.last L.flips) i = T 0 (L.closing i)) →
        ∏ k, L.transfer F k (T k.castSucc) (T k.succ) ≠ 0 → L.IsStageColouring T :=
      fun T hT h0 => ⟨fun k i hk => by
        by_contra h
        exact h0 (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg fun h' => h (h' i hk))), hT⟩
    exact congrArg Subtype.val ((L.stageEquiv hf (α := α)).symm.injective
      (a₁ := ⟨S, hc S hS.2 hne⟩) (a₂ := ⟨S', hc S' hS'.2 hne'⟩) (Subtype.ext e))
  · intro φ hφ hne
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hφ
    have hc := L.isStageColouring_toStages hf hφ.2
    have he : L.ofStages (L.toStages φ) = φ :=
      congrArg Subtype.val ((L.stageEquiv hf).symm_apply_apply ⟨φ, hφ.2⟩)
    refine ⟨L.toStages φ, ?_, ?_, he⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun k i => hA k i _ (L.nextFace_spec k i).1 ▸ hφ.1 _, hc.2⟩
    · convert hne using 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [transfer, if_pos (hc.1 k)]
      exact congrArg (F k) (funext fun j =>
        (L.ofStages_flip _ k j).symm.trans (congrFun he (k, j)))
  · intro S hS hne
    refine Finset.prod_congr rfl fun k _ => ?_
    have h : ∀ i, L.Keeps k i → S k.succ i = S k.castSucc i := by
      by_contra h
      exact hne (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg h))
    rw [transfer, if_pos h]
    exact congrArg (F k) (funext fun j => (L.ofStages_flip S k j).symm)

end DefectTQFT.SurgeryHQFT.OpenBook.Layering

end
