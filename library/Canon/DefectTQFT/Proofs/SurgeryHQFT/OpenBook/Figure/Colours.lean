/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.System

/-!
# The colours of the strands of a layering

A triangle of a stage has one lower face next to it, that of the next flip at the triangle or,
past the last one, that of the first flip at its image in the first stage.  It is glued to the
upper face of the flip before.  So objects at the faces that agree on glued faces colour the
strands through the triangles, with one colour between two flips and across the seam.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.nextFace`: the lower face next to a triangle.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.colour`: the colour of the strand through a triangle.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.partner_upperFace`,
  `DefectTQFT.SurgeryHQFT.OpenBook.Layering.partner_upperFace_closing`: the glued faces.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.colour_lowerFace`,
  `DefectTQFT.SurgeryHQFT.OpenBook.Layering.colour_upperFace`: the colours at the faces.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.colour_flips`: the colours across the seam.
-/

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)

/-- The lower face next to the triangle `i` of the stage `k`. -/
def nextFace (k : ℕ) (i : Fin L.size) : Fin L.flips × Fin 4 :=
  (L.exists_lower k i).choose

theorem nextFace_spec (k : ℕ) (i : Fin L.size) :
    L.AtFace k i (L.nextFace k i) ∧ L.IsLower (L.nextFace k i) :=
  (L.exists_lower k i).choose_spec

/-- A lower face next to a triangle is next to it also before, while the triangle is kept. -/
theorem atFace_of_keeps {j k : ℕ} {i : Fin L.size} {a : Fin L.flips × Fin 4} (hjk : j ≤ k)
    (hkeep : ∀ l : Fin L.flips, j ≤ l → (l : ℕ) < k → L.Keeps l i) (hl : L.IsLower a)
    (ha : L.AtFace k i a) : L.AtFace j i a := by
  have notUp : ∀ b, a.2 ≠ upperFace (L.order a.1) b := fun b e =>
    lowerFace_ne_upperFace _ _ _ (hl.choose_spec.symm.trans e)
  have join : ∀ l : Fin L.flips, j ≤ l → (k ≤ (l : ℕ) → L.Keeps l i) → L.Keeps l i := fun l h h' =>
    (lt_or_ge (l : ℕ) k).elim (hkeep l h) h'
  rcases ha with (⟨b, e, e', hk, hK⟩ | ⟨b, e, -⟩) | ⟨hK, ha⟩ | ⟨-, ⟨b, e, e', hk, -⟩ | ⟨b, e, -⟩⟩
  · exact Or.inl (Or.inl ⟨b, e, e', hjk.trans hk, fun l h h' => join l h fun h'' => hK l h'' h'⟩)
  · exact absurd e (notUp b)
  · exact Or.inr (Or.inl ⟨fun l h => join l h (hK l), ha⟩)
  · exact absurd a.1.isLt (not_lt.2 hk)
  · exact absurd e (notUp b)

/-- The next face is that of the next flip at the triangle. -/
theorem nextFace_eq {k : ℕ} (m : Fin L.flips) (b : Bool) (hkm : k ≤ m)
    (hkeep : ∀ l : Fin L.flips, k ≤ l → l < m → L.Keeps l (L.pair m b)) :
    L.nextFace k (L.pair m b) = (m, lowerFace (L.order m) b) :=
  L.atFace_unique (L.nextFace_spec _ _).1 (Or.inl (Or.inl ⟨b, rfl, rfl, hkm, hkeep⟩))
    (iff_of_true (L.nextFace_spec _ _).2 ⟨b, rfl⟩)

/-- The next face at the last stage is that at the image in the first. -/
theorem nextFace_flips (i : Fin L.size) :
    L.nextFace L.flips i = L.nextFace 0 (L.closing i) := by
  obtain ⟨ha, hl⟩ := L.nextFace_spec 0 (L.closing i)
  refine L.atFace_unique (L.nextFace_spec _ _).1 (Or.inr (Or.inl ⟨fun l h =>
    absurd l.isLt (not_lt.2 h), ?_⟩)) (iff_of_true (L.nextFace_spec _ _).2 hl)
  rcases ha with ha | ⟨hK, -⟩ | ⟨-, ⟨b, -, -, hk, -⟩ | ⟨b, e, -⟩⟩
  · exact ha
  · obtain ⟨l, hl⟩ := L.exists_not_keeps (L.closing i)
    exact absurd (hK l (Nat.zero_le _)) hl
  · exact absurd (L.nextFace 0 (L.closing i)).1.isLt (not_lt.2 hk)
  · exact absurd (hl.choose_spec.symm.trans e) (lowerFace_ne_upperFace _ _ _)

/-- **An upper face is glued to the next lower face** at its triangle. -/
theorem partner_upperFace_eq_nextFace {k : ℕ} (m : Fin L.flips) (b : Bool) (hmk : (m : ℕ) < k)
    (hkeep : ∀ l : Fin L.flips, m < l → (l : ℕ) < k → L.Keeps l (L.pair m b)) :
    L.partner (m, upperFace (L.order m) b) = L.nextFace k (L.pair m b) := by
  obtain ⟨-, hat, hiff⟩ := L.partner_spec (m, upperFace (L.order m) b)
  rw [stageOf_upperFace] at hat
  obtain ⟨ha, hl⟩ := L.nextFace_spec k (L.pair m b)
  refine L.atFace_unique hat
    (L.atFace_of_keeps (Nat.succ_le_of_lt hmk) (fun l h => hkeep l (Fin.lt_def.2 h)) hl ha)
    (iff_of_true (hiff.2 ?_) hl)
  rintro ⟨b', e⟩
  exact lowerFace_ne_upperFace _ _ _ e.symm

/-- An upper face is glued to the lower face of the next flip at its triangle. -/
theorem partner_upperFace {m m' : Fin L.flips} {b b' : Bool} (hlt : m < m')
    (he : L.pair m' b' = L.pair m b)
    (hkeep : ∀ l : Fin L.flips, m < l → l < m' → L.Keeps l (L.pair m b)) :
    L.partner (m, upperFace (L.order m) b) = (m', lowerFace (L.order m') b') := by
  rw [L.partner_upperFace_eq_nextFace m b (Fin.lt_def.1 hlt) hkeep, ← he,
    L.nextFace_eq m' b' le_rfl fun l h h' => absurd (Fin.lt_def.1 h') (not_lt.2 h)]

/-- The last upper face at a triangle is glued to the first lower face at its image. -/
theorem partner_upperFace_closing {m m' : Fin L.flips} {b b' : Bool}
    (he : L.pair m' b' = L.closing (L.pair m b))
    (hlast : ∀ l : Fin L.flips, m < l → L.Keeps l (L.pair m b))
    (hfirst : ∀ l : Fin L.flips, l < m' → L.Keeps l (L.pair m' b')) :
    L.partner (m, upperFace (L.order m) b) = (m', lowerFace (L.order m') b') := by
  rw [L.partner_upperFace_eq_nextFace m b m.isLt fun l h _ => hlast l h, L.nextFace_flips, ← he,
    L.nextFace_eq m' b' (Nat.zero_le _) fun l _ h => hfirst l h]

variable {C : Type*} (obj : Fin L.flips × Fin 4 → C)

/-- The colour of the strand through the triangle `i` of the stage `k`: the object at the next
lower face. -/
def colour (k : ℕ) (i : Fin L.size) : C :=
  obj (L.nextFace k i)

/-- **The colour at a lower face.** -/
theorem colour_lowerFace (k : ℕ) (m : Fin L.flips) (b : Bool) (hkm : k ≤ m.1)
    (h : ∀ p (hp : p < L.flips) b', k ≤ p → p < m.1 → L.pair ⟨p, hp⟩ b' ≠ L.pair m b) :
    obj (m, lowerFace (L.order m) b) = L.colour obj k (L.pair m b) :=
  congrArg obj (L.nextFace_eq m b hkm fun l h₁ h₂ b' => h l l.isLt b' h₁ h₂).symm

/-- **The colour at an upper face**, the objects at glued faces being equal. -/
theorem colour_upperFace (hobj : ∀ a, obj (L.partner a) = obj a) (k : ℕ) (m : Fin L.flips)
    (b : Bool) (hmk : m.1 < k)
    (h : ∀ p (hp : p < L.flips) b', m.1 < p → p < k → L.pair ⟨p, hp⟩ b' ≠ L.pair m b) :
    obj (m, upperFace (L.order m) b) = L.colour obj k (L.pair m b) :=
  (hobj _).symm.trans (congrArg obj
    (L.partner_upperFace_eq_nextFace m b hmk fun l h₁ h₂ b' => h l l.isLt b' h₁ h₂))

/-- **The colours across the seam.** -/
theorem colour_flips (i : Fin L.size) : L.colour obj L.flips i = L.colour obj 0 (L.closing i) :=
  congrArg obj (L.nextFace_flips i)

end DefectTQFT.SurgeryHQFT.OpenBook.Layering

end
