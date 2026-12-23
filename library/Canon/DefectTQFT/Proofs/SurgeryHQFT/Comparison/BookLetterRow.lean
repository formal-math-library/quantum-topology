/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowLabels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookWindowTables
import Canon.Lemmas.StateSum.WindowLetter

/-!
# A letter on the vector of a row of an open book

A kernel on colourings of the row that carries the tree of the window before a crossing to the
trees after it carries the vectors of the rows along the letter, whichever way it is read.  The
colourings that the kernel reaches agree with the given one away from the window.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.startWindow`, `endWindow`: the window in the labels of
  a row that begins with it.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.rowVector_letterMap_false`,
  `rowVector_letterMap_true`: the two letters.
-/

open Function StateSum CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction
  TensorCat TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {m : ℕ} {J I₀ : Type*}

/-- The labels and states of the window before a crossing at the start of a row, with the side
`p` at its top left, `low` at its bottom left and the pairs `hl`, `hl'` at its slits. -/
def startWindow (p low : J) (hl hl' : J × J) (z : RowLabels J I₀) :
    WindowLabels J × (Fin 9 → J) × (Fin 10 → I₀) :=
  (⟨p, low, (z.slot 0).cut, hl.2, hl.1, (z.slot 1).nextLow, (z.slot 1).nextUp,
      (z.slot 1).upRight, hl'.2, hl'.1⟩,
    ![z.firstAcross, z.firstDown, z.firstUp, (z.slot 0).across, (z.slot 0).upRight,
      (z.slot 1).cut, (z.slot 0).nextLow, (z.slot 1).across, (z.slot 0).nextUp],
    ![z.state 1, z.state 0, (z.slot 0).state 1, (z.slot 0).state 0, (z.slot 0).state 3,
      (z.slot 0).state 2, (z.slot 1).state 1, (z.slot 1).state 0, (z.slot 1).state 3,
      (z.slot 1).state 2])

/-- The labels and states of the window after a crossing at the start of a row. -/
def endWindow (p low : J) (hl hl' : J × J) (z : RowLabels J I₀) :
    WindowLabels J × (Fin 9 → J) × (Fin 10 → I₀) :=
  (⟨p, low, (z.slot 1).cut, hl'.2, hl'.1, (z.slot 1).nextLow, (z.slot 1).nextUp,
      (z.slot 0).upRight, hl.2, hl.1⟩,
    ![z.firstDown, (z.slot 0).nextLow, z.firstAcross, (z.slot 0).across, (z.slot 0).cut,
      (z.slot 1).across, (z.slot 0).nextUp, (z.slot 1).upRight, z.firstUp],
    ![(z.slot 0).state 1, z.state 0, (z.slot 1).state 1, (z.slot 0).state 3, (z.slot 0).state 2,
      z.state 1, (z.slot 1).state 0, (z.slot 0).state 0, (z.slot 1).state 3, (z.slot 1).state 2])

/-- A slot is given by its fields. -/
theorem rowSlot_eta (s : RowSlot J I₀) :
    (⟨s.cut, s.upRight, s.across, s.nextUp, s.nextLow,
      ![s.state 0, s.state 1, s.state 2, s.state 3]⟩ : RowSlot J I₀) = s := by
  obtain ⟨_, _, _, _, _, st⟩ := s
  exact congrArg (RowSlot.mk _ _ _ _ _) (funext fun q => by fin_cases q <;> rfl)

/-- A row that begins at the bottom `low` is made of its window and the rest. -/
theorem windowStartLabels_startWindow (p : J) (hl hl' : J × J) (z : RowLabels J I₀) :
    windowStartLabels (startWindow p z.firstLow hl hl' z).1
      (startWindow p z.firstLow hl hl' z).2.1 (startWindow p z.firstLow hl hl' z).2.2
      z.tail.tail = z := by
  obtain ⟨_, _, _, _, s, q⟩ := z
  simp only [windowStartLabels, startWindow, RowLabels.tail, RowLabels.mk.injEq, Matrix.cons_val,
    true_and]
  refine ⟨funext fun l => ?_, funext fun i => by fin_cases i <;> rfl⟩
  match l with
  | 0 => exact rowSlot_eta (s 0)
  | 1 => exact rowSlot_eta (s 1)
  | l + 2 => rfl

/-- The same after a crossing. -/
theorem windowEndLabels_endWindow (p : J) (hl hl' : J × J) (z : RowLabels J I₀) :
    windowEndLabels (endWindow p z.firstLow hl hl' z).1
      (endWindow p z.firstLow hl hl' z).2.1 (endWindow p z.firstLow hl hl' z).2.2
      z.tail.tail = z := by
  obtain ⟨_, _, _, _, s, q⟩ := z
  simp only [windowEndLabels, endWindow, RowLabels.tail, RowLabels.mk.injEq, Matrix.cons_val,
    true_and]
  refine ⟨funext fun l => ?_, funext fun i => by fin_cases i <;> rfl⟩
  match l with
  | 0 => exact rowSlot_eta (s 0)
  | 1 => exact rowSlot_eta (s 1)
  | l + 2 => rfl

/-- A row without its first `i` slits. -/
theorem shift_eq (x : RowLabels J I₀) : ∀ i,
    (x.shift i).firstLow = x.lowAt x.firstLow i ∧ (∀ l, (x.shift i).slot l = x.slot (i + l)) ∧
      (x.shift i).state 2 = x.state 2 ∧ (x.shift i).state 3 = x.state 3
  | 0 => by simp [RowLabels.shift, RowLabels.lowAt]
  | i + 1 => by simp [shift_succ_eq, RowLabels.lowAt]

/-- One slit more is taken away from the front of what is left. -/
theorem shift_succ_tail (x : RowLabels J I₀) : ∀ i, x.shift (i + 1) = (x.shift i).tail
  | 0 => rfl
  | i + 1 => shift_succ_tail x.tail i

/-- **The colours of a row at a window** before a crossing. -/
theorem rowColouring_windowIndex_start (r : RimLabels J) (hl : Fin m → J × J)
    (x : RowLabels J I₀) (a : Fin (m - 1)) (h₀ : a.val < m) (h₁ : a.val + 1 < m) (i : Fin 10) :
    let W := startWindow (x.topAt r.topLeft a) (x.shift a).firstLow (hl ⟨a, h₀⟩)
      (hl ⟨a + 1, h₁⟩) (x.shift a)
    rowColouring r hl x (windowIndex a i) = windowStartColours W.1 W.2.1 W.2.2 i := by
  obtain ⟨-, hs, -, -⟩ := shift_eq x a
  obtain ⟨-, hs₁, -, -⟩ := shift_eq x (a + 1)
  intro W
  fin_cases i <;> refine Prod.ext (funext fun q => ?_) ?_ <;>
    first
      | (fin_cases q <;>
          simp [W, rowColouring, gapColours, windowIndex, windowStartColours, windowStartSides,
            startWindow, RowLabels.topAt, shift_succ_tail, RowLabels.tail, hs])
      | simp [W, rowColouring, gapColours, windowIndex, windowStartColours, startWindow,
          shift_succ_tail, RowLabels.tail, hs]

/-- **The colours of a row at a window** after a crossing. -/
theorem rowColouring_windowIndex_end (r : RimLabels J) (hl : Fin m → J × J)
    (x : RowLabels J I₀) (a : Fin (m - 1)) (h₀ : a.val < m) (h₁ : a.val + 1 < m) (i : Fin 10) :
    let W := endWindow (x.topAt r.topLeft a) (x.shift a).firstLow (hl ⟨a, h₀⟩)
      (hl ⟨a + 1, h₁⟩) (x.shift a)
    rowColouring r hl x (windowIndex a i) = windowEndColours W.1 W.2.1 W.2.2 i := by
  obtain ⟨-, hs, -, -⟩ := shift_eq x a
  intro W
  fin_cases i <;> refine Prod.ext (funext fun q => ?_) ?_ <;>
    first
      | (fin_cases q <;>
          simp [W, rowColouring, gapColours, windowIndex, windowEndColours, windowEndSides,
            endWindow, RowLabels.topAt, shift_succ_tail, RowLabels.tail, hs])
      | simp [W, rowColouring, gapColours, windowIndex, windowEndColours, endWindow, turnPlace,
          closingPlace, shift_succ_tail, RowLabels.tail, hs]

/-- The colours after a crossing determine the window. -/
theorem windowEndColours_eq {L L' : WindowLabels J} {ℓ ℓ' : Fin 9 → J} {r r' : Fin 10 → I₀}
    (e : windowEndColours L ℓ r = windowEndColours L' ℓ' r') : L = L' ∧ ℓ = ℓ' ∧ r = r' := by
  have hs : ∀ i m, windowEndSides L ℓ i m = windowEndSides L' ℓ' i m := fun i m =>
    congrFun (congrArg Prod.fst (congrFun e i)) m
  obtain rfl : L = L' := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := L
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := L'
    exact WindowLabels.mk.injEq .. ▸
      ⟨hs 1 0, hs 0 1, hs 6 1, hs 6 0, hs 7 2, hs 8 2, hs 9 1, hs 3 0, hs 2 0, hs 3 2⟩
  exact ⟨rfl, Prod.ext_iff.1 (windowEndColours_injective L (a₁ := (ℓ, r)) (a₂ := (ℓ', r')) e)⟩

/-- The colours before a crossing determine the window. -/
theorem windowStartColours_eq {L L' : WindowLabels J} {ℓ ℓ' : Fin 9 → J} {r r' : Fin 10 → I₀}
    (e : windowStartColours L ℓ r = windowStartColours L' ℓ' r') : L = L' ∧ ℓ = ℓ' ∧ r = r' := by
  have hs : ∀ i m, windowStartSides L ℓ i m = windowStartSides L' ℓ' i m := fun i m =>
    congrFun (congrArg Prod.fst (congrFun e i)) m
  obtain rfl : L = L' := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := L
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := L'
    exact WindowLabels.mk.injEq .. ▸
      ⟨hs 1 0, hs 0 1, hs 2 1, hs 2 0, hs 3 2, hs 8 2, hs 9 1, hs 7 0, hs 6 0, hs 7 2⟩
  exact ⟨rfl, Prod.ext_iff.1 (windowStartColours_injective L (a₁ := (ℓ, r)) (a₂ := (ℓ', r')) e)⟩

/-- Colourings that agree away from a window have rows that agree outside it. -/
theorem readLabels_outside {σ τ : Index m → (Fin 3 → J) × I₀} {a : Fin (m - 1)}
    (hoff : ∀ y, (∀ i, windowIndex a i ≠ y) → τ y = σ y)
    (hlow : ((readLabels τ).shift a).firstLow = ((readLabels σ).shift a).firstLow) :
    (readLabels σ).replace a ((readLabels τ).shift a) = readLabels τ ∧
      (readLabels τ).firstLow = (readLabels σ).firstLow ∧
      (readLabels τ).state 2 = (readLabels σ).state 2 ∧
      (readLabels τ).state 3 = (readLabels σ).state 3 ∧
      ∀ l, a.val + 2 + l < m →
        (readLabels τ).slot (a + 2 + l) = (readLabels σ).slot (a + 2 + l) := by
  have hslit : ∀ (l : Fin m) b, l.val < a.val ∨ a.val + 2 ≤ l.val →
      τ (.inl (l, b)) = σ (.inl (l, b)) := fun l b hl =>
    hoff _ fun i => by fin_cases i <;> simp [windowIndex, Fin.ext_iff] <;> omega
  have hgap : ∀ (g : Fin (m + 1)) b, g.val < a.val ∨ a.val + 3 ≤ g.val →
      τ (.inr (.inl (g, b))) = σ (.inr (.inl (g, b))) := fun g b hg =>
    hoff _ fun i => by fin_cases i <;> simp [windowIndex, Fin.ext_iff] <;> omega
  have hend : ∀ b, τ (.inr (.inr b)) = σ (.inr (.inr b)) := fun b =>
    hoff _ fun i => by fin_cases i <;> simp [windowIndex]
  have hfull : ∀ l, l < m → (l + 1 < a.val ∨ a.val + 2 ≤ l) →
      (readLabels τ).slot l = (readLabels σ).slot l := fun l hl h => by
    simp only [readLabels, dif_pos hl]
    rw [hslit _ _ (by simp; omega), hslit _ _ (by simp; omega),
      hgap _ _ (by simp; omega), hgap _ _ (by simp; omega)]
  refine ⟨RowLabels.replace_shift _ _ _ (fun h => ?_) (fun l hl => ?_) (fun l hl => ?_), ?_,
    by simp [readLabels, hend], by simp [readLabels, hend], fun l hl => hfull _ hl (by omega)⟩
  · simp [readLabels, hend, hgap 0 _ (Or.inl (by simpa using h))]
  · have hl' : l < m := by omega
    simp [readLabels, dif_pos hl', hslit ⟨l, hl'⟩ _ (Or.inl hl)]
  · exact (hfull l (by omega) (Or.inl hl)).symm
  · rcases Nat.eq_zero_or_pos a.val with h | h
    · rw [h] at hlow
      exact hlow
    · simp [readLabels, hgap 0 _ (Or.inl (by simpa using h))]

section Category

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {S S' : J → C} {deg : J → G}
  (D : ∀ j, TraceDual tr (S j) (S' j)) (hS : Graded.IsLabelFamily k γ deg S)
  {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [DecidableEq I₀] (st : J → J → J → Finset I₀) (hst : IsStateBases S B B' tr st)

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [DecidableEq I₀] in
/-- The tree of a part of a row sees only its own slots. -/
theorem slotsMap_congr_slots : ∀ (ts : List (G × J × J)) (x y : ℕ → RowSlot J I₀),
    (∀ l < ts.length, x l = y l) → ∀ {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X),
    slotsMap S S' D B B' hR hS.mem ts x e = slotsMap S S' D B B' hR hS.mem ts y e
  | [], _, _, _, _, _ => rfl
  | t :: ts, x, y, h, X, e => by
    funext up down
    simp only [slotsMap]
    rw [slotsMap_congr_slots ts _ (fun i => y (i + 1)) (fun l hl => h (l + 1) (by simpa using hl)),
      h 0 (by simp)]

omit [PivotalCategoryB C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq G] [DecidableEq I₀] [Group G] in
/-- A part of a row has its states. -/
theorem isSlotsLabels_shift (r : RimLabels J) : ∀ (i : ℕ) (x : RowLabels J I₀)
    (ts : List (G × J × J)), i ≤ ts.length →
      IsSlotsLabels deg st r ts x.slot x.firstUp x.firstDown (x.state 3) →
      IsSlotsLabels deg st r (ts.drop i) (x.shift i).slot (x.shift i).firstUp (x.shift i).firstDown
        ((x.shift i).state 3)
  | 0, _, _, _, h => h
  | _ + 1, _, [], hi, _ => absurd hi (Nat.not_succ_le_zero _)
  | i + 1, x, _ :: ts, hi, h =>
    isSlotsLabels_shift r i x.tail ts (Nat.le_of_succ_le_succ hi) h.2

omit [PivotalCategoryB C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq G] [MonoidalCategory C] [Preadditive C] [Linear k C] [Category.{v₁} C] in
/-- A letter keeps the number of slits. -/
theorem length_letterRow : ∀ (i : ℕ) (b : Bool) (ts : List (G × J × J)),
    (letterRow deg i b ts).length = ts.length
  | 0, b, [] => by cases b <;> rfl
  | 0, b, [_] => by cases b <;> rfl
  | 0, b, _ :: _ :: _ => by cases b <;> rfl
  | i + 1, b, [] => by cases b <;> rfl
  | i + 1, b, _ :: ts => congrArg (· + 1) (length_letterRow i b ts)

omit [PivotalCategoryB C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq G] [MonoidalCategory C] [Preadditive C] [Linear k C] [Category.{v₁} C] in
/-- The slits behind the first `i` after a letter at `i`. -/
theorem drop_letterRow (b : Bool) : ∀ (i : ℕ) (ts : List (G × J × J)),
    (letterRow deg i b ts).drop i = letterRow deg 0 b (ts.drop i)
  | 0, _ => rfl
  | i + 1, [] => by cases b <;> rfl
  | i + 1, _ :: ts => drop_letterRow b i ts

include hS hst in
omit [PivotalCategoryB C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq G] in
/-- The side from a slit to the top and the two sides after it give the degree of the cut. -/
theorem inv_upRight_mul (r : RimLabels J) {t : G × J × J} {ts : List (G × J × J)}
    {x : ℕ → RowSlot J I₀} {up down : J} {i : I₀}
    (h : IsSlotsLabels deg st r (t :: ts) x up down i) :
    (deg (x 0).upRight)⁻¹ * (deg (x 0).nextUp * deg (x 0).nextLow) = t.1 := by
  rw [← h.1.1, deg_eq_mul_of_mem hS hst h.1.2.2.2.1, deg_eq_mul_of_mem hS hst h.1.2.2.2.2]
  simp [mul_assoc]

omit [PivotalCategoryB C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq G] [MonoidalCategory C] [Preadditive C] [Linear k C] [Category.{v₁} C] in
/-- A slit more multiplies the degree in front by its own. -/
theorem slotsDegrees_mul_cons (r : RimLabels J) (t : G × J × J) (ts : List (G × J × J)) :
    (slotsDegrees deg r (t :: ts)).1 * (slotsDegrees deg r (t :: ts)).2 =
      (slotsDegrees deg r ts).1 * (slotsDegrees deg r ts).2 * slotDegree deg t := by
  simp [slotsDegrees, slotDegree, mul_assoc]

variable [DecidableEq J] (r : RimLabels J) (hl hl' : Fin m → J × J) (ts : List (G × J × J))
  (a : Fin (m - 1)) (σ : Index m → (Fin 3 → J) × I₀) (s : Finset (Index m → (Fin 3 → J) × I₀))
  (K : (Index m → (Fin 3 → J) × I₀) → k)

omit [DecidableEq I₀] in
/-- **A relation at the window of a row is one of rows**: colourings that agree away from the
window, weighted as the rows at the window. -/
theorem rowVector_letterMap_of_window (b : Bool) (ha : a.val < ts.length)
    (h : ∀ τ ∈ s, K τ ≠ 0 → (∀ y, (∀ i, windowIndex a i ≠ y) → τ y = σ y) ∧
      ((readLabels τ).shift a).firstLow = ((readLabels σ).shift a).firstLow)
    (hwin : gapRow S S' D B B' hR hS.mem ((readLabels σ).topAt r.topLeft a)
          ((readLabels σ).shift a).firstLow (ts.drop a)
          (rowEnd S S' D B B' r ((readLabels σ).state 3)) ((readLabels σ).shift a) ≫
        letterMap deg hR D hS.mem 0 b (ts.drop a) _ ▷ S' ((readLabels σ).shift a).firstLow =
      ∑ τ ∈ s, K τ • gapRow S S' D B B' hR hS.mem ((readLabels σ).topAt r.topLeft a)
          ((readLabels σ).shift a).firstLow (letterRow deg 0 b (ts.drop a))
          (rowEnd S S' D B B' r ((readLabels σ).state 3)) ((readLabels τ).shift a)) :
    rowVector S S' D B B' hR hS.mem r ts (readLabels σ) ≫
        letterMap deg hR D hS.mem a b ts _ ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
      ∑ τ ∈ s, K τ • rowVector S S' D B B' hR hS.mem r (letterRow deg a b ts) (readLabels τ) := by
  classical
  have hsum : ∀ {Q : Type v₁} [AddCommGroup Q] [Module k Q] (g : _ → Q),
      ∑ τ ∈ s.filter (fun τ => K τ ≠ 0), K τ • g τ = ∑ τ ∈ s, K τ • g τ := fun g =>
    Finset.sum_filter_of_ne fun τ _ hne e => hne (by rw [e, zero_smul])
  rw [← hsum, (shift_eq (readLabels σ) a).1] at hwin
  rw [← hsum]
  have h' : ∀ τ ∈ s.filter (fun τ => K τ ≠ 0),
      (readLabels σ).replace a ((readLabels τ).shift a) = readLabels τ ∧
        (readLabels τ).firstLow = (readLabels σ).firstLow ∧
        (readLabels τ).state 2 = (readLabels σ).state 2 ∧
        (readLabels τ).state 3 = (readLabels σ).state 3 := fun τ hτ => by
    obtain ⟨hτs, hτK⟩ := Finset.mem_filter.1 hτ
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := readLabels_outside (h τ hτs hτK).1 (h τ hτs hτK).2
    exact ⟨h₁, h₂, h₃, h₄⟩
  refine rowVector_gapRow S S' D B B' hR hS.mem r ts _ (readLabels σ)
    (letterMap deg hR D hS.mem a b ts _) _ K _ (fun τ hτ => (h' τ hτ).2) ?_
  refine (gapRow_letter S S' D B B' hR hS.mem b a ts r.topLeft (readLabels σ).firstLow
    (rowEnd S S' D B B' r ((readLabels σ).state 3)) (readLabels σ) _ K _ ha hwin).trans ?_
  exact Finset.sum_congr rfl fun τ hτ => by rw [(h' τ hτ).1]

omit [PivotalCategoryB C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq G] [DecidableEq J] in
include hS in
/-- A kernel that carries trees to trees reaches only the colourings it is given values on. -/
theorem eq_zero_of_forall_comp {L : WindowLabels J} {α : Type*} {c : α → Index m → (Fin 3 → J) × I₀}
    {tree : α → (S L.pt ⟶ L.sides S S')} {start : S L.pt ⟶ L.sides S S'}
    (hK : ∀ (Y : C) (f : L.sides S S' ⟶ Y) (F : (Index m → (Fin 3 → J) × I₀) → (S L.pt ⟶ Y)),
      (∀ p, F (c p) = tree p ≫ f) → ∑ τ ∈ s, K τ • F τ = start ≫ f)
    {τ : Index m → (Fin 3 → J) × I₀} (hτ : τ ∈ s) (hc : ∀ p, c p ≠ τ) : K τ = 0 := by
  classical
  have h := hK (S L.pt) 0 (fun τ' => if τ' = τ then 𝟙 _ else 0) fun p => by simp [hc p]
  simp [hτ] at h
  exact h.resolve_right (hS.isSimpleObject _).id_ne_zero

include hst in
/-- **The letter `false` on the vector of a row**: a kernel that carries the tree of the window
before the crossing to those after it carries the vectors of the rows. -/
theorem rowVector_letterMap_false
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
      (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
    (h₀ : a.val < m) (h₁ : a.val + 1 < m) {t₁ t₂ : G × J × J} {rest : List (G × J × J)}
    (hts : ts.drop a = t₁ :: t₂ :: rest) (hlen : ts.length = m)
    (ht₁ : t₁.2 = hl ⟨a, h₀⟩) (ht₂ : t₂.2 = hl ⟨a + 1, h₁⟩)
    (hσ : IsRowLabels deg st r ts (readLabels σ))
    (hs : ∀ τ ∈ s, rowColouring r hl' (readLabels τ) = τ ∧
      IsRowLabels deg st r (letterRow deg a false ts) (readLabels τ))
    {W : WindowLabels J × (Fin 9 → J) × (Fin 10 → I₀)}
    (hW : W = startWindow ((readLabels σ).topAt r.topLeft a)
      ((readLabels σ).shift a).firstLow (hl ⟨a, h₀⟩) (hl ⟨a + 1, h₁⟩) ((readLabels σ).shift a))
    (hK : ∀ (Y : C) (f : W.1.sides S S' ⟶ Y) (F : (Index m → (Fin 3 → J) × I₀) → (S W.1.pt ⟶ Y)),
        (∀ p : (Fin 9 → J) × (Fin 10 → I₀),
          F (windowRowColours a (windowEndColours W.1 p.1 p.2) σ) =
            windowTree9 S S' D B B' W.1 p.1 p.2 ≫ f) →
        ∑ τ ∈ s, K τ • F τ = windowTree0 S S' D B B' W.1 W.2.1 W.2.2 ≫ f) :
    rowVector S S' D B B' hR hS.mem r ts (readLabels σ) ≫
        letterMap deg hR D hS.mem a false ts _ ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
      ∑ τ ∈ s, K τ •
        rowVector S S' D B B' hR hS.mem r (letterRow deg a false ts) (readLabels τ) := by
  classical
  subst hW
  set z := (readLabels σ).shift a with hz
  set e := rowEnd S S' D B B' r ((readLabels σ).state 3) with he
  obtain ⟨g₁, hi₁, lo₁⟩ := t₁
  obtain ⟨g₂, hi₂, lo₂⟩ := t₂
  dsimp only at ht₁ ht₂
  set W := startWindow ((readLabels σ).topAt r.topLeft a) z.firstLow (hl ⟨a, h₀⟩)
    (hl ⟨a + 1, h₁⟩) z with hW
  have e₁ : (hi₁, lo₁) = (W.1.au, W.1.ad) := ht₁
  have e₂ : (hi₂, lo₂) = (W.1.cu, W.1.cd) := ht₂
  rw [e₁, e₂] at hts
  let c := fun p : (Fin 9 → J) × (Fin 10 → I₀) =>
    windowRowColours a (windowEndColours W.1 p.1 p.2) σ
  have hlz := isSlotsLabels_shift st r a (readLabels σ) ts (by omega) hσ.2.2.2
  rw [hts, ← hz] at hlz
  obtain ⟨hl₁, hl₂⟩ := hlz
  have hrest := deg_eq_slotsDegrees hS hst r _ _ _ _ _ hl₂.2
  obtain ⟨hq, hb⟩ := Prod.ext_iff.1 hrest
  dsimp only at hq hb
  have htz := inv_upRight_mul hS B B' st hst r hl₂
  rw [hq, hb] at htz
  have hT : γ.component (deg W.1.et)⁻¹ (S' W.1.et) := by
    let _ := (D W.1.et).exactPairing
    exact γ.of_exactPairing_right _ _ (hS.mem _)
  have hZ : γ.component ((slotsDegrees deg r rest).1 * (slotsDegrees deg r rest).2)
      (S W.1.qt ⊗ S W.1.bq) := hq ▸ hb ▸ γ.tensor_mem (hS.mem _) (hS.mem _)
  have hzX := component_slotsObj S S' D hR hS.mem r rest
  have hX := component_slotsObj S S' D hR hS.mem r ((g₁, W.1.au, W.1.ad) :: rest)
  have hg : (deg W.1.et)⁻¹ * ((slotsDegrees deg r ((g₁, W.1.au, W.1.ad) :: rest)).1 *
      (slotsDegrees deg r ((g₁, W.1.au, W.1.ad) :: rest)).2) =
      g₂ * slotDegree deg (g₁, W.1.au, W.1.ad) := by
    rw [slotsDegrees_mul_cons, ← mul_assoc]
    exact congrArg (· * _) htz
  let into := windowInto S S' D hR hS.mem W.1 g₁ (g₂ * slotDegree deg (g₁, W.1.au, W.1.ad))
    (slotsMap S S' D B B' hR hS.mem rest z.tail.tail.slot e) _ hT hX hg
  have hinj : Injective c := fun p q hpq => windowEndColours_injective W.1 (funext fun i => by
    have := congrFun hpq (windowIndex a i)
    simpa [c, windowRowColours_windowIndex] using this)
  have hF := hK _ into (Function.extend c (fun p => windowTree9 S S' D B B' W.1 p.1 p.2 ≫ into) 0)
    fun p => hinj.extend_apply _ _ p
  have hsupp : ∀ τ ∈ s, K τ ≠ 0 → ∃ p, c p = τ := fun τ hτ hne => by
    by_contra hno
    exact hne (eq_zero_of_forall_comp hS s K (c := c) hK hτ fun p hp => hno ⟨p, hp⟩)
  have hreach : ∀ τ ∈ s, K τ ≠ 0 → (∀ y, (∀ i, windowIndex a i ≠ y) → τ y = σ y) ∧
      ∃ p : (Fin 9 → J) × (Fin 10 → I₀), c p = τ ∧
      let W' := endWindow ((readLabels τ).topAt r.topLeft a) ((readLabels τ).shift a).firstLow
        (hl' ⟨a, h₀⟩) (hl' ⟨a + 1, h₁⟩) ((readLabels τ).shift a)
      W'.1 = W.1 ∧ W'.2.1 = p.1 ∧ W'.2.2 = p.2 := fun τ hτ hne => by
    obtain ⟨p, rfl⟩ := hsupp τ hτ hne
    refine ⟨fun y hy => windowRowColours_of_notMem _ _ _ hy, p, rfl,
      windowEndColours_eq (funext fun i => ?_)⟩
    rw [← rowColouring_windowIndex_end r hl' _ a h₀ h₁ i, (hs _ hτ).1]
    exact windowRowColours_windowIndex _ _ _ _
  refine rowVector_letterMap_of_window D hS hR B B' r ts a σ s K false (by omega)
    (fun τ hτ hne => ?_) ?_
  · obtain ⟨hoff, -, -, hL, -⟩ := hreach τ hτ hne
    exact ⟨hoff, congrArg WindowLabels.pb hL⟩
  rw [hts, ← hz, ← he]
  have hstart := gapRow_windowStartLabels_letterMap S S' D B B' hR hS.mem hcyc hsep W.1 W.2.1
    W.2.2 z.tail.tail g₁ rest e hT hl₂.1.1 hZ hzX htz hX hg
  rw [show windowStartLabels W.1 W.2.1 W.2.2 z.tail.tail = z from
    windowStartLabels_startWindow _ _ _ z] at hstart
  refine hstart.trans (hF.symm.trans (Finset.sum_congr rfl fun τ hτ => ?_))
  rcases eq_or_ne (K τ) 0 with h0 | hne
  · rw [h0]
    exact (zero_smul k _).trans (zero_smul k _).symm
  obtain ⟨hoff, p, hp, hL, hℓ, hr⟩ := hreach τ hτ hne
  refine congrArg (K τ • ·) ?_
  rw [← hp, hinj.extend_apply, hp]
  set z' := (readLabels τ).shift a with hz'
  have hlz' := isSlotsLabels_shift st r a (readLabels τ) (letterRow deg a false ts)
    (by rw [length_letterRow]; omega) (hs τ hτ).2.2.2.2
  rw [drop_letterRow, hts, ← hz'] at hlz'
  obtain ⟨hc', hl₂'⟩ := hlz'
  have hU : γ.component ((slotsDegrees deg r ((g₁, W.1.au, W.1.ad) :: rest)).1 *
      (slotsDegrees deg r ((g₁, W.1.au, W.1.ad) :: rest)).2) (S (p.1 6) ⊗ S (p.1 1)) := by
    rw [← deg_eq_slotsDegrees hS hst r _ _ _ _ _ hl₂', ← hℓ]
    exact γ.tensor_mem (hS.mem _) (hS.mem _)
  have h6 := windowTree9_windowInto S S' D B B' hR hS.mem hcyc hsep W.1 p.1 p.2
    (slotsMap S S' D B B' hR hS.mem rest z.tail.tail.slot e) hT (hℓ ▸ hc'.1) hU hX hg
  refine h6.trans ?_
  rw [slotsMap_congr_slots D hS hR B B' rest z.tail.tail.slot z'.tail.tail.slot fun l hlt => ?_]
  · rw [← gapRow_windowEndLabels]
    conv_rhs => rw [← windowEndLabels_endWindow ((readLabels τ).topAt r.topLeft a) (hl' ⟨a, h₀⟩)
      (hl' ⟨a + 1, h₁⟩) z']
    rw [hL, hℓ, hr]
    rfl
  · have hlen' := congrArg List.length hts
    simp only [List.length_drop, List.length_cons] at hlen'
    rw [hz, hz', ← shift_succ_tail, ← shift_succ_tail, ← shift_succ_tail, ← shift_succ_tail,
      (shift_eq _ _).2.1, (shift_eq _ _).2.1]
    exact ((readLabels_outside hoff (congrArg WindowLabels.pb hL)).2.2.2.2 l (by omega)).symm

include hst in
/-- **The letter `true` on the vector of a row**: a kernel that carries the tree of the window
after the crossing back to those before it carries the vectors of the rows. -/
theorem rowVector_letterMap_true
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
      (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
    (h₀ : a.val < m) (h₁ : a.val + 1 < m) {t₁ t₂ : G × J × J} {rest : List (G × J × J)}
    (hts : ts.drop a = t₁ :: t₂ :: rest) (hlen : ts.length = m)
    (ht₁ : t₁.2 = hl ⟨a, h₀⟩) (ht₂ : t₂.2 = hl ⟨a + 1, h₁⟩)
    (hσ : IsRowLabels deg st r ts (readLabels σ))
    (hs : ∀ τ ∈ s, rowColouring r hl' (readLabels τ) = τ ∧
      IsRowLabels deg st r (letterRow deg a true ts) (readLabels τ))
    {W : WindowLabels J × (Fin 9 → J) × (Fin 10 → I₀)}
    (hW : W = endWindow ((readLabels σ).topAt r.topLeft a)
      ((readLabels σ).shift a).firstLow (hl ⟨a, h₀⟩) (hl ⟨a + 1, h₁⟩) ((readLabels σ).shift a))
    (hK : ∀ (Y : C) (f : W.1.sides S S' ⟶ Y)
      (F : (Index m → (Fin 3 → J) × I₀) → (S W.1.pt ⟶ Y)),
        (∀ p : (Fin 9 → J) × (Fin 10 → I₀),
          F (windowRowColours a (windowStartColours W.1 p.1 p.2) σ) =
            windowTree0 S S' D B B' W.1 p.1 p.2 ≫ f) →
        ∑ τ ∈ s, K τ • F τ = windowTree9 S S' D B B' W.1 W.2.1 W.2.2 ≫ f) :
    rowVector S S' D B B' hR hS.mem r ts (readLabels σ) ≫
        letterMap deg hR D hS.mem a true ts _ ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
      ∑ τ ∈ s, K τ •
        rowVector S S' D B B' hR hS.mem r (letterRow deg a true ts) (readLabels τ) := by
  classical
  subst hW
  set z := (readLabels σ).shift a with hz
  set e := rowEnd S S' D B B' r ((readLabels σ).state 3) with he
  obtain ⟨c₁, hi₁, lo₁⟩ := t₁
  obtain ⟨g₂, hi₂, lo₂⟩ := t₂
  dsimp only at ht₁ ht₂
  set W := endWindow ((readLabels σ).topAt r.topLeft a) z.firstLow (hl ⟨a, h₀⟩)
    (hl ⟨a + 1, h₁⟩) z with hW
  have e₁ : (hi₁, lo₁) = (W.1.cu, W.1.cd) := ht₁
  have e₂ : (hi₂, lo₂) = (W.1.au, W.1.ad) := ht₂
  rw [e₁, e₂] at hts
  let c := fun p : (Fin 9 → J) × (Fin 10 → I₀) =>
    windowRowColours a (windowStartColours W.1 p.1 p.2) σ
  have hlz := isSlotsLabels_shift st r a (readLabels σ) ts (by omega) hσ.2.2.2
  rw [hts, ← hz] at hlz
  have hup := inv_upRight_mul hS B B' st hst r hlz
  obtain ⟨hl₁, hl₂⟩ := hlz
  obtain ⟨hq, hb⟩ := Prod.ext_iff.1 (deg_eq_slotsDegrees hS hst r _ _ _ _ _ hl₂.2)
  obtain ⟨hq', hb'⟩ := Prod.ext_iff.1 (deg_eq_slotsDegrees hS hst r _ _ _ _ _ hl₂)
  dsimp only at hq hb hq' hb'
  rw [hq', hb'] at hup
  have hT : γ.component (deg W.1.et)⁻¹ (S' W.1.et) := by
    let _ := (D W.1.et).exactPairing
    exact γ.of_exactPairing_right _ _ (hS.mem _)
  have hZ : γ.component ((slotsDegrees deg r rest).1 * (slotsDegrees deg r rest).2)
      (S W.1.qt ⊗ S W.1.bq) := hq ▸ hb ▸ γ.tensor_mem (hS.mem _) (hS.mem _)
  have hU : γ.component ((slotsDegrees deg r ((g₂, W.1.au, W.1.ad) :: rest)).1 *
      (slotsDegrees deg r ((g₂, W.1.au, W.1.ad) :: rest)).2) (S (W.2.1 6) ⊗ S (W.2.1 1)) :=
    hq' ▸ hb' ▸ γ.tensor_mem (hS.mem _) (hS.mem _)
  have hzX := component_slotsObj S S' D hR hS.mem r rest
  have hX := component_slotsObj S S' D hR hS.mem r ((g₂, W.1.au, W.1.ad) :: rest)
  have hg : (deg W.1.et)⁻¹ * ((slotsDegrees deg r ((g₂, W.1.au, W.1.ad) :: rest)).1 *
      (slotsDegrees deg r ((g₂, W.1.au, W.1.ad) :: rest)).2) = c₁ := hup
  have htz : (deg W.1.et)⁻¹ * ((slotsDegrees deg r rest).1 * (slotsDegrees deg r rest).2) =
      c₁ * (slotDegree deg (g₂, W.1.au, W.1.ad))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← slotsDegrees_mul_cons]
    exact hg
  let f := windowInto S S' D hR hS.mem W.1 g₂ c₁
      (slotsMap S S' D B B' hR hS.mem rest z.tail.tail.slot e) _ hT hX hg ≫
    letterMap deg hR D hS.mem 0 true ((c₁, W.1.cu, W.1.cd) :: (g₂, W.1.au, W.1.ad) :: rest) _ ▷
      S' W.1.pb
  have hinj : Injective c := fun p q hpq => windowStartColours_injective W.1 (funext fun i => by
    have := congrFun hpq (windowIndex a i)
    simpa [c, windowRowColours_windowIndex] using this)
  have hF := hK _ f (Function.extend c (fun p => windowTree0 S S' D B B' W.1 p.1 p.2 ≫ f) 0)
    fun p => hinj.extend_apply _ _ p
  have hsupp : ∀ τ ∈ s, K τ ≠ 0 → ∃ p, c p = τ := fun τ hτ hne => by
    by_contra hno
    exact hne (eq_zero_of_forall_comp hS s K (c := c) hK hτ fun p hp => hno ⟨p, hp⟩)
  have hreach : ∀ τ ∈ s, K τ ≠ 0 → (∀ y, (∀ i, windowIndex a i ≠ y) → τ y = σ y) ∧
      ∃ p : (Fin 9 → J) × (Fin 10 → I₀), c p = τ ∧
      let W' := startWindow ((readLabels τ).topAt r.topLeft a) ((readLabels τ).shift a).firstLow
        (hl' ⟨a, h₀⟩) (hl' ⟨a + 1, h₁⟩) ((readLabels τ).shift a)
      W'.1 = W.1 ∧ W'.2.1 = p.1 ∧ W'.2.2 = p.2 := fun τ hτ hne => by
    obtain ⟨p, rfl⟩ := hsupp τ hτ hne
    refine ⟨fun y hy => windowRowColours_of_notMem _ _ _ hy, p, rfl,
      windowStartColours_eq (funext fun i => ?_)⟩
    rw [← rowColouring_windowIndex_start r hl' _ a h₀ h₁ i, (hs _ hτ).1]
    exact windowRowColours_windowIndex _ _ _ _
  refine rowVector_letterMap_of_window D hS hR B B' r ts a σ s K true (by omega)
    (fun τ hτ hne => ?_) ?_
  · obtain ⟨hoff, -, -, hL, -⟩ := hreach τ hτ hne
    exact ⟨hoff, congrArg WindowLabels.pb hL⟩
  rw [hts, ← hz, ← he]
  have h9 := windowTree9_windowInto S S' D B B' hR hS.mem hcyc hsep W.1 W.2.1 W.2.2
    (slotsMap S S' D B B' hR hS.mem rest z.tail.tail.slot e) hT hl₁.1 hU hX hg
  rw [← gapRow_windowEndLabels, show windowEndLabels W.1 W.2.1 W.2.2 z.tail.tail = z from
    windowEndLabels_endWindow _ _ _ z] at h9
  refine ((congrArg (· ≫ _) h9.symm).trans (Category.assoc _ _ _)).trans
    (hF.symm.trans (Finset.sum_congr rfl fun τ hτ => ?_))
  rcases eq_or_ne (K τ) 0 with h0 | hne
  · rw [h0]
    exact (zero_smul k _).trans (zero_smul k _).symm
  obtain ⟨hoff, p, hp, hL, hℓ, hr⟩ := hreach τ hτ hne
  refine congrArg (K τ • ·) ?_
  rw [← hp, hinj.extend_apply, hp]
  set z' := (readLabels τ).shift a with hz'
  have hlz' := isSlotsLabels_shift st r a (readLabels τ) (letterRow deg a true ts)
    (by rw [length_letterRow]; omega) (hs τ hτ).2.2.2.2
  rw [drop_letterRow, hts, ← hz'] at hlz'
  obtain ⟨-, hl₂'⟩ := hlz'
  have hc : deg (p.1 5) = c₁ * (slotDegree deg (g₂, W.1.au, W.1.ad))⁻¹ := by
    rw [← hℓ]
    exact hl₂'.1.1
  have h0 := windowTree0_windowInto_letterMap S S' D B B' hR hS.mem hcyc hsep W.1 p.1 p.2
    z.tail.tail g₂ c₁ rest e hT hc hZ hzX htz hX hg
  refine ((Category.assoc _ _ _).symm.trans h0).trans ?_
  rw [gapRow_windowStartLabels, slotsMap_congr_slots D hS hR B B' rest z.tail.tail.slot
    z'.tail.tail.slot fun l hlt => ?_]
  · rw [← gapRow_windowStartLabels]
    conv_rhs => rw [← windowStartLabels_startWindow ((readLabels τ).topAt r.topLeft a)
      (hl' ⟨a, h₀⟩) (hl' ⟨a + 1, h₁⟩) z']
    rw [hL, hℓ, hr]
    rfl
  · have hlen' := congrArg List.length hts
    simp only [List.length_drop, List.length_cons] at hlen'
    rw [hz, hz', ← shift_succ_tail, ← shift_succ_tail, ← shift_succ_tail, ← shift_succ_tail,
      (shift_eq _ _).2.1, (shift_eq _ _).2.1]
    exact ((readLabels_outside hoff (congrArg WindowLabels.pb hL)).2.2.2.2 l (by omega)).symm

end Category

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
