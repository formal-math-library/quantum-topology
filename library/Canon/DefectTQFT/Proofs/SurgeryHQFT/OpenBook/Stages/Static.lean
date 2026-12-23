/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Word

/-!
# Excursions at rest

With the slits at rest the two end diagonals from the bottom and from the top of the page may be
flipped and flipped back; with at most one slit a few more such excursions flip every remaining
diagonal of the row.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.staticWalks`, `staticFlips`: the excursions at rest.

## Main results

* `runs_staticFlips`: they are a run at one time.
-/

open Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex position cross slitDir peak mid halfWide)

variable {n N : ℕ}

/-- A flip of a valid stage with positive new triangles gives a stage. -/
theorem IsStage.apply {c : Fin n → ℂ} {T : Fin N → Ordered (Vertex n)}
    {f : Flip (Vertex n) N} (h : IsStage c T) (hf : f.Valid T)
    (hpos : ∀ b, 0 < cross (position c (anticlockwise (f.upper b) 0))
      (position c (anticlockwise (f.upper b) 1)) (position c (anticlockwise (f.upper b) 2)))
    (hslit : ∀ k, ∃ i l, anticlockwise (f.apply T i) (l + 1) = .leftEnd k ∧
      anticlockwise (f.apply T i) (l + 2) = .rightEnd k) :
    IsStage c (f.apply T) where
  isCentres := h.isCentres
  area_pos i := by
    by_cases hi : ∃ b, f.pair b = i
    · obtain ⟨b, rfl⟩ := hi
      simp only [Model.area, Flip.apply_pair hf.pair_ne]
      exact hpos b
    · rw [not_exists] at hi
      simp only [Model.area, Flip.apply_of_ne f T hi]
      exact h.area_pos i
  chain F hF := (Flip.sum_circuit_apply hF hf).trans (h.chain F hF)
  slit := hslit

theorem isStage_rowTable (n : ℕ) : IsStage (slots n) (rowTable n) := by
  show Model.Triangulates _ _
  rw [funext (anticlockwise_rowTable n)]
  exact triangulates_rowStage n

/-- A flip between two numbered triangles. -/
def quadFlip (x y : Index n) (v : Fin 4 → Vertex n) (ρ : Equiv.Perm (Fin 4)) (P : Bool) :
    Flip (Vertex n) (4 * (n + 1)) :=
  ⟨fun b => number n (bif b then y else x), v, ρ, P⟩

theorem quadFlip_pair_ne {x y : Index n} (h : x ≠ y) (v : Fin 4 → Vertex n)
    (ρ : Equiv.Perm (Fin 4)) (P : Bool) :
    (quadFlip x y v ρ P).pair false ≠ (quadFlip x y v ρ P).pair true :=
  fun e => h ((number n).injective e)

/-- The flip of the diagonal from the bottom to the left upper corner. -/
def cornerLeft (n : ℕ) : Flip (Vertex n) (4 * (n + 1)) :=
  quadFlip (.inr (.inr false)) (.inr (.inl (0, false)))
    ![.bottom, .leftDown, gapRight 0, .leftUp]
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩ true

/-- The flip of the diagonal from the right lower corner to the top. -/
def cornerRight (n : ℕ) : Flip (Vertex n) (4 * (n + 1)) :=
  quadFlip (.inr (.inr true)) (.inr (.inl (Fin.last n, true)))
    ![.rightDown, gapLeft (Fin.last n), .rightUp, .top]
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩ true

/-- The flip of the middle diagonal without slits. -/
def middleFlip : Flip (Vertex 0) (4 * (0 + 1)) :=
  quadFlip (.inr (.inl (0, false))) (.inr (.inl (0, true)))
    ![.bottom, .rightDown, .leftUp, .top]
    ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩ true

/-- With one slit: the flip of the diagonal from the bottom to its right end. -/
def lowRightFlip : Flip (Vertex 1) (4 * (1 + 1)) :=
  quadFlip (.inl (0, false)) (.inr (.inl (1, false)))
    ![.bottom, .rightDown, .leftEnd 0, .rightEnd 0]
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩ false

/-- With one slit: the flip of the diagonal from the top to its left end. -/
def highLeftFlip : Flip (Vertex 1) (4 * (1 + 1)) :=
  quadFlip (.inl (0, true)) (.inr (.inl (0, true)))
    ![.leftEnd 0, .rightEnd 0, .leftUp, .top]
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩ false

/-- With one slit, after the left corner: the flip of the diagonal from its left end to the left
upper corner. -/
def sideLeftFlip : Flip (Vertex 1) (4 * (1 + 1)) :=
  quadFlip (.inr (.inr false)) (.inr (.inl (0, true)))
    ![.leftDown, .leftEnd 0, .leftUp, .top]
    ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩ true

/-- With one slit, after the left corner: the flip of the diagonal from the bottom to its left
end. -/
def lowLeftFlip : Flip (Vertex 1) (4 * (1 + 1)) :=
  quadFlip (.inr (.inl (0, false))) (.inl (0, false))
    ![.bottom, .leftDown, .leftEnd 0, .rightEnd 0]
    ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩ false

/-- With one slit, after the right corner: the flip of the diagonal from the right lower corner to
its right end. -/
def sideRightFlip : Flip (Vertex 1) (4 * (1 + 1)) :=
  quadFlip (.inr (.inl (1, true))) (.inr (.inl (1, false)))
    ![.bottom, .rightDown, .rightEnd 0, .rightUp]
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ true

/-- With one slit, after the right corner: the flip of the diagonal from the top to its right
end. -/
def highRightFlip : Flip (Vertex 1) (4 * (1 + 1)) :=
  quadFlip (.inr (.inr true)) (.inl (0, true))
    ![.leftEnd 0, .rightEnd 0, .rightUp, .top] 1 false

/-- The excursions at rest, each by its way out. -/
def staticWalks : (n : ℕ) → List (List (Flip (Vertex n) (4 * (n + 1))))
  | 0 => [[cornerLeft 0], [cornerRight 0], [middleFlip]]
  | 1 => [[cornerLeft 1], [cornerRight 1], [lowRightFlip], [highLeftFlip],
      [cornerLeft 1, sideLeftFlip], [cornerLeft 1, lowLeftFlip],
      [cornerRight 1, sideRightFlip], [cornerRight 1, highRightFlip]]
  | n + 2 => [[cornerLeft (n + 2)], [cornerRight (n + 2)]]

/-- The flips of the excursions at rest. -/
def staticFlips (n : ℕ) : List (Flip (Vertex n) (4 * (n + 1))) :=
  (staticWalks n).flatMap fun E => E ++ E.reverse.map Flip.back

/-! ### Validity -/

theorem rowTable_number (x : Index n) :
    rowTable n (number n x) = (row x ∘ turnover (rowClockwise x), rowClockwise x) := by
  simp [rowTable, rowStage]

/-- A flip between two numbered triangles is valid if it has their corners and signs. -/
theorem valid_quadFlip {x y : Index n} {v : Fin 4 → Vertex n} {ρ : Equiv.Perm (Fin 4)} {P : Bool}
    {T : Fin (4 * (n + 1)) → Ordered (Vertex n)} (hxy : x ≠ y) (hv : Injective v) {t u : Ordered (Vertex n)}
    (hx : T (number n x) = t) (hy : T (number n y) = u)
    (h₀ : ∀ l, t.1 l = ((quadFlip x y v ρ P).lower false).1 l)
    (h₁ : ∀ l, u.1 l = ((quadFlip x y v ρ P).lower true).1 l)
    (hP : t.2 = ((quadFlip x y v ρ P).lower false).2 ∧ u.2 = ((quadFlip x y v ρ P).lower true).2) :
    (quadFlip x y v ρ P).Valid T :=
  ⟨quadFlip_pair_ne hxy v ρ P, hv, fun b => by
    cases b
    · exact hx.trans (Prod.ext (funext h₀) hP.1)
    · exact hy.trans (Prod.ext (funext h₁) hP.2)⟩

theorem gapRight_last : gapRight (Fin.last n) = Vertex.rightDown := by
  simp [gapRight]

theorem valid_cornerLeft (n : ℕ) : (cornerLeft n).Valid (rowTable n) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_) (rowTable_number _) (rowTable_number _)
    (fun l => by fin_cases l <;> rfl) (fun l => by fin_cases l <;> rfl) ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> simp [gapRight] at e ⊢ <;> split_ifs at e

theorem valid_cornerRight (n : ℕ) : (cornerRight n).Valid (rowTable n) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_) (rowTable_number _) (rowTable_number _)
    (fun l => by fin_cases l <;> rfl) (fun l => ?_) ⟨rfl, rfl⟩
  · fin_cases x <;> fin_cases y <;> simp [gapLeft] at e ⊢ <;> split_ifs at e
  · fin_cases l <;> first | rfl | exact gapRight_last

theorem valid_middleFlip : middleFlip.Valid (rowTable 0) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_) (rowTable_number _) (rowTable_number _)
    (fun l => by fin_cases l <;> rfl) (fun l => by fin_cases l <;> rfl) ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> simp at e ⊢

theorem valid_lowRightFlip : lowRightFlip.Valid (rowTable 1) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_) (rowTable_number _) (rowTable_number _)
    (fun l => by fin_cases l <;> rfl) (fun l => by fin_cases l <;> rfl) ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> simp at e ⊢

theorem valid_highLeftFlip : highLeftFlip.Valid (rowTable 1) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_) (rowTable_number _) (rowTable_number _)
    (fun l => by fin_cases l <;> rfl) (fun l => by fin_cases l <;> rfl) ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> simp at e ⊢

/-- The table after a flip at an unflipped triangle. -/
theorem apply_number {x y z : Index n} {v : Fin 4 → Vertex n} {ρ : Equiv.Perm (Fin 4)} {P : Bool}
    (T : Fin (4 * (n + 1)) → Ordered (Vertex n)) (hx : x ≠ z) (hy : y ≠ z) :
    (quadFlip x y v ρ P).apply T (number n z) = T (number n z) :=
  Flip.apply_of_ne _ _ fun b e => by
    cases b
    · exact hx ((number n).injective e)
    · exact hy ((number n).injective e)

theorem valid_sideLeftFlip : sideLeftFlip.Valid ((cornerLeft 1).apply (rowTable 1)) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_)
    (Flip.apply_pair (valid_cornerLeft 1).pair_ne (rowTable 1) false)
    ((apply_number _ (by simp) (by simp)).trans (rowTable_number _))
    (fun l => by fin_cases l <;> rfl) (fun l => by fin_cases l <;> rfl) ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> simp at e ⊢

theorem valid_lowLeftFlip : lowLeftFlip.Valid ((cornerLeft 1).apply (rowTable 1)) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_)
    (Flip.apply_pair (valid_cornerLeft 1).pair_ne (rowTable 1) true)
    ((apply_number _ (by simp) (by simp)).trans (rowTable_number _))
    (fun l => by fin_cases l <;> rfl) (fun l => by fin_cases l <;> rfl) ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> simp at e ⊢

theorem valid_sideRightFlip : sideRightFlip.Valid ((cornerRight 1).apply (rowTable 1)) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_)
    (Flip.apply_pair (valid_cornerRight 1).pair_ne (rowTable 1) true)
    ((apply_number _ (by simp) (by simp)).trans (rowTable_number _))
    (fun l => by fin_cases l <;> rfl) (fun l => by fin_cases l <;> rfl) ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> simp at e ⊢

theorem valid_highRightFlip : highRightFlip.Valid ((cornerRight 1).apply (rowTable 1)) := by
  refine valid_quadFlip (by simp) (fun x y e => ?_)
    (Flip.apply_pair (valid_cornerRight 1).pair_ne (rowTable 1) false)
    ((apply_number _ (by simp) (by simp)).trans (rowTable_number _))
    (fun l => by fin_cases l <;> rfl) (fun l => by fin_cases l <;> rfl) ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> simp at e ⊢

/-! ### Stages -/

/-- A slot whose upper triangle stays keeps its slit. -/
theorem slit_of_untouched {x y : Index n} {v : Fin 4 → Vertex n}
    {ρ : Equiv.Perm (Fin 4)} {P : Bool} {T : Fin (4 * (n + 1)) → Ordered (Vertex n)}
    {k : Fin n}
    (hk : T (number n (.inl (k, true))) = rowTable n (number n (.inl (k, true))))
    (hx : x ≠ .inl (k, true)) (hy : y ≠ .inl (k, true)) :
    ∃ i l, anticlockwise ((quadFlip x y v ρ P).apply T i) (l + 1) = .leftEnd k ∧
      anticlockwise ((quadFlip x y v ρ P).apply T i) (l + 2) = .rightEnd k := by
  refine ⟨number n (.inl (k, true)), 2, ?_⟩
  rw [apply_number T hx hy, hk, anticlockwise_rowTable]
  simp [rowStage, row]

theorem isStage_cornerLeft (n : ℕ) : IsStage (slots n) ((cornerLeft n).apply (rowTable n)) := by
  refine (isStage_rowTable n).apply (valid_cornerLeft n) (fun b => ?_) fun k => ?_
  · obtain ⟨hi, hhi, hlo⟩ := gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl
    rw [abs_le] at hi
    simp at hlo
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    cases b
    · show 0 < cross (position (slots n) .leftDown) (position (slots n) (gapRight 0))
        (position (slots n) .leftUp)
      simp only [cross, position, mid, halfWide] at hi hlo hhi ⊢
      nlinarith
    · show 0 < cross (position (slots n) .bottom) (position (slots n) (gapRight 0))
        (position (slots n) .leftDown)
      apply Corners.bottom_pos (show (1000 : ℝ) ≤ peak n by simp only [peak]; linarith) <;>
        simp only [position, mid, halfWide, peak, abs_le] at hi hlo hhi ⊢ <;>
        first | linarith | (constructor <;> linarith)
  · exact slit_of_untouched rfl (by simp) (by simp)

theorem isStage_cornerRight (n : ℕ) : IsStage (slots n) ((cornerRight n).apply (rowTable n)) := by
  refine (isStage_rowTable n).apply (valid_cornerRight n) (fun b => ?_) fun k => ?_
  · obtain ⟨hi, hlo, hhi⟩ := gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl
    rw [abs_le] at hi
    simp only [Fin.val_last] at hhi
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    cases b
    · show 0 < cross (position (slots n) (gapLeft (Fin.last n))) (position (slots n) .rightUp)
        (position (slots n) .top)
      apply Corners.top_pos' (show (1000 : ℝ) ≤ peak n by simp only [peak]; linarith) <;>
        simp only [position, mid, halfWide, peak, abs_le] at hi hlo hhi ⊢ <;>
        first | linarith | (constructor <;> linarith)
    · show 0 < cross (position (slots n) .rightDown) (position (slots n) .rightUp)
        (position (slots n) (gapLeft (Fin.last n)))
      simp only [cross, position, mid, halfWide] at hi hlo hhi ⊢
      nlinarith
  · exact slit_of_untouched rfl (by simp) (by simp)

theorem isStage_middleFlip : IsStage (slots 0) (middleFlip.apply (rowTable 0)) := by
  refine (isStage_rowTable 0).apply valid_middleFlip (fun b => ?_) fun k => k.elim0
  cases b
  · show 0 < cross (position (slots 0) .bottom) (position (slots 0) .top)
      (position (slots 0) .leftUp)
    simp [cross, position, mid, halfWide, peak]
  · show 0 < cross (position (slots 0) .bottom) (position (slots 0) .rightDown)
      (position (slots 0) .top)
    simp [cross, position, mid, halfWide, peak]

/-- The places with one slit at rest. -/
theorem position_slots_one (v : Vertex 1) : position (slots 1) v = match v with
    | .top => ⟨0, 2000⟩
    | .bottom => ⟨0, -2000⟩
    | .leftUp => ⟨-2, 1⟩
    | .leftDown => ⟨-2, -1⟩
    | .rightUp => ⟨2, 1⟩
    | .rightDown => ⟨2, -1⟩
    | .leftEnd _ => ⟨-(9999 / 200020), -(10 / 10001)⟩
    | .rightEnd _ => ⟨9999 / 200020, 10 / 10001⟩ := by
  cases v <;> apply Complex.ext <;> simp [position, slots, slitDir, mid, halfWide, peak] <;>
    norm_num

theorem isStage_lowRightFlip : IsStage (slots 1) (lowRightFlip.apply (rowTable 1)) := by
  refine (isStage_rowTable 1).apply valid_lowRightFlip (fun b => ?_) fun k =>
    slit_of_untouched rfl (by simp) (by simp)
  cases b <;> simp [anticlockwise, turnover, Flip.upper, upperFace, lowRightFlip, quadFlip,
    position_slots_one, cross, Equiv.swap_apply_def, Fin.succAbove, DualModel.isUpper] <;> norm_num

theorem isStage_highLeftFlip : IsStage (slots 1) (highLeftFlip.apply (rowTable 1)) := by
  refine (isStage_rowTable 1).apply valid_highLeftFlip (fun b => ?_) fun k => ?_
  · cases b <;> simp [anticlockwise, turnover, Flip.upper, upperFace, highLeftFlip, quadFlip,
      position_slots_one, cross, Equiv.swap_apply_def, Fin.succAbove, DualModel.isUpper] <;>
      norm_num
  · obtain rfl := Subsingleton.elim k 0
    refine ⟨highLeftFlip.pair true, 2, ?_⟩
    rw [Flip.apply_pair valid_highLeftFlip.pair_ne]
    exact ⟨rfl, rfl⟩

theorem isStage_sideLeftFlip :
    IsStage (slots 1) (sideLeftFlip.apply ((cornerLeft 1).apply (rowTable 1))) := by
  refine (isStage_cornerLeft 1).apply valid_sideLeftFlip (fun b => ?_) fun k =>
    slit_of_untouched (apply_number _ (by simp) (by simp)) (by simp)
      (by simp)
  cases b <;> simp [anticlockwise, turnover, Flip.upper, upperFace, sideLeftFlip, quadFlip,
    position_slots_one, cross, Equiv.swap_apply_def, Fin.succAbove, DualModel.isUpper] <;> norm_num

theorem isStage_lowLeftFlip :
    IsStage (slots 1) (lowLeftFlip.apply ((cornerLeft 1).apply (rowTable 1))) := by
  refine (isStage_cornerLeft 1).apply valid_lowLeftFlip (fun b => ?_) fun k =>
    slit_of_untouched (apply_number _ (by simp) (by simp)) (by simp)
      (by simp)
  cases b <;> simp [anticlockwise, turnover, Flip.upper, upperFace, lowLeftFlip, quadFlip,
    position_slots_one, cross, Equiv.swap_apply_def, Fin.succAbove, DualModel.isUpper] <;> norm_num

theorem isStage_sideRightFlip :
    IsStage (slots 1) (sideRightFlip.apply ((cornerRight 1).apply (rowTable 1))) := by
  refine (isStage_cornerRight 1).apply valid_sideRightFlip (fun b => ?_) fun k =>
    slit_of_untouched (apply_number _ (by simp) (by simp)) (by simp)
      (by simp)
  cases b <;> simp [anticlockwise, turnover, Flip.upper, upperFace, sideRightFlip, quadFlip,
    position_slots_one, cross, Equiv.swap_apply_def, Fin.succAbove, DualModel.isUpper] <;> norm_num

theorem isStage_highRightFlip :
    IsStage (slots 1) (highRightFlip.apply ((cornerRight 1).apply (rowTable 1))) := by
  refine (isStage_cornerRight 1).apply valid_highRightFlip (fun b => ?_) fun k => ?_
  · cases b <;> simp [anticlockwise, turnover, Flip.upper, upperFace, highRightFlip, quadFlip,
      position_slots_one, cross, Fin.succAbove, DualModel.isUpper] <;>
      norm_num
  · obtain rfl := Subsingleton.elim k 0
    refine ⟨highRightFlip.pair true, 2, ?_⟩
    rw [Flip.apply_pair valid_highRightFlip.pair_ne]
    exact ⟨rfl, rfl⟩

/-! ### The runs -/

/-- Each way out is a run at rest. -/
theorem runs_staticWalks : ∀ (n : ℕ), ∀ E ∈ staticWalks n,
    Runs (fun _ => slots n) 0 (rowTable n) E 0 := by
  have one : ∀ {n : ℕ} {T : Fin (4 * (n + 1)) → Ordered (Vertex n)} {f : Flip (Vertex n) _},
      IsStage (slots n) T → f.Valid T → IsStage (slots n) (f.apply T) →
        Runs (fun _ => slots n) 0 T [f] 0 := fun h hf h' => Runs.single h hf h'
  have two : ∀ {n : ℕ} {f g : Flip (Vertex n) (4 * (n + 1))}, f.Valid (rowTable n) →
      IsStage (slots n) (f.apply (rowTable n)) → g.Valid (f.apply (rowTable n)) →
      IsStage (slots n) (g.apply (f.apply (rowTable n))) →
        Runs (fun _ => slots n) 0 (rowTable n) [f, g] 0 := fun hf hs hg hs' =>
    (one (isStage_rowTable _) hf hs).append (one hs hg hs')
  intro n E hE
  match n with
  | 0 =>
    simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    exacts [one (isStage_rowTable 0) (valid_cornerLeft 0) (isStage_cornerLeft 0),
      one (isStage_rowTable 0) (valid_cornerRight 0) (isStage_cornerRight 0),
      one (isStage_rowTable 0) valid_middleFlip isStage_middleFlip]
  | 1 =>
    simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one (isStage_rowTable 1) (valid_cornerLeft 1) (isStage_cornerLeft 1),
      one (isStage_rowTable 1) (valid_cornerRight 1) (isStage_cornerRight 1),
      one (isStage_rowTable 1) valid_lowRightFlip isStage_lowRightFlip,
      one (isStage_rowTable 1) valid_highLeftFlip isStage_highLeftFlip,
      two (valid_cornerLeft 1) (isStage_cornerLeft 1) valid_sideLeftFlip isStage_sideLeftFlip,
      two (valid_cornerLeft 1) (isStage_cornerLeft 1) valid_lowLeftFlip isStage_lowLeftFlip,
      two (valid_cornerRight 1) (isStage_cornerRight 1) valid_sideRightFlip isStage_sideRightFlip,
      two (valid_cornerRight 1) (isStage_cornerRight 1) valid_highRightFlip isStage_highRightFlip]
  | m + 2 =>
    simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl
    exacts [one (isStage_rowTable _) (valid_cornerLeft _) (isStage_cornerLeft _),
      one (isStage_rowTable _) (valid_cornerRight _) (isStage_cornerRight _)]

/-- **The excursions at rest are a run** that ends at the row. -/
theorem runs_staticFlips (n : ℕ) :
    Runs (fun _ => slots n) 0 (rowTable n) (staticFlips n) 0 ∧
      after (rowTable n) (staticFlips n) = rowTable n := by
  suffices key : ∀ L : List (List (Flip (Vertex n) (4 * (n + 1)))),
      (∀ E ∈ L, Runs (fun _ => slots n) 0 (rowTable n) E 0) →
        Runs (fun _ => slots n) 0 (rowTable n) (L.flatMap fun E => E ++ E.reverse.map Flip.back)
            0 ∧
          after (rowTable n) (L.flatMap fun E => E ++ E.reverse.map Flip.back) = rowTable n from
    key _ (runs_staticWalks n)
  intro L hL
  induction L with
  | nil => exact ⟨.rest le_rfl fun _ _ => isStage_rowTable n, rfl⟩
  | cons E L ih =>
    have h := hL E List.mem_cons_self
    obtain ⟨hr, he⟩ := h.reverse
    obtain ⟨ih₁, ih₂⟩ := ih fun E' hE' => hL E' (List.mem_cons_of_mem E hE')
    rw [List.flatMap_cons]
    refine ⟨(h.append hr).append ?_, ?_⟩
    · rw [after_append, he]
      exact ih₁
    · rw [after_append, after_append, he, ih₂]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
