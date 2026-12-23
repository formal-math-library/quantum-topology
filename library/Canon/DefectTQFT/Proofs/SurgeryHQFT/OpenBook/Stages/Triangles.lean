/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Positive
import Mathlib.Data.Fintype.Sum

/-!
# The row of triangles and its crossings

The slits and the gaps between them, from the left upper corner to the right lower one, are joined
to the bottom and to the top, and the two remaining corners are cut off.  At a crossing only the
ten triangles of a window move or change.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Index`, `row`: the triangles before a crossing.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.letterTri`: the triangles in a crossing.

## Main results

* `chain_letterTri`, `letterTri_pos`: they triangulate as long as they are allowed.
-/

open Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex position cross slitDir peak mid halfWide rimEdges)

variable {n : ℕ}

/-- The triangles: two at every slot and at every gap, and the two corners. -/
abbrev Index (n : ℕ) : Type := (Fin n × Bool) ⊕ (Fin (n + 1) × Bool) ⊕ Bool

/-- There are `4 (n + 1)` triangles. -/
theorem card_index (n : ℕ) : Fintype.card (Index n) = 4 * (n + 1) := by
  simp only [Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The vertex before the gap `g`. -/
def gapLeft (g : Fin (n + 1)) : Vertex n :=
  if h : g = 0 then .leftUp else .rightEnd (g.pred h)

/-- The vertex after the gap `g`. -/
def gapRight (g : Fin (n + 1)) : Vertex n :=
  if h : g = Fin.last n then .rightDown else .leftEnd (g.castPred h)

/-- The triangles of the row, `false` below and `true` above. -/
def row : Index n → Fin 3 → Vertex n
  | .inl (k, false) => ![.bottom, .rightEnd k, .leftEnd k]
  | .inl (k, true) => ![.leftEnd k, .rightEnd k, .top]
  | .inr (.inl (g, false)) => ![.bottom, gapRight g, gapLeft g]
  | .inr (.inl (g, true)) => ![gapRight g, .top, gapLeft g]
  | .inr (.inr false) => ![.bottom, .leftUp, .leftDown]
  | .inr (.inr true) => ![.rightDown, .rightUp, .top]

/-- The sum of a function of pairs round a triangle. -/
def circuit (f : Vertex n → Vertex n → ℤ) (t : Fin 3 → Vertex n) : ℤ :=
  f (t 0) (t 1) + f (t 1) (t 2) + f (t 2) (t 0)

theorem circuit_eq_sum (f : Vertex n → Vertex n → ℤ) (t : Fin 3 → Vertex n) :
    circuit f t = ∑ l : Fin 3, f (t l) (t (l + 1)) := by
  simp [circuit, Fin.sum_univ_three]

/-- **The row has the rim as boundary.** -/
theorem chain_row (f : Vertex n → Vertex n → ℤ) (hf : ∀ u v, f v u = -f u v) :
    ∑ x, circuit f (row x) = ((rimEdges n).map fun e => f e.1 e.2).sum := by
  set φ : Vertex n → ℤ := fun v => f .bottom v - f .top v with hφ
  have hslot : ∀ k : Fin n, ∑ b, circuit f (row (.inl (k, b))) =
      φ (.rightEnd k) - φ (.leftEnd k) := fun k => by
    simp [row, circuit, hφ, hf (.leftEnd k) (.rightEnd k), hf .bottom (.leftEnd k),
      hf .top (.rightEnd k)]
    ring
  have hgap : ∀ g : Fin (n + 1), ∑ b, circuit f (row (.inr (.inl (g, b)))) =
      φ (gapRight g) - φ (gapLeft g) := fun g => by
    simp [row, circuit, hφ, hf (gapLeft g) (gapRight g), hf .bottom (gapLeft g),
      hf .top (gapRight g)]
    ring
  have hR : ∑ g : Fin (n + 1), φ (gapRight g) = (∑ k : Fin n, φ (.leftEnd k)) + φ .rightDown := by
    rw [Fin.sum_univ_castSucc]
    simp [gapRight]
  have hL : ∑ g : Fin (n + 1), φ (gapLeft g) = φ .leftUp + ∑ k : Fin n, φ (.rightEnd k) := by
    rw [Fin.sum_univ_succ]
    simp [gapLeft]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hslot, hgap, Finset.sum_sub_distrib, hR, hL]
  simp [row, circuit, rimEdges, hφ, hf .bottom .leftDown]
  ring

/-- The vertices of the window of the crossing at `i`. -/
def embed (i : Fin (n - 1)) : Local → Vertex n
  | .bot => .bottom
  | .top => .top
  | .a => .leftEnd ⟨i, by omega⟩
  | .b => .rightEnd ⟨i, by omega⟩
  | .c => .leftEnd ⟨i + 1, by omega⟩
  | .e => .rightEnd ⟨i + 1, by omega⟩
  | .p => gapLeft ⟨i, by omega⟩
  | .q => gapRight ⟨i + 2, by omega⟩

/-- The triangles of the window of the crossing at `i`. -/
def windowIndex (i : Fin (n - 1)) : Fin 10 → Index n :=
  ![.inr (.inl (⟨i, by omega⟩, false)), .inr (.inl (⟨i, by omega⟩, true)),
    .inl (⟨i, by omega⟩, false), .inl (⟨i, by omega⟩, true),
    .inr (.inl (⟨i + 1, by omega⟩, false)), .inr (.inl (⟨i + 1, by omega⟩, true)),
    .inl (⟨i + 1, by omega⟩, false), .inl (⟨i + 1, by omega⟩, true),
    .inr (.inl (⟨i + 2, by omega⟩, false)), .inr (.inl (⟨i + 2, by omega⟩, true))]

/-- The place of a triangle from left to right, counting two for every slot and every gap. -/
def column : Index n → ℕ
  | .inl (k, b) => 4 * k.val + 2 + b.toNat
  | .inr (.inl (g, b)) => 4 * g.val + b.toNat
  | .inr (.inr b) => 4 * n + 4 + b.toNat

theorem column_injective : Injective (column (n := n)) := by
  rintro (⟨k, b⟩ | ⟨g, b⟩ | b) (⟨k', b'⟩ | ⟨g', b'⟩ | b') h <;>
    cases b <;> cases b' <;> simp [column] at h ⊢ <;> omega

theorem column_windowIndex (i : Fin (n - 1)) (j : Fin 10) :
    column (windowIndex (n := n) i j) = 4 * i.val + j.val := by
  fin_cases j <;> simp [windowIndex, column] <;> omega

theorem windowIndex_injective (i : Fin (n - 1)) : Injective (windowIndex (n := n) i) := by
  intro j j' h
  have := congrArg column h
  simp only [column_windowIndex] at this
  omega

/-- A triangle in the columns of a window is in the window. -/
theorem exists_windowIndex {i : Fin (n - 1)} {x : Index n} (h₁ : 4 * i.val ≤ column x)
    (h₂ : column x < 4 * i.val + 10) : ∃ j, windowIndex i j = x :=
  ⟨⟨column x - 4 * i.val, by omega⟩, column_injective (by rw [column_windowIndex]; simp; omega)⟩

theorem gapLeft_succ {k : ℕ} (h : k + 1 < n + 1) :
    gapLeft (n := n) ⟨k + 1, h⟩ = .rightEnd ⟨k, by omega⟩ := by
  simp [gapLeft, Fin.ext_iff]

theorem gapRight_of_lt {k : ℕ} (h : k < n) :
    gapRight (n := n) ⟨k, h.trans_le (Nat.le_succ n)⟩ = .leftEnd ⟨k, h⟩ := by
  simp [gapRight, Fin.ext_iff, h.ne]

theorem row_windowIndex (i : Fin (n - 1)) : ∀ j : Fin 10,
    row (windowIndex i j) = embed i ∘ windowStart j := by
  have hi : (i : ℕ) + 1 < n := by omega
  have e₁ := gapRight_of_lt (n := n) (k := i.val) (by omega)
  have e₂ := gapRight_of_lt (n := n) hi
  have e₃ := gapLeft_succ (n := n) (k := i.val) (by omega)
  have e₄ := gapLeft_succ (n := n) (k := i.val + 1) (by omega)
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [windowIndex, row, windowStart, funext_iff, Fin.forall_fin_succ, embed, e₁, e₂, e₃, e₄]

/-- The triangles after `k` flips of the crossing at `i`, with the names of the slots. -/
def letterTri (i : Fin (n - 1)) (k : ℕ) : Index n → Fin 3 → Vertex n :=
  extend (windowIndex i) (fun j => embed i ∘ window k j) row

theorem letterTri_windowIndex (i : Fin (n - 1)) (k : ℕ) (j : Fin 10) :
    letterTri i k (windowIndex i j) = embed i ∘ window k j :=
  (windowIndex_injective i).extend_apply _ _ j

theorem letterTri_of_outside (i : Fin (n - 1)) (k : ℕ) {x : Index n}
    (hx : ∀ j, windowIndex i j ≠ x) : letterTri i k x = row x :=
  extend_apply' _ _ _ fun ⟨j, hj⟩ => hx j hj

/-- **The flips of a crossing keep the rim as boundary.** -/
theorem chain_letterTri (i : Fin (n - 1)) (k : Fin 10) (f : Vertex n → Vertex n → ℤ)
    (hf : ∀ u v, f v u = -f u v) :
    ∑ x, circuit f (letterTri i k x) = ((rimEdges n).map fun e => f e.1 e.2).sum := by
  classical
  rw [← chain_row f hf]
  set S : Finset (Index n) := Finset.univ.image (windowIndex i)
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S fun x => circuit f (row x)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_image (windowIndex_injective i).injOn,
      Finset.sum_image (windowIndex_injective i).injOn]
    simp only [letterTri_windowIndex, row_windowIndex, circuit_eq_sum, comp_apply]
    exact sum_circuit_window k (fun u v => f (embed i u) (embed i v)) fun u v => hf _ _
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [letterTri_of_outside i k fun j hj => ?_]
    exact Finset.mem_compl.1 hx (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩)

/-- The centres at rest. -/
def slots (n : ℕ) (k : Fin n) : ℂ :=
  k.val

/-- The middle of the two slots of a crossing. -/
def crossingMid (i : Fin (n - 1)) : ℂ :=
  i.val + 1 / 2

/-- The centres when the two slits of the crossing at `i` lie at `∓ζ / 2` from its middle. -/
def crossingCentres (i : Fin (n - 1)) (ζ : ℂ) (k : Fin n) : ℂ :=
  if k.val = i.val then crossingMid i - (1 / 2 : ℝ) • ζ
  else if k.val = i.val + 1 then crossingMid i + (1 / 2 : ℝ) • ζ else k.val

theorem gapLeft_mem (g : Fin (n + 1)) {c : Fin n → ℂ}
    (hc : ∀ h : g ≠ 0, c (g.pred h) = slots n (g.pred h)) :
    |(position c (gapLeft g)).im| ≤ 1 ∧ -2 ≤ (position c (gapLeft g)).re ∧
      (position c (gapLeft g)).re ≤ g.val - 17 / 20 := by
  unfold gapLeft
  split_ifs with h
  · subst h
    simp [position, mid, halfWide]
    constructor <;> linarith
  · have hg : 1 ≤ g.val := Nat.one_le_iff_ne_zero.2 fun e => h (Fin.ext e)
    have hg' : (1 : ℝ) ≤ g.val := by exact_mod_cast hg
    simp [position, hc h, slots, slitDir, Fin.val_pred, Nat.cast_sub hg]
    refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

theorem gapRight_mem (g : Fin (n + 1)) {c : Fin n → ℂ}
    (hc : ∀ h : g ≠ Fin.last n, c (g.castPred h) = slots n (g.castPred h)) :
    |(position c (gapRight g)).im| ≤ 1 ∧ (position c (gapRight g)).re ≤ n + 1 ∧
      (g.val : ℝ) - 3 / 20 ≤ (position c (gapRight g)).re := by
  have hg : (g.val : ℝ) ≤ n := by exact_mod_cast Fin.is_le g
  unfold gapRight
  split_ifs with h
  · simp [position, mid, halfWide]
    constructor <;> linarith
  · simp [position, hc h, slots, slitDir]
    refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

/-- **The row is positive** wherever its slits are at rest. -/
theorem row_pos {c : Fin n → ℂ} (x : Index n)
    (hc : ∀ k, (.leftEnd k ∈ Set.range (row x) ∨ .rightEnd k ∈ Set.range (row x)) →
      c k = slots n k) :
    0 < cross (position c (row x 0)) (position c (row x 1)) (position c (row x 2)) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hH : (1000 : ℝ) ≤ peak n := by simp only [peak]; linarith
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k.val := by positivity
    have hck : c k = k.val := hc k (by cases b <;> simp [row])
    cases b <;> simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · apply Corners.bottom_pos hH <;>
        simp [position, slitDir, hck, abs_le, mid, peak] <;> first
        | norm_num; done
        | linarith
        | (constructor <;> linarith)
    · apply Corners.top_pos' hH <;>
        simp [position, slitDir, hck, abs_le, mid, peak] <;> first
        | norm_num; done
        | linarith
        | (constructor <;> linarith)
  · have h1 := gapLeft_mem g (c := c) fun h => hc _ (Or.inr (by
      cases b
      · exact ⟨2, by simp [row, gapLeft, h]⟩
      · exact ⟨2, by simp [row, gapLeft, h]⟩))
    have h2 := gapRight_mem g (c := c) fun h => hc _ (Or.inl (by
      cases b
      · exact ⟨1, by simp [row, gapRight, h]⟩
      · exact ⟨0, by simp [row, gapRight, h]⟩))
    obtain ⟨hi, hlo, hhi⟩ := h1
    obtain ⟨hi', hhi', hlo'⟩ := h2
    rw [abs_le] at hi hi'
    have hband : ∀ v : ℂ, -1 ≤ v.im → v.im ≤ 1 → -2 ≤ v.re → v.re ≤ n + 1 →
        |v.im| ≤ 2 ∧ |v.re - mid n| ≤ peak n / 200 := fun v a b a' b' => by
      simp only [mid, peak, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have hg : (g.val : ℝ) ≤ n := by exact_mod_cast Fin.is_le g
    have hg0 : (0 : ℝ) ≤ g.val := by positivity
    obtain ⟨u1, u2⟩ := hband _ hi.1 hi.2 hlo (by linarith)
    obtain ⟨v1, v2⟩ := hband _ hi'.1 hi'.2 (by linarith) hhi'
    cases b <;> simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact Corners.bottom_pos hH (by linarith) v1 u1 v2 u2
    · exact Corners.top_pos hH (by linarith) v1 u1 v2 u2
  · cases b <;> simp [row, cross, position, mid, halfWide, peak] <;> nlinarith

/-- The corners of the window of a crossing in the page. -/
def corners (i : Fin (n - 1)) : Corners where
  axisAt := mid n - (i.val + 1 / 2)
  high := peak n
  left := position (slots n) (gapLeft ⟨i, by omega⟩) - crossingMid i
  right := position (slots n) (gapRight ⟨i + 2, by omega⟩) - crossingMid i
  high_ge := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [peak]
    linarith
  axisAt_le := by
    have : (i.val : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i.val + 2 ≤ n)
    have : (0 : ℝ) ≤ i.val := by positivity
    rw [abs_le]
    simp only [mid, peak]
    constructor <;> linarith
  left_re := by
    have h := (gapLeft_mem (c := slots n) ⟨i.val, by omega⟩ fun _ => rfl).2.2
    simp [crossingMid] at h ⊢
    linarith
  left_re_ge := by
    have h := (gapLeft_mem (c := slots n) ⟨i.val, by omega⟩ fun _ => rfl).2.1
    have : (i.val : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i.val + 2 ≤ n)
    simp [crossingMid, peak] at h ⊢
    linarith
  left_im := by
    have h := (gapLeft_mem (c := slots n) ⟨i.val, by omega⟩ fun _ => rfl).1
    simpa [crossingMid] using h
  right_re := by
    have h := (gapRight_mem (c := slots n) ⟨i.val + 2, by omega⟩ fun _ => rfl).2.2
    simp [crossingMid] at h ⊢
    linarith
  right_re_le := by
    have h := (gapRight_mem (c := slots n) ⟨i.val + 2, by omega⟩ fun _ => rfl).2.1
    have : (0 : ℝ) ≤ i.val := by positivity
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp [crossingMid, peak] at h ⊢
    linarith
  right_im := by
    have h := (gapRight_mem (c := slots n) ⟨i.val + 2, by omega⟩ fun _ => rfl).1
    simpa [crossingMid] using h

theorem crossingCentres_of_ne (i : Fin (n - 1)) (ζ : ℂ) {k : Fin n} (h₁ : k.val ≠ i.val)
    (h₂ : k.val ≠ i.val + 1) : crossingCentres i ζ k = slots n k := by
  simp [crossingCentres, slots, h₁, h₂]

/-- The vertices of a window lie where its corners say. -/
theorem position_embed (i : Fin (n - 1)) (ζ : ℂ) (u : Local) :
    position (crossingCentres i ζ) (embed i u) = crossingMid i + (corners i).place ζ u := by
  cases u
  case p =>
    simp only [embed, Corners.place, corners, add_sub_cancel]
    unfold gapLeft
    split_ifs with h
    · rfl
    · simp only [position]
      rw [crossingCentres_of_ne] <;> simp [Fin.val_pred]
      · intro e
        exact h (Fin.ext (by simp; omega))
  case q =>
    simp only [embed, Corners.place, corners, add_sub_cancel]
    unfold gapRight
    split_ifs with h
    · rfl
    · simp only [position]
      rw [crossingCentres_of_ne] <;> simp
  case bot => apply Complex.ext <;> simp [embed, position, Corners.place, corners, crossingMid]
  case top => apply Complex.ext <;> simp [embed, position, Corners.place, corners, crossingMid]
  all_goals
    simp [embed, position, Corners.place, crossingCentres]
    ring

/-- A triangle of the row at one of the two slits of a crossing is in its window. -/
theorem exists_windowIndex_of_slit {i : Fin (n - 1)} {x : Index n} {m : Fin n}
    (hm : .leftEnd m ∈ Set.range (row x) ∨ .rightEnd m ∈ Set.range (row x))
    (e : m.val = i.val ∨ m.val = i.val + 1) : ∃ j, windowIndex i j = x := by
  rcases x with ⟨j, b⟩ | ⟨g, b⟩ | b
  · have hj : j = m := by
      rcases hm with ⟨l, hl⟩ | ⟨l, hl⟩ <;> cases b <;> fin_cases l <;> simp [row] at hl <;>
        exact hl
    subst hj
    refine exists_windowIndex ?_ ?_ <;> cases b <;> simp [column] <;> omega
  · have hg : g.val = m.val ∨ g.val = m.val + 1 := by
      have hl' : gapLeft g = .rightEnd m → g.val = m.val + 1 := by
        unfold gapLeft
        split_ifs with h <;> simp
        rintro rfl
        simp [Fin.val_pred]
        have : g.val ≠ 0 := fun e => h (Fin.ext e)
        omega
      have hl'' : gapRight g = .leftEnd m → g.val = m.val := by
        unfold gapRight
        split_ifs with h <;> simp
        rintro rfl
        simp
      have hno : gapLeft g ≠ .leftEnd m ∧ gapRight g ≠ .rightEnd m := by
        unfold gapLeft gapRight
        constructor <;> split_ifs <;> simp
      rcases hm with ⟨l, hl⟩ | ⟨l, hl⟩ <;> cases b <;> fin_cases l <;> simp [row] at hl <;>
        first
        | exact Or.inl (hl'' hl)
        | exact Or.inr (hl' hl)
        | exact absurd hl hno.1
        | exact absurd hl hno.2
    refine exists_windowIndex ?_ ?_ <;> cases b <;> simp [column] <;> omega
  · rcases hm with ⟨l, hl⟩ | ⟨l, hl⟩ <;> cases b <;> fin_cases l <;> simp [row] at hl

/-- **The triangles of a crossing are positive** wherever they are allowed. -/
theorem letterTri_pos (i : Fin (n - 1)) {k : Fin 10} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hk : Corners.Allowed k ζ) (x : Index n) :
    0 < cross (position (crossingCentres i ζ) (letterTri i k x 0))
      (position (crossingCentres i ζ) (letterTri i k x 1))
      (position (crossingCentres i ζ) (letterTri i k x 2)) := by
  by_cases hx : ∃ j, windowIndex i j = x
  · obtain ⟨j, rfl⟩ := hx
    simp only [letterTri_windowIndex, comp_apply, position_embed]
    have h := (corners i).window_pos hζ hk j
    simp only [cross, Complex.add_re, Complex.add_im] at h ⊢
    linarith
  · have hx' : ∀ j, windowIndex i j ≠ x := fun j hj => hx ⟨j, hj⟩
    rw [letterTri_of_outside i k hx']
    exact row_pos x fun m hm => crossingCentres_of_ne i ζ
      (fun e => hx (exists_windowIndex_of_slit hm (Or.inl e)))
      fun e => hx (exists_windowIndex_of_slit hm (Or.inr e))

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
