/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Stage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Crossing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Letter
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Order.IntermediateValue

/-!
# The run of one letter

The ordered row of triangles makes the nine flips of a letter while two slits go half round each
other, four at a quarter of the turn and five at three quarters if the slit from the left is below,
five and four otherwise.  It ends as the row with the two slits renamed and the triangles of the
window renumbered.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.rowTable`: the ordered row.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.letterFlips`, `closeIndex`: the flips of a letter and
  the renumbering it makes.

## Main results

* `runs_letterFlips`: the flips are a run.
* `after_letterFlips`: the closing.
-/

open Function
open Braid.BraidGroup (adjSwap)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex Triangulates rename)

variable {n : ℕ}

/-! ### Flips under maps -/

theorem after_map {V W : Type*} {N M : ℕ} {g : V → W} {ι : Fin N → Fin M} (hι : Injective ι) :
    ∀ (l : List (Flip V N)), (∀ f ∈ l, f.pair false ≠ f.pair true) →
      ∀ (T : Fin N → Ordered V) (T' : Fin M → Ordered W),
        (∀ j, T' (ι j) = renameTri g (T j)) →
        (∀ j, after T' (l.map (Flip.map g ι)) (ι j) = renameTri g (after T l j)) ∧
          ∀ i, (∀ j, ι j ≠ i) → after T' (l.map (Flip.map g ι)) i = T' i
  | [], _, _, _, hT => ⟨hT, fun _ _ => rfl⟩
  | f :: l, hl, T, T', hT => by
    obtain ⟨h₁, h₂⟩ := after_map hι l (fun f' hf' => hl f' (List.mem_cons_of_mem f hf'))
      (f.apply T) ((f.map g ι).apply T')
      (Flip.apply_map (hl f List.mem_cons_self) hι hT)
    exact ⟨h₁, fun i hi => (h₂ i hi).trans (Flip.apply_map_of_notMem hi)⟩

/-- A run from the times of its flips. -/
theorem Runs.of_depth {N : ℕ} {c : ℝ → Fin n → ℂ} :
    ∀ (l : List (Flip (Vertex n) N)) (T : Fin N → Ordered (Vertex n)) (s : ℕ → ℝ),
      (∀ j ≤ l.length, s j ≤ s (j + 1)) →
      (∀ j ≤ l.length, ∀ t ∈ Set.Icc (s j) (s (j + 1)), IsStage (c t) (after T (l.take j))) →
      (∀ j (hj : j < l.length), (l[j]).Valid (after T (l.take j))) →
      Runs c (s 0) T l (s (l.length + 1))
  | [], _, _, hle, hst, _ => .rest (hle 0 le_rfl) (hst 0 le_rfl)
  | f :: l, T, s, hle, hst, hv =>
    .flip (hle 0 (Nat.zero_le _)) (hst 0 (Nat.zero_le _)) (hv 0 (Nat.succ_pos _))
      (Runs.of_depth l (f.apply T) (fun j => s (j + 1))
        (fun j hj => hle (j + 1) (Nat.succ_le_succ hj))
        (fun j hj t ht => by simpa using hst (j + 1) (Nat.succ_le_succ hj) t ht)
        fun j hj => by simpa using hv (j + 1) (Nat.succ_lt_succ hj))

/-! ### The ordered row -/

/-- Whether the increasing order of a triangle of the row runs clockwise. -/
def rowClockwise : Index n → Bool
  | .inl (_, b) => !b
  | .inr (.inl (_, b)) => b
  | .inr (.inr b) => !b

/-- The ordered row, numbered. -/
def rowTable (n : ℕ) (x : Fin (4 * (n + 1))) : Ordered (Vertex n) :=
  (rowStage n x ∘ turnover (rowClockwise ((number n).symm x)), rowClockwise ((number n).symm x))

theorem anticlockwise_rowTable (n : ℕ) (x : Fin (4 * (n + 1))) :
    anticlockwise (rowTable n x) = rowStage n x :=
  funext fun l => congrArg (rowStage n x) (turnover_turnover _ l)

/-- The places of the triangles of a window among all. -/
def place (i : Fin (n - 1)) : Fin 10 ↪ Fin (4 * (n + 1)) :=
  ⟨number n ∘ windowIndex i, (number n).injective.comp (windowIndex_injective i)⟩

theorem place_apply (i : Fin (n - 1)) (j : Fin 10) : place i j = number n (windowIndex i j) :=
  rfl

theorem rowTable_place (i : Fin (n - 1)) (j : Fin 10) :
    rowTable n (place i j) = renameTri (embed i) (windowRow j) := by
  have hr : ∀ j, rowClockwise (windowIndex i j) = windowClockwise j := by
    intro j
    fin_cases j <;> rfl
  simp only [rowTable, rowStage, place_apply, Equiv.symm_apply_apply, hr, row_windowIndex]
  rfl

theorem embed_injective (i : Fin (n - 1)) : Injective (embed (n := n) i) := by
  intro u v e
  cases u <;> cases v <;> simp [embed, gapLeft, gapRight, Fin.ext_iff] at e ⊢ <;>
    (split_ifs at e <;> simp [Fin.ext_iff, Fin.val_pred] at e <;>
      first | omega | (rename_i h; exact h (Fin.ext (by simp; omega))))

/-! ### The letter -/

/-- The flips of a letter. -/
def letterFlips (a : Fin (n - 1) × Bool) : List (Flip (Vertex n) (4 * (n + 1))) :=
  (windowFlips a.2).map (Flip.map (embed a.1) (place a.1))

theorem length_letterFlips (a : Fin (n - 1) × Bool) : (letterFlips a).length = 9 := by
  rw [letterFlips, List.length_map, length_windowFlips]

theorem pair_ne_of_mem_windowFlips {b : Bool} {f : Flip Local 10} (hf : f ∈ windowFlips b) :
    f.pair false ≠ f.pair true := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
  exact (valid_windowFlips b ⟨k, length_windowFlips b ▸ hk⟩).pair_ne

/-- The ordered triangles after some flips of a letter. -/
theorem after_take_letterFlips (a : Fin (n - 1) × Bool) (k : ℕ) :
    (∀ j, after (rowTable n) ((letterFlips a).take k) (place a.1 j) =
        renameTri (embed a.1) (windowTable a.2 k j)) ∧
      ∀ x, (∀ j, place a.1 j ≠ x) →
        after (rowTable n) ((letterFlips a).take k) x = rowTable n x := by
  rw [letterFlips, ← List.map_take]
  exact after_map (place a.1).injective _
    (fun f hf => pair_ne_of_mem_windowFlips (List.mem_of_mem_take hf)) _ _ (rowTable_place a.1)

/-- **The flips of a letter may be made one after another.** -/
theorem valid_letterFlips (a : Fin (n - 1) × Bool) {k : ℕ} (hk : k < (letterFlips a).length) :
    ((letterFlips a)[k]).Valid (after (rowTable n) ((letterFlips a).take k)) := by
  have h := valid_windowFlips a.2 ⟨k, length_letterFlips a ▸ hk⟩
  simp only [letterFlips, List.getElem_map]
  exact h.map (embed_injective a.1) (place a.1).injective (after_take_letterFlips a k).1

theorem rename_embed (i : Fin (n - 1)) :
    rename (adjSwap n i) ∘ embed i = embed i ∘ exchange := by
  funext u
  have key : ∀ m : Fin n, m.val ≠ i.val → m.val ≠ i.val + 1 → adjSwap n i m = m :=
    fun m h₁ h₂ => Fin.ext (Braid.adjSwap_val_other i h₁ h₂)
  cases u <;> simp only [comp_apply, embed, exchange, rename]
  case a => exact congrArg _ (Fin.ext (Braid.adjSwap_val_left i rfl))
  case b => exact congrArg _ (Fin.ext (Braid.adjSwap_val_left i rfl))
  case c => exact congrArg _ (Fin.ext (Braid.adjSwap_val_right i rfl))
  case e => exact congrArg _ (Fin.ext (Braid.adjSwap_val_right i rfl))
  case p =>
    unfold gapLeft
    split_ifs with h
    · rfl
    · simp only [Vertex.rightEnd.injEq]
      have : i.val ≠ 0 := fun e => h (Fin.ext e)
      refine key _ ?_ ?_ <;> simp [Fin.val_pred]; omega
  case q =>
    unfold gapRight
    split_ifs with h
    · rfl
    · simp only [Vertex.leftEnd.injEq]
      exact key _ (by simp) (by simp)

/-- Outside its window a letter renames nothing. -/
theorem rename_row_of_outside (i : Fin (n - 1)) {x : Index n} (hx : ∀ j, windowIndex i j ≠ x) :
    rename (adjSwap n i) ∘ row x = row x := by
  funext l
  have key : ∀ m : Fin n, (Vertex.leftEnd m = row x l ∨ Vertex.rightEnd m = row x l) →
      adjSwap n i m = m := fun m hm => by
    have hout : ¬ (m.val = i.val ∨ m.val = i.val + 1) := fun e => by
      obtain ⟨j, hj⟩ := exists_windowIndex_of_slit
        (hm.imp (fun h => ⟨l, h.symm⟩) fun h => ⟨l, h.symm⟩) e
      exact hx j hj
    rw [not_or] at hout
    exact Fin.ext (Braid.adjSwap_val_other i hout.1 hout.2)
  simp only [comp_apply]
  cases hv : row x l with
  | leftEnd m => rw [rename, key m (Or.inl hv.symm)]
  | rightEnd m => rw [rename, key m (Or.inr hv.symm)]
  | _ => rfl

/-- The renumbering of the triangles by a letter. -/
def closeIndex (a : Fin (n - 1) × Bool) : Equiv.Perm (Fin (4 * (n + 1))) :=
  (turnPlace a.2).viaFintypeEmbedding (place a.1)

/-- **After a letter the triangles are the row**, with the two slits exchanged. -/
theorem after_letterFlips (a : Fin (n - 1) × Bool) (x : Fin (4 * (n + 1))) :
    renameTri (rename (adjSwap n a.1)) (after (rowTable n) (letterFlips a) x) =
      rowTable n (closeIndex a x) := by
  have h := after_take_letterFlips a 9
  rw [List.take_of_length_le (length_letterFlips a).le] at h
  by_cases hx : ∃ j, place a.1 j = x
  · obtain ⟨j, rfl⟩ := hx
    rw [h.1, closeIndex, Equiv.Perm.viaFintypeEmbedding_apply_image, rowTable_place,
      ← windowTable_nine]
    simp only [renameTri, ← comp_assoc, rename_embed]
  · rw [not_exists] at hx
    rw [h.2 x hx, closeIndex, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
      fun ⟨j, hj⟩ => hx j hj]
    have hr : ∀ j, windowIndex a.1 j ≠ (number n).symm x := fun j hj => hx j (by
      rw [place_apply, hj, Equiv.apply_symm_apply])
    simp only [rowTable, renameTri, rowStage, ← comp_assoc, rename_row_of_outside a.1 hr]

/-- The stages of a letter are the triangulations of its crossing. -/
theorem anticlockwise_after_letterFlips (a : Fin (n - 1) × Bool) (k : Fin 10)
    (x : Fin (4 * (n + 1))) :
    anticlockwise (after (rowTable n) ((letterFlips a).take k) x) =
      bif a.2 then rename (adjSwap n a.1) ∘ letterStage a.1 k.rev
          ((turnPlace true).viaFintypeEmbedding (place a.1) x)
        else letterStage a.1 k x := by
  obtain ⟨i, b⟩ := a
  have h := after_take_letterFlips (i, b) k.val
  dsimp only at h ⊢
  by_cases hx : ∃ j, place i j = x
  · obtain ⟨j, rfl⟩ := hx
    rw [h.1, anticlockwise_renameTri]
    have hw := anticlockwise_windowTable k j
    cases b
    · rw [hw.1, cond_false, letterStage, place_apply, Equiv.symm_apply_apply,
        letterTri_windowIndex]
    · rw [hw.2, cond_true, Equiv.Perm.viaFintypeEmbedding_apply_image, letterStage, place_apply,
        Equiv.symm_apply_apply, letterTri_windowIndex, ← comp_assoc, ← comp_assoc, rename_embed]
  · rw [not_exists] at hx
    have hr : ∀ j, windowIndex i j ≠ (number n).symm x := fun j hj => hx j (by
      rw [place_apply, hj, Equiv.apply_symm_apply])
    rw [h.2 x hx, anticlockwise_rowTable]
    cases b
    · rw [cond_false, letterStage, letterTri_of_outside i _ hr, rowStage]
    · rw [cond_true, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
        fun ⟨j, hj⟩ => hx j hj, letterStage, letterTri_of_outside i _ hr,
        rename_row_of_outside i hr, rowStage]

/-! ### The times -/

theorem exists_quarter : ∃ s ∈ Set.Icc (0 : ℝ) 1, Real.smoothTransition s = 1 / 4 :=
  intermediate_value_Icc zero_le_one Real.smoothTransition.continuous.continuousOn
    (by rw [Real.smoothTransition.zero, Real.smoothTransition.one]; constructor <;> norm_num)

/-- A time at which a quarter of a half turn is made. -/
def quarter : ℝ :=
  exists_quarter.choose

theorem quarter_nonneg : 0 ≤ quarter :=
  exists_quarter.choose_spec.1.1

theorem smoothTransition_quarter : Real.smoothTransition quarter = 1 / 4 :=
  exists_quarter.choose_spec.2

theorem quarter_le_half : quarter ≤ 1 / 2 := not_lt.1 fun h => by
  have := Real.half_lt_smoothTransition h
  rw [smoothTransition_quarter] at this
  norm_num at this

theorem smoothTransition_three_quarters : Real.smoothTransition (1 - quarter) = 3 / 4 := by
  rw [Real.smoothTransition_one_sub, smoothTransition_quarter]
  norm_num

/-- The times of the flips of a letter. -/
def turnTime (b : Bool) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ (bif b then 5 else 4) then quarter
    else if j ≤ 9 then 1 - quarter else 1

theorem turnTime_le_succ (b : Bool) (j : ℕ) : turnTime b j ≤ turnTime b (j + 1) := by
  have := quarter_nonneg
  have := quarter_le_half
  simp only [turnTime]
  cases b <;> simp only [cond_true, cond_false] <;> split_ifs <;> first | contradiction | omega | linarith

/-- The shares of the half turn between two flips, counted as for the slit from the left below. -/
theorem share_mem_interval (b : Bool) (j : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (turnTime b j) (turnTime b (j + 1))) :
    (bif b then 1 - Real.smoothTransition t else Real.smoothTransition t) ∈
      interval (bif b then j.rev else j) := by
  have mono := Real.smoothTransition.monotone
  have lo := mono ht.1
  have hi := mono ht.2
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  have e0 := Real.smoothTransition.zero
  have e1 := Real.smoothTransition.one
  have e2 := smoothTransition_quarter
  have e3 := smoothTransition_three_quarters
  cases b <;> fin_cases j <;>
    simp [turnTime, e0, e1, e2, e3] at lo hi ⊢ <;>
    simp [interval] <;> first | linarith | (constructor <;> linarith)

/-- The path of the centres in a letter. -/
abbrev letterPath (a : Fin (n - 1) × Bool) (t : ℝ) : Fin n → ℂ :=
  fun k => Braid.halfTurn a k t

/-- **The stages of a letter.** -/
theorem isStage_letterFlips (a : Fin (n - 1) × Bool) (j : Fin 10) {t : ℝ}
    (ht : t ∈ Set.Icc (turnTime a.2 j) (turnTime a.2 (j + 1))) :
    IsStage (letterPath a t) (after (rowTable n) ((letterFlips a).take j)) := by
  obtain ⟨i, b⟩ := a
  have hI := share_mem_interval b j ht
  show Triangulates _ _
  rw [show letterPath (i, b) t = fun k => Braid.halfTurn (i, b) k t from rfl, centres_letter i b t,
    funext fun x => anticlockwise_after_letterFlips (i, b) j x]
  cases b
  · exact triangulates_letterStage i (norm_direction _) (allowed_of_mem hI)
  · dsimp only [cond_true] at hI ⊢
    have h := triangulates_letterStage (n := n) i (norm_direction _) (allowed_of_mem hI)
    rw [← neg_neg (direction (1 - Real.smoothTransition t)), ← crossingCentres_swap] at h
    exact h.rename (adjSwap n i) ((turnPlace true).viaFintypeEmbedding (place i))

/-- **The flips of a letter are a run.** -/
theorem runs_letterFlips (a : Fin (n - 1) × Bool) :
    Runs (letterPath a) 0 (rowTable n) (letterFlips a) 1 := by
  have h := Runs.of_depth (c := letterPath a) (letterFlips a) (rowTable n) (turnTime a.2)
    (fun j _ => turnTime_le_succ a.2 j)
    (fun j hj t ht => by
      rw [length_letterFlips] at hj
      exact isStage_letterFlips a ⟨j, Nat.lt_succ_of_le hj⟩ ht)
    fun j hj => valid_letterFlips a hj
  rw [length_letterFlips] at h
  cases hb : a.2 <;> simpa [turnTime, hb] using h

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
