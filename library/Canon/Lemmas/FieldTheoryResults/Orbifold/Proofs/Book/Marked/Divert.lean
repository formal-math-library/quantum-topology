/-
A strand of a closed braid is taken next to the axis for a while.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Reading
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A strand next to the axis

A chosen strand of a closed braid is lifted over the others, moved next to the axis, left there
for the angles of a window and brought back, all by a homotopy that does not move the points at
the angle `0`.  The new loop reads a word before the window and one after it, and in the window the
chosen strand is the innermost.

## Main results

* `FieldTheoryResults.Orbifold.exists_restHomotopic_window`: the new loop.
-/

open Set Function
open Braid Braid.ClosedBraid
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- **The window.**  For every slot `k` the loop of a closed braid is homotopic, with the points at
the angle `0` in their slots, to a loop in which the strand `k` is innermost, at the radius `1/2`
and the height `1`, for the angles from `1` to `3`, the others being in their slots there. -/
theorem exists_restHomotopic_window {S : Set (ℝ × ℝ)} (w : List (Fin (n - 1) × Bool)) (k : Fin n)
    (hS : ∀ j : Fin n, ((n : ℝ) - j.val, (0 : ℝ)) ∉ S) :
    ∃ (A B : List (Fin (n - 1) × Bool)) (r z : Fin n → ℝ → ℝ),
      RestHomotopic S (strandPerm w) (fun j θ => (strandPos w j θ).1)
        (fun j θ => (strandPos w j θ).2) r z ∧
      ReadsOn r z A (Equiv.refl (Fin n)) 0 1 ∧
      ReadsOn r z B (slotsAfter A (Equiv.refl (Fin n))) 3 (2 * Real.pi) ∧
      (slotsAfter A (Equiv.refl (Fin n)) k).val + 1 = n ∧
      (∀ θ ∈ Icc (1 : ℝ) 3, ∀ j, r j θ = (if j = k then 1 / 2 else (n : ℝ) - j.val) ∧
        z j θ = if j = k then 1 else 0) ∧
      (∀ j, r j 0 = (n : ℝ) - j.val ∧ z j 0 = 0) ∧ ∀ j θ, 1 / 2 ≤ r j θ := by
  have hpi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  set π := strandPerm w
  have hcw := isConfLoop_strandPos w
  set φ : ℝ → ℝ := fun θ => 2 * Real.pi * step 4 5 θ with hφdef
  have hφs : ContDiff ℝ ∞ φ := contDiff_const.mul (contDiff_step 4 5)
  have hφ0 : ∀ θ : ℝ, θ ≤ 4 → φ θ = 0 := fun θ hθ => by
    simp [hφdef, step_of_le (by norm_num : (4 : ℝ) < 5) hθ]
  have hφ1 : ∀ θ : ℝ, 5 ≤ θ → φ θ = 2 * Real.pi := fun θ hθ => by
    simp [hφdef, step_of_ge (by norm_num : (4 : ℝ) < 5) hθ]
  have hφm : Monotone φ := fun x y hxy =>
    mul_le_mul_of_nonneg_left (monotone_step (by norm_num) hxy) (by positivity)
  obtain ⟨Φ, hΦ, hΦp, hΦe⟩ := exists_reparam_extension hφs (fun θ hθ => hφ0 θ (by linarith))
    (fun θ hθ => hφ1 θ (by linarith))
  have hΦ0 : Φ 0 = 0 := by rw [hΦe 0 ⟨le_rfl, by positivity⟩, hφ0 0 (by norm_num)]
  have hstd : ∀ (j : Fin n) (θ : ℝ), θ ≤ 4 → strandPos w j (φ θ) = ((n : ℝ) - j.val, 0) :=
    fun j θ hθ => by simp [hφ0 θ hθ, strandPos, strand_zero, pagePos]
  let P : ℝ → ℝ := fun θ => step (1 / 2) (3 / 4) θ - step 3 (13 / 4) θ
  let Q : ℝ → ℝ := fun θ => step (1 / 4) (1 / 2) θ - step (13 / 4) (7 / 2) θ
  have hP : ∀ θ, 0 ≤ P θ ∧ P θ ≤ 1 ∧ (θ ≤ 1 / 2 ∨ 13 / 4 ≤ θ → P θ = 0) := fun θ => by
    refine ⟨?_, by simp only [P]; linarith [step_le_one (1 / 2) (3 / 4) θ, step_nonneg 3 (13 / 4) θ],
      ?_⟩
    · simp only [P]
      rcases le_total θ 3 with h | h
      · rw [step_of_le (by norm_num) h]; linarith [step_nonneg (1 / 2) (3 / 4) θ]
      · rw [step_of_ge (by norm_num) (show (3 / 4 : ℝ) ≤ θ by linarith)]
        linarith [step_le_one 3 (13 / 4) θ]
    · rintro (h | h) <;> simp only [P]
      · rw [step_of_le (by norm_num) h, step_of_le (by norm_num) (by linarith), sub_zero]
      · rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) h, sub_self]
  have hQ : ∀ θ, (1 / 2 ≤ θ → θ ≤ 13 / 4 → Q θ = 1) ∧ (θ ≤ 1 / 4 ∨ 7 / 2 ≤ θ → Q θ = 0) :=
    fun θ => by
      refine ⟨fun h h' => ?_, ?_⟩
      · simp only [Q]
        rw [step_of_ge (by norm_num) h, step_of_le (by norm_num) h', sub_zero]
      · rintro (h | h) <;> simp only [Q]
        · rw [step_of_le (by norm_num) h, step_of_le (by norm_num) (by linarith), sub_zero]
        · rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) h, sub_self]
  let gr : (ℝ → ℝ) → Fin n → ℝ → ℝ := fun p j θ =>
    (strandPos w j (φ θ)).1 + if j = k then p θ * (1 / 2 - ((n : ℝ) - k.val)) else 0
  let gz : (ℝ → ℝ) → Fin n → ℝ → ℝ := fun q j θ =>
    (strandPos w j (φ θ)).2 + if j = k then q θ else 0
  have h1k : (1 : ℝ) ≤ (n : ℝ) - k.val := by
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith
  have hsm : ∀ p q : ℝ → ℝ, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q → (∀ θ ≤ 0, p θ = 0 ∧ q θ = 0) →
      (∀ θ, 2 * Real.pi ≤ θ → p θ = 0 ∧ q θ = 0) →
      (∀ j, ContDiff ℝ ∞ (monodromyExtend π (gr p) j)) ∧
        ∀ j, ContDiff ℝ ∞ (monodromyExtend π (gz q) j) := by
    intro p q hp hq h0 h1
    have hend : ∀ j θ, 2 * Real.pi ≤ θ →
        strandPos w j (φ θ) = ((n : ℝ) - (π j).val, 0) := fun j θ hθ => by
      rw [hφ1 θ (by linarith), ← zero_add (2 * Real.pi), strandPos_add_two_pi]
      simp [strandPos, strand_zero, pagePos, π]
    refine ⟨contDiff_monodromyExtend (fun j => ?_) (fun j => (n : ℝ) - j.val)
      (fun j θ hθ => ?_) (fun j θ hθ => ?_),
      contDiff_monodromyExtend (fun j => ?_) (fun _ => 0) (fun j θ hθ => ?_) (fun j θ hθ => ?_)⟩
    · refine ((hcw.contDiff_r j).comp hφs).add ?_
      split_ifs <;> [exact hp.mul contDiff_const; exact contDiff_const]
    · simp [gr, hstd j θ (by linarith), (h0 θ hθ).1]
    · simp [gr, hend j θ hθ, (h1 θ hθ).1]
    · refine ((hcw.contDiff_z j).comp hφs).add ?_
      split_ifs <;> [exact hq; exact contDiff_const]
    · simp [gz, hstd j θ (by linarith), (h0 θ hθ).2]
    · simp [gz, hend j θ hθ, (h1 θ hθ).2]
  have hQs : ContDiff ℝ ∞ Q := (contDiff_step _ _).sub (contDiff_step _ _)
  obtain ⟨hr₀, hz₁⟩ := hsm (fun _ => 0) Q contDiff_const hQs
    (fun θ hθ => ⟨rfl, (hQ θ).2 (Or.inl (by linarith))⟩)
    fun θ hθ => ⟨rfl, (hQ θ).2 (Or.inr (by linarith))⟩
  obtain ⟨hr₁, -⟩ := hsm P Q ((contDiff_step _ _).sub (contDiff_step _ _)) hQs
    (fun θ hθ => ⟨(hP θ).2.2 (Or.inl (by linarith)), (hQ θ).2 (Or.inl (by linarith))⟩)
    fun θ hθ => ⟨(hP θ).2.2 (Or.inr (by linarith)), (hQ θ).2 (Or.inr (by linarith))⟩
  have hc₀ : IsConfLoop π (fun j θ => (strandPos w j (Φ θ)).1)
      (fun j θ => (strandPos w j (Φ θ)).2) := hcw.comp_reparam hΦ hΦp
  -- the lift keeps the radial order
  have hpat₁ : ∀ θ a b, a ≠ b →
      0 < ((strandPos w a (Φ θ)).1 - (strandPos w b (Φ θ)).1) *
          (monodromyExtend π (gr fun _ => 0) a θ - monodromyExtend π (gr fun _ => 0) b θ) ∨
        0 < ((strandPos w a (Φ θ)).2 - (strandPos w b (Φ θ)).2) *
          (monodromyExtend π (gz Q) a θ - monodromyExtend π (gz Q) b θ) := by
    intro θ a b hab
    refine forall_of_forall_Ico (π := π) (P := fun a b θ =>
      0 < ((strandPos w a (Φ θ)).1 - (strandPos w b (Φ θ)).1) *
          (monodromyExtend π (gr fun _ => 0) a θ - monodromyExtend π (gr fun _ => 0) b θ) ∨
        0 < ((strandPos w a (Φ θ)).2 - (strandPos w b (Φ θ)).2) *
          (monodromyExtend π (gz Q) a θ - monodromyExtend π (gz Q) b θ))
      (fun a b θ => by
        simp only [monodromyExtend_add_two_pi, hc₀.shift_r, hc₀.shift_z])
      (fun θ hθ a b hab => ?_) θ a b hab
    simp only [monodromyExtend_of_mem_Ico _ _ _ hθ, hΦe θ hθ]
    rcases le_or_gt θ 4 with h | h
    · refine Or.inl ?_
      simp only [gr, hstd _ _ h, zero_mul, ite_self, add_zero]
      exact mul_self_pos.2 (sub_ne_zero.2 fun e => hab (Fin.ext (by exact_mod_cast (by linarith :
        (a.val : ℝ) = b.val))))
    · simp only [gr, gz, zero_mul, ite_self, add_zero, (hQ θ).2 (Or.inr (by linarith))]
      rcases hcw.ne_or_ne (φ θ) hab with h' | h'
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h'))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h'))
  have hpos₀ : ∀ j θ, 1 / 2 ≤ monodromyExtend π (gr fun _ => 0) j θ ∧
      1 / 2 ≤ monodromyExtend π (gr P) j θ := fun j θ => by
    refine forall_of_forall_Ico_single (π := π) (P := fun j θ =>
      1 / 2 ≤ monodromyExtend π (gr fun _ => 0) j θ ∧ 1 / 2 ≤ monodromyExtend π (gr P) j θ)
      (fun j θ => by simp only [monodromyExtend_add_two_pi]) (fun θ hθ j => ?_) θ j
    simp only [monodromyExtend_of_mem_Ico _ _ _ hθ, gr]
    have h1 := one_le_strandPos_fst w j (φ θ)
    refine ⟨by split_ifs <;> linarith, ?_⟩
    split_ifs with h
    · rcases le_or_gt θ 4 with h4 | h4
      · subst h
        rw [hstd _ _ h4]
        nlinarith [(hP θ).1, (hP θ).2.1]
      · rw [(hP θ).2.2 (Or.inr (by linarith))]
        linarith
    · linarith
  have hc₁ : IsConfLoop π (monodromyExtend π (gr fun _ => 0)) (monodromyExtend π (gz Q)) :=
    IsConfLoop.of_pattern hc₀ hr₀ hz₁ (fun j θ => by linarith [(hpos₀ j θ).1])
      (monodromyExtend_add_two_pi π _) (monodromyExtend_add_two_pi π _) hpat₁
  -- while the strand moves inwards it is above the others
  have hpat₂ : ∀ θ a b, a ≠ b →
      0 < (monodromyExtend π (gr fun _ => 0) a θ - monodromyExtend π (gr fun _ => 0) b θ) *
          (monodromyExtend π (gr P) a θ - monodromyExtend π (gr P) b θ) ∨
        0 < (monodromyExtend π (gz Q) a θ - monodromyExtend π (gz Q) b θ) *
          (monodromyExtend π (gz Q) a θ - monodromyExtend π (gz Q) b θ) := by
    intro θ a b hab
    refine forall_of_forall_Ico (π := π) (P := fun a b θ =>
      0 < (monodromyExtend π (gr fun _ => 0) a θ - monodromyExtend π (gr fun _ => 0) b θ) *
          (monodromyExtend π (gr P) a θ - monodromyExtend π (gr P) b θ) ∨
        0 < (monodromyExtend π (gz Q) a θ - monodromyExtend π (gz Q) b θ) *
          (monodromyExtend π (gz Q) a θ - monodromyExtend π (gz Q) b θ))
      (fun a b θ => by simp only [monodromyExtend_add_two_pi])
      (fun θ hθ a b hab => ?_) θ a b hab
    simp only [monodromyExtend_of_mem_Ico _ _ _ hθ]
    by_cases hm : (a = k ∨ b = k) ∧ 1 / 2 < θ ∧ θ < 13 / 4
    · refine Or.inr (mul_self_pos.2 ?_)
      simp only [gz, hstd _ _ (show θ ≤ 4 by linarith [hm.2.2]),
        (hQ θ).1 hm.2.1.le hm.2.2.le]
      rcases hm.1 with rfl | rfl
      · simp [Ne.symm hab]
      · simp [hab]
    · have hPab : ∀ j, (j = a ∨ j = b) → gr P j θ = gr (fun _ => 0) j θ := fun j hj => by
        simp only [gr]
        split_ifs with h
        · rw [not_and, not_and, not_lt] at hm
          have : P θ = 0 := by
            rcases le_or_gt θ (1 / 2) with h' | h'
            · exact (hP θ).2.2 (Or.inl h')
            · exact (hP θ).2.2 (Or.inr (hm (by rcases hj with rfl | rfl <;> simp [h]) h'))
          rw [this]
        · rfl
      rw [hPab a (Or.inl rfl), hPab b (Or.inr rfl)]
      have := hc₁.ne_or_ne θ hab
      simp only [monodromyExtend_of_mem_Ico _ _ _ hθ] at this
      rcases this with h | h
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))
  have hc₂ : IsConfLoop π (monodromyExtend π (gr P)) (monodromyExtend π (gz Q)) :=
    IsConfLoop.of_pattern hc₁ hr₁ hz₁ (fun j θ => by linarith [(hpos₀ j θ).2])
      (monodromyExtend_add_two_pi π _) (monodromyExtend_add_two_pi π _) hpat₂
  set r := monodromyExtend π (gr P) with hr
  set z := monodromyExtend π (gz Q) with hz
  have hend : ∀ j, gr P j (2 * Real.pi) = gr P (π j) 0 ∧ gz Q j (2 * Real.pi) = gz Q (π j) 0 := by
    intro j
    simp only [gr, gz, hφ1 (2 * Real.pi) (by linarith), (hP (2 * Real.pi)).2.2 (Or.inr (by linarith)),
      (hQ (2 * Real.pi)).2 (Or.inr (by linarith)), (hP 0).2.2 (Or.inl (by norm_num)),
      (hQ 0).2 (Or.inl (by norm_num)), zero_mul, ite_self, add_zero, hstd _ 0 (by norm_num)]
    rw [← zero_add (2 * Real.pi), strandPos_add_two_pi]
    simp [strandPos, strand_zero, pagePos, π]
  have hre : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ j, r j θ = gr P j θ ∧ z j θ = gz Q j θ :=
    fun θ hθ j => ⟨monodromyExtend_of_mem_Icc (fun j => (hend j).1) j hθ,
      monodromyExtend_of_mem_Icc (fun j => (hend j).2) j hθ⟩
  have hval : ∀ θ, 0 ≤ θ → θ ≤ 4 → ∀ j,
      r j θ = ((n : ℝ) - j.val) + (if j = k then P θ * (1 / 2 - ((n : ℝ) - k.val)) else 0) ∧
        z j θ = if j = k then Q θ else 0 := fun θ h0 h4 j => by
    rw [(hre θ ⟨h0, by linarith⟩ j).1, (hre θ ⟨h0, by linarith⟩ j).2]
    simp [gr, gz, hstd j θ h4]
  have hne : ∀ b, b ≠ k → (b.val : ℝ) ≠ k.val := fun b hb e => hb (Fin.ext (by exact_mod_cast e))
  have hb1 : ∀ b : Fin n, (1 : ℝ) ≤ (n : ℝ) - b.val := fun b => by
    have : (b.val : ℝ) + 1 ≤ n := by exact_mod_cast b.isLt
    linarith
  -- the word before the window
  obtain ⟨u, hu⟩ := exists_readsOn_of_move (r := r) (z := z) (a₀ := k)
    (ρ := fun b => (n : ℝ) - b.val) (ζ := fun _ => 0) (ρ₀ := (n : ℝ) - k.val) (ζ₀ := 1)
    (Δr := 1 / 2 - ((n : ℝ) - k.val)) (Δz := 0) (u := step (1 / 2) (3 / 4))
    (e := Equiv.refl (Fin n)) (α := 1 / 2) (β := 3 / 4) (by norm_num)
    (fun θ hθ b hb => by
      simp [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) b).1, hb])
    (fun θ hθ b hb => by
      simp [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) b).2, hb])
    (fun θ hθ => by
      rw [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) k).1, if_pos rfl]
      simp only [P]
      rw [step_of_le (by norm_num) (show θ ≤ 3 by linarith [hθ.2]), sub_zero])
    (fun θ hθ => by
      rw [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) k).2, if_pos rfl,
        (hQ θ).1 hθ.1 (by linarith [hθ.2])]
      ring)
    (continuous_step _ _).continuousOn ((monotone_step (by norm_num)).monotoneOn _)
    (step_right (by norm_num))
    (fun θ hθ b hb _ => by
      rw [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) k).2, if_pos rfl,
        (hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) b).2, if_neg hb,
        (hQ θ).1 hθ.1 (by linarith [hθ.2])]
      norm_num)
    (fun b _ e => by linarith [hb1 b])
    (fun a b hab => by
      rw [(hval (1 / 2) (by norm_num) (by norm_num) a).1,
        (hval (1 / 2) (by norm_num) (by norm_num) b).1, (hP (1 / 2)).2.2 (Or.inl le_rfl)]
      simp only [zero_mul, ite_self, add_zero]
      have : (a.val : ℝ) < b.val := by exact_mod_cast hab
      linarith)
  set e₁ := slotsAfter u (Equiv.refl (Fin n)) with he₁
  -- in the window
  have hwin : ∀ θ ∈ Icc (3 / 4 : ℝ) 3, ∀ j,
      r j θ = (if j = k then 1 / 2 else (n : ℝ) - j.val) ∧ z j θ = if j = k then 1 else 0 := by
    intro θ hθ j
    rw [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) j).1,
      (hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) j).2]
    have hPθ : P θ = 1 := by
      simp only [P]
      rw [step_of_ge (by norm_num) hθ.1, step_of_le (by norm_num) hθ.2, sub_zero]
    rw [hPθ, (hQ θ).1 (by linarith [hθ.1]) (by linarith [hθ.2])]
    split_ifs with h
    · subst h; exact ⟨by ring, rfl⟩
    · exact ⟨by ring, rfl⟩
  have hidle : ∀ θ ∈ Icc (3 / 4 : ℝ) 3, ∀ a b, e₁ a < e₁ b → r b θ < r a θ := fun θ hθ a b h => by
    have := hu.idle_end a b h
    rw [(hwin _ (left_mem_Icc.2 (by norm_num)) a).1,
      (hwin _ (left_mem_Icc.2 (by norm_num)) b).1] at this
    rw [(hwin θ hθ a).1, (hwin θ hθ b).1]
    exact this
  have hA : ReadsOn r z u (Equiv.refl (Fin n)) 0 1 := by
    refine ReadsOn.extend_left (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun θ hθ a b hab => ?_) ?_
    · rw [(hval θ hθ.1 (by linarith [hθ.2]) a).1, (hval θ hθ.1 (by linarith [hθ.2]) b).1,
        (hP θ).2.2 (Or.inl hθ.2)]
      simp only [zero_mul, ite_self, add_zero]
      have : (a.val : ℝ) < b.val := by exact_mod_cast hab
      linarith
    · have := hu.append (w' := []) (γ := 1)
        ⟨by norm_num, fun θ hθ a b h => hidle θ ⟨hθ.1, by linarith [hθ.2]⟩ a b h⟩
      rwa [List.append_nil] at this
  have hlast : (e₁ k).val + 1 = n := by
    by_contra hne'
    have := (e₁ k).isLt
    let b := e₁.symm ⟨(e₁ k).val + 1, by omega⟩
    have hb : b ≠ k := fun e => by
      have := congrArg (fun j => (e₁ j).val) e
      simp [b] at this
    have h := hidle 1 ⟨by norm_num, by norm_num⟩ k b (by simp [b, Fin.lt_def])
    rw [(hwin 1 ⟨by norm_num, by norm_num⟩ k).1, if_pos rfl,
      (hwin 1 ⟨by norm_num, by norm_num⟩ b).1, if_neg hb] at h
    linarith [hb1 b]
  -- the word after the window
  obtain ⟨u', hu'⟩ := exists_readsOn_of_move (r := r) (z := z) (a₀ := k)
    (ρ := fun b => (n : ℝ) - b.val) (ζ := fun _ => 0) (ρ₀ := 1 / 2) (ζ₀ := 1)
    (Δr := (n : ℝ) - k.val - 1 / 2) (Δz := 0) (u := step 3 (13 / 4))
    (e := e₁) (α := 3) (β := 13 / 4) (by norm_num)
    (fun θ hθ b hb => by
      simp [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) b).1, hb])
    (fun θ hθ b hb => by
      simp [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) b).2, hb])
    (fun θ hθ => by
      rw [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) k).1, if_pos rfl]
      simp only [P]
      rw [step_of_ge (by norm_num) (show (3 / 4 : ℝ) ≤ θ by linarith [hθ.1])]
      ring)
    (fun θ hθ => by
      rw [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) k).2, if_pos rfl,
        (hQ θ).1 (by linarith [hθ.1]) hθ.2]
      ring)
    (continuous_step _ _).continuousOn ((monotone_step (by norm_num)).monotoneOn _)
    (step_right (by norm_num))
    (fun θ hθ b hb _ => by
      rw [(hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) k).2, if_pos rfl,
        (hval θ (by linarith [hθ.1]) (by linarith [hθ.2]) b).2, if_neg hb,
        (hQ θ).1 (by linarith [hθ.1]) hθ.2]
      norm_num)
    (fun b hb e => hne b hb (by linarith))
    (fun a b h => hidle 3 ⟨by norm_num, le_rfl⟩ a b h)
  have hback : ∀ θ ∈ Icc (13 / 4 : ℝ) 4, ∀ j, r j θ = (n : ℝ) - j.val := fun θ hθ j => by
    rw [(hval θ (by linarith [hθ.1]) hθ.2 j).1, (hP θ).2.2 (Or.inr hθ.1)]
    simp
  have hrefl : slotsAfter u' e₁ = Equiv.refl (Fin n) :=
    eq_refl_of_order (x := fun j => r j (13 / 4)) hu'.idle_end fun a b hab => by
      rw [hback _ (left_mem_Icc.2 (by norm_num)) a, hback _ (left_mem_Icc.2 (by norm_num)) b]
      have : (a.val : ℝ) < b.val := by exact_mod_cast hab
      linarith
  have hw : ReadsOn r z w (Equiv.refl (Fin n)) (13 / 4) (2 * Real.pi) := by
    refine ReadsOn.extend_left (by norm_num : (13 / 4 : ℝ) ≤ 4) (fun θ hθ a b hab => ?_) ?_
    · rw [hback θ hθ a, hback θ hθ b]
      have : (a.val : ℝ) < b.val := by exact_mod_cast hab
      linarith
    · refine (readsOn_comp_monotone (r := fun j θ => (strandPos w j θ).1)
        (z := fun j θ => (strandPos w j θ).2) (r' := fun j θ => (strandPos w j (φ θ)).1)
        (z' := fun j θ => (strandPos w j (φ θ)).2) hφs.continuous hφm (fun _ _ => rfl)
        (fun _ _ => rfl) (by linarith) ?_).congr (fun θ hθ j => ?_) (fun θ hθ j => ?_)
      · rw [hφ0 4 le_rfl, hφ1 _ (by linarith)]
        exact readsOn_strandPos w
      · rw [(hre θ ⟨by linarith [hθ.1], hθ.2⟩ j).1]
        simp [gr, (hP θ).2.2 (Or.inr (by linarith [hθ.1]))]
      · rw [(hre θ ⟨by linarith [hθ.1], hθ.2⟩ j).2]
        simp [gz, (hQ θ).2 (Or.inr (by linarith [hθ.1]))]
  have hstart : ∀ j, r j 0 = (n : ℝ) - j.val ∧ z j 0 = 0 := fun j => by
    rw [(hval 0 le_rfl (by norm_num) j).1, (hval 0 le_rfl (by norm_num) j).2,
      (hP 0).2.2 (Or.inl (by norm_num)), (hQ 0).2 (Or.inl (by norm_num))]
    simp
  have hS0 : ∀ j : Fin n, ((strandPos w j 0).1, (strandPos w j 0).2) ∉ S := fun j => by
    simpa [strandPos, strand_zero, pagePos] using hS j
  have h0 : ∀ (p : ℝ → ℝ) j, p 0 = 0 → monodromyExtend π (gr p) j 0 = (n : ℝ) - j.val :=
    fun p j hp => by
      rw [monodromyExtend_of_mem_Ico _ _ _ ⟨le_rfl, by positivity⟩]
      simp [gr, hp, hstd j 0 (by norm_num)]
  refine ⟨u, u' ++ w, r, z, ((RestHomotopic.comp_reparam hcw hS0 hΦ hΦp hΦ0).trans
    (RestHomotopic.of_pattern hc₀ hc₁ hpat₁ fun j v _ => ?_)).trans
      (RestHomotopic.of_pattern hc₁ hc₂ hpat₂ fun j v _ => ?_), hA, ?_, hlast,
    fun θ hθ => hwin θ ⟨by linarith [hθ.1], hθ.2⟩, hstart, fun j θ => (hpos₀ j θ).2⟩
  · rw [hΦ0, h0 (fun _ => 0) j rfl, (hstart j).2]
    have := hS0 j
    simp [strandPos, strand_zero, pagePos] at this ⊢
    convert this using 3; ring
  · rw [h0 (fun _ => 0) j rfl, (hstart j).2, (hstart j).1]
    convert hS j using 3 <;> ring
  · exact hu'.append (by rwa [hrefl])

end FieldTheoryResults.Orbifold

end
