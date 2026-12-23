/-
Closed paths of edges in the realisation of a complex.
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath
import Mathlib.Data.Int.ModEq

/-!
# Circles of edges

Vertices of a complex in a cycle of edges without repetition give a simple closed curve in its
realisation, which runs through every edge with constant speed.

## Main results

* `DefectTQFT.StratifiedComplex.exists_edgeCircle`: this curve.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {m c : ℕ} {L : Fin (m + 1) → Type u} {S : StratifiedComplex L c}

/-- The coordinates of a path through the vertices `v 0, …, v n` at the times `0, …, n`. -/
def edgeCoords (v : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℕ → ℝ :=
  ∑ j ∈ range (n + 1), Pi.single (v j) (max 0 (1 - |t - j|))

theorem continuous_edgeCoords (v : ℕ → ℕ) (n : ℕ) : Continuous (edgeCoords v n) := by
  refine continuous_finsetSum _ fun j _ => continuous_pi fun u => ?_
  simp only [Pi.single_apply]
  split_ifs <;> fun_prop

/-- Between two times the path runs through an edge. -/
theorem edgeCoords_eq {v : ℕ → ℕ} {n i : ℕ} (hi : i < n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    edgeCoords v n (i + t) = Pi.single (v i) (1 - t) + Pi.single (v (i + 1)) t := by
  have h₀ : max 0 (1 - |(i : ℝ) + t - i|) = 1 - t := by
    rw [add_sub_cancel_left, abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2])]
  have h₁ : max 0 (1 - |(i : ℝ) + t - (i + 1 : ℕ)|) = t := by
    rw [abs_of_nonpos (by push_cast; linarith [ht.2])]
    push_cast
    rw [max_eq_right (by linarith [ht.1])]
    ring
  rw [edgeCoords, Finset.sum_eq_add i (i + 1) (by omega) (fun j _ hj => ?_)
    (fun h => (h (by simp; omega)).elim) (fun h => (h (by simp; omega)).elim), h₀, h₁]
  rw [max_eq_left, Pi.single_zero]
  rcases lt_or_gt_of_ne hj.1 with h | h
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.1]
  · have h' : (i : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
    rw [abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2]

/-- **Circles of edges.**  A cycle of edges without repetition is a simple closed curve. -/
theorem exists_edgeCircle {n : ℕ} (hn : 3 ≤ n) {v : ℕ → ℕ} (hv : ∀ i j, v i = v j ↔ i ≡ j [MOD n])
    (hf : ∀ i, {v i, v (i + 1)} ∈ S.faces) :
    ∃ E : ℝ → S.Space, Continuous E ∧ E 0 = E n ∧ Set.InjOn E (Set.Ico 0 n) ∧
      ∀ i < n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (E (i + t)).1 = Pi.single (v i) (1 - t) + Pi.single (v (i + 1)) t := by
  have hne (i : ℕ) : v i ≠ v (i + 1) := fun h => by
    have := (Nat.modEq_iff_dvd' (by omega)).1 ((hv _ _).1 h)
    rw [Nat.add_sub_cancel_left, Nat.dvd_one] at this
    omega
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) n) : edgeCoords v n t ∈ S.points := by
    obtain ⟨i, hi, s, hs, rfl⟩ : ∃ i < n, ∃ s ∈ Set.Icc (0 : ℝ) 1, t = i + s := by
      rcases ht.2.eq_or_lt with rfl | h
      · exact ⟨n - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, by
          rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]⟩
      · exact ⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 h, t - ⌊t⌋₊, ⟨sub_nonneg.2 (Nat.floor_le ht.1),
          by linarith [Nat.lt_floor_add_one t]⟩, by ring⟩
    rw [edgeCoords_eq hi hs, ← edgePoint_val (hab := hne i) (h := hf i) hs.1 hs.2]
    exact Subtype.property _
  let E (t : ℝ) : S.Space :=
    ⟨edgeCoords v n (Set.projIcc 0 (n : ℝ) hn₀ t), hmem _ (Subtype.property _)⟩
  have hE {i : ℕ} (hi : i < n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (E (i + t)).1 = Pi.single (v i) (1 - t) + Pi.single (v (i + 1)) t := by
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have h : (i : ℝ) + t ∈ Set.Icc (0 : ℝ) n := ⟨add_nonneg (Nat.cast_nonneg i) ht.1,
      by linarith [ht.2]⟩
    simp only [E]
    rw [Set.projIcc_of_mem hn₀ h]
    exact edgeCoords_eq hi ht
  refine ⟨E, ?_, ?_, ?_, fun i hi t ht => hE hi ht⟩
  · exact ((continuous_edgeCoords v n).comp
      (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  · have h₀ := hE (i := 0) (by omega) (t := 0) ⟨le_rfl, zero_le_one⟩
    have h₁ := hE (i := n - 1) (by omega) (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, Nat.sub_add_cancel (by omega),
      (hv n 0).2 (by simp [Nat.ModEq])] at h₁
    refine Subtype.ext ?_
    simpa using h₀.trans (by simpa using h₁.symm)
  · have key {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) n) : ∃ i < n, ∃ a ∈ Set.Ico (0 : ℝ) 1, s = i + a :=
      ⟨⌊s⌋₊, (Nat.floor_lt hs.1).2 hs.2, s - ⌊s⌋₊, ⟨sub_nonneg.2 (Nat.floor_le hs.1),
        by linarith [Nat.lt_floor_add_one s]⟩, by ring⟩
    intro s hs t ht h
    obtain ⟨i, hi, a, ha, rfl⟩ := key hs
    obtain ⟨j, hj, b, hb, rfl⟩ := key ht
    have h := congrArg Subtype.val h
    rw [hE hi ⟨ha.1, ha.2.le⟩, hE hj ⟨hb.1, hb.2.le⟩] at h
    have h₁ := congrFun h (v i)
    have h₂ := congrFun h (v j)
    simp only [Pi.add_apply, Pi.single_apply, hne i, hne j, if_true, if_false, add_zero] at h₁ h₂
    have hij : v i = v j := by
      by_contra hij
      rw [if_neg hij, zero_add] at h₁
      rw [if_neg (Ne.symm hij), zero_add] at h₂
      have h₃ : v i = v (j + 1) := by
        by_contra h₃
        rw [if_neg h₃] at h₁
        linarith [ha.2]
      have h₄ : v j = v (i + 1) := by
        by_contra h₄
        rw [if_neg h₄] at h₂
        linarith [hb.2]
      have h₅ := ((hv _ _).1 h₃).trans (((hv _ _).1 h₄).add_right 1)
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 h₅)
      omega
    obtain rfl := ((hv i j).1 hij).eq_of_lt_of_lt hi hj
    simp only [if_true, hne i, if_false, add_zero] at h₁
    rw [show a = b by linarith]

end DefectTQFT.StratifiedComplex
