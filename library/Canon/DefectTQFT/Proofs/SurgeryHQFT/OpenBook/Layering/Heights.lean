/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Separation.PerfectlyNormal
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Real.Basic

/-!
# Heights for a sequence of open sets

Given open sets in an order, each with a closed core, there are heights of stages that rise
exactly over the open set of a step, by a whole share over its core.  Where the later sets keep
away from the interior of a core the height stands still.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.IsHeights`: the properties of the heights.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.exists_isHeights`: heights exist.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {X : Type*} [TopologicalSpace X]

/-- Heights of the stages of steps over the open sets `O k` with cores `C k`: they rise from zero
to one exactly over the sets, and by at least the share of the step over its core. -/
structure IsHeights {F : ℕ} (O C : Fin F → Set X) (h : ℕ → X → ℝ) : Prop where
  /-- The first stage is at height zero. -/
  zero : ∀ p, h 0 p = 0
  /-- The last stage is at height one over the sets. -/
  last : ∀ p ∈ ⋃ k, O k, h F p = 1
  /-- No stage is above height one. -/
  le_one : ∀ j ≤ F, ∀ p, h j p ≤ 1
  /-- The stages rise. -/
  le_succ : ∀ (k : Fin F) p, h k p ≤ h (k + 1) p
  /-- A step rises exactly over its set. -/
  lt_succ_iff : ∀ (k : Fin F), ∀ p ∈ ⋃ l, O l, h k p < h (k + 1) p ↔ p ∈ O k
  /-- The heights are continuous over the sets. -/
  continuousOn : ∀ j ≤ F, ContinuousOn (h j) (⋃ k, O k)
  /-- Over the core of a step the stage before it is below the share of the step. -/
  le_of_mem : ∀ (k : Fin F), ∀ p ∈ C k, h k p ≤ k / F
  /-- Over the core of a step the stage after it is above the share of the step. -/
  ge_of_mem : ∀ (k : Fin F), ∀ p ∈ C k, ((k : ℝ) + 1) / F ≤ h (k + 1) p
  /-- Away from all earlier sets a stage is at height zero. -/
  eventually_eq_zero : ∀ j ≤ F, ∀ p, (∀ l : Fin F, (l : ℕ) < j → p ∉ closure (O l)) →
    ∀ᶠ q in 𝓝 p, h j q = 0
  /-- Inside a core away from all later sets the later stages are at height one. -/
  eventually_eq_one : ∀ (k : Fin F) j, (k : ℕ) < j → j ≤ F → ∀ p ∈ interior (C k),
    (∀ l : Fin F, (k : ℕ) < l → p ∉ closure (O l)) → ∀ᶠ q in 𝓝 p, h j q = 1
  /-- Between the insides of two cores, away from the sets between them, the height stands still. -/
  eventually_eq : ∀ (k m : Fin F) j, (k : ℕ) < j → j ≤ m → ∀ p ∈ interior (C k),
    p ∈ interior (C m) → (∀ l : Fin F, (k : ℕ) < l → (l : ℕ) < j → p ∉ closure (O l)) →
      ∀ᶠ q in 𝓝 p, h j q = ((k : ℝ) + 1) / F

/-- A weight that is positive exactly on an open set and one on a closed set inside. -/
theorem exists_weight [PerfectlyNormalSpace X] {O C : Set X} (hO : IsOpen O) (hC : IsClosed C)
    (hCO : C ⊆ O) : ∃ u : C(X, ℝ), (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, 0 < u x ↔ x ∈ O) ∧
      ∀ x ∈ C, u x = 1 := by
  obtain ⟨f, hf, hfI⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance _ hO.isClosed_compl
  obtain ⟨g, hg0, hg1, hgI⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl hC
    (disjoint_compl_left.mono_right hCO)
  refine ⟨⟨fun x => max (f x) (g x), f.continuous.max g.continuous⟩,
    fun x => ⟨le_max_of_le_left (hfI x).1, max_le (hfI x).2 (hgI x).2⟩,
    fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x hx => ?_⟩
  · by_contra hx
    have e : f x = 0 := (Set.ext_iff.1 hf x).1 hx
    simp [e, hg0 hx] at h
  · exact lt_max_of_lt_left ((hfI x).1.lt_of_ne' fun e => (Set.ext_iff.1 hf x).2 e h)
  · exact le_antisymm (max_le (hfI x).2 (hgI x).2) ((hg1 hx).symm.le.trans (le_max_right _ _))

/-- **Heights exist.** -/
theorem exists_isHeights [PerfectlyNormalSpace X] {F : ℕ} {O C : Fin F → Set X}
    (hO : ∀ k, IsOpen (O k)) (hC : ∀ k, IsClosed (C k)) (hCO : ∀ k, C k ⊆ O k) :
    ∃ h, IsHeights O C h := by
  classical
  choose u huI hu hu1 using fun k => exists_weight (hO k) (hC k) (hCO k)
  set a : ℕ → X → ℝ := fun j => Nat.rec (fun _ => 0)
    (fun j aj p => if hj : j < F then aj p + u ⟨j, hj⟩ p * ((j : ℝ) + 1 - aj p) else aj p) j
  have hsucc : ∀ (k : Fin F) p, a (k + 1) p = a k p + u k p * ((k : ℝ) + 1 - a k p) :=
    fun k p => dif_pos k.isLt
  have hle : ∀ j p, a j p ≤ j := by
    intro j p
    induction j with
    | zero => simp [a]
    | succ j ih =>
      push_cast
      show (if hj : j < F then _ else _) ≤ _
      split_ifs with hj
      · nlinarith [(huI ⟨j, hj⟩ p).2, (huI ⟨j, hj⟩ p).1]
      · linarith
  have hmono : ∀ p, Monotone fun j => a j p := fun p => monotone_nat_of_le_succ fun j => by
    show a j p ≤ if hj : j < F then _ else _
    split_ifs with hj
    · nlinarith [(huI ⟨j, hj⟩ p).1, hle j p]
    · exact le_rfl
  have hnn : ∀ j p, 0 ≤ a j p := fun j p => hmono p (Nat.zero_le j)
  have hlt : ∀ (k : Fin F) p, p ∈ O k → a k p < a (k + 1) p := fun k p hp => by
    rw [hsucc]
    nlinarith [(hu k p).2 hp, hle k p]
  have hstill : ∀ {i j : ℕ}, i ≤ j → j ≤ F → ∀ {p},
      (∀ l : Fin F, i ≤ (l : ℕ) → (l : ℕ) < j → p ∉ O l) → a j p = a i p := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ _ => rfl
    | succ j hij ih =>
      intro hj p hp
      have h0 : u ⟨j, hj⟩ p = 0 := le_antisymm
        (not_lt.1 fun h => hp ⟨j, hj⟩ hij (Nat.lt_succ_self j) ((hu _ p).1 h)) (huI _ p).1
      rw [show a (j + 1) p = a j p + _ from hsucc ⟨j, hj⟩ p, h0, zero_mul, add_zero]
      exact ih (Nat.le_of_succ_le hj) fun l h h' => hp l h (h'.trans (Nat.lt_succ_self j))
  have hcore : ∀ (k : Fin F), ∀ p ∈ C k, a (k + 1) p = (k : ℝ) + 1 := fun k p hp => by
    rw [hsucc, hu1 k p hp]; ring
  have hcont : ∀ j, Continuous (a j) := by
    intro j
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      show Continuous fun p => if hj : j < F then _ else _
      by_cases hj : j < F
      · simp only [dif_pos hj]
        exact ih.add ((u ⟨j, hj⟩).continuous.mul (continuous_const.sub ih))
      · simpa only [dif_neg hj] using ih
  have hpos : ∀ p ∈ ⋃ k, O k, 0 < a F p := fun p hp => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    exact (hnn k p).trans_lt ((hlt k p hk).trans_le (hmono p k.isLt))
  -- the top is stretched to the number of steps
  set ψ : X → ℝ → ℝ := fun p t =>
    t + ((F : ℝ) - a F p) * max 0 (t - max (a F p - 1) 0) / min 1 (a F p) with hψ
  have hψmono : ∀ p, Monotone (ψ p) := fun p s t hst => by
    have := sub_nonneg.2 (hle F p)
    have := le_min zero_le_one (hnn F p)
    simp only [hψ]
    gcongr
  have hψstrict : ∀ p, StrictMono (ψ p) := fun p s t hst => by
    have := sub_nonneg.2 (hle F p)
    have := le_min zero_le_one (hnn F p)
    simp only [hψ]
    refine add_lt_add_of_lt_of_le hst ?_
    gcongr
  have hψge : ∀ p t, t ≤ ψ p t := fun p t =>
    le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.2 (hle F p)) (le_max_left _ _)) (le_min zero_le_one (hnn F p)))
  have hψlow : ∀ p t, t ≤ max (a F p - 1) 0 → ψ p t = t := fun p t ht => by
    simp [hψ, max_eq_left (sub_nonpos.2 ht)]
  have hψtop : ∀ p, 0 < a F p → ψ p (a F p) = F := fun p hp => by
    have e : max 0 (a F p - max (a F p - 1) 0) = min 1 (a F p) := by
      rcases le_total 1 (a F p) with h | h
      · rw [max_eq_left (sub_nonneg.2 h), min_eq_left h, sub_sub_cancel, max_eq_right zero_le_one]
      · rw [max_eq_right (sub_nonpos.2 h), min_eq_right h, sub_zero, max_eq_right hp.le]
    simp only [hψ, e]
    rw [mul_div_assoc, div_self (lt_min one_pos hp).ne', mul_one, add_sub_cancel]
  refine ⟨fun j p => ψ p (a j p) / F, ⟨fun p => ?_, fun p hp => ?_, fun j hj p => ?_,
    fun k p => div_le_div_of_nonneg_right (hψmono p (hmono p (Nat.le_succ k))) (Nat.cast_nonneg F),
    fun k p hp => ?_, fun j hj => ?_, fun k p hp => ?_, fun k p hp => ?_, fun j hj p hp => ?_,
    fun k j hkj hj p hp hl => ?_, fun k m j hkj hjm p hp hpm hl => ?_⟩⟩
  · rw [hψlow p (a 0 p) (le_max_right _ _)]
    exact zero_div _
  · obtain ⟨k, -⟩ := mem_iUnion.1 hp
    have : (0 : ℝ) < F := Nat.cast_pos.2 (Fin.pos k)
    rw [hψtop p (hpos p hp), div_self this.ne']
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg F)
    rcases (hnn F p).eq_or_lt' with h | h
    · rw [hψlow p _ ((hmono p hj).trans (h.le.trans (le_max_right _ _)))]
      exact (hle j p).trans (Nat.cast_le.2 hj)
    · exact (hψmono p (hmono p hj)).trans (hψtop p h).le
  · have : (0 : ℝ) < F := Nat.cast_pos.2 (Fin.pos k)
    rw [div_lt_div_iff_of_pos_right this, (hψstrict p).lt_iff_lt]
    refine ⟨fun h => by_contra fun hk => h.ne ?_, hlt k p⟩
    refine (hstill (Nat.le_succ k) k.isLt fun l h₁ h₂ => ?_).symm
    obtain rfl : l = k := Fin.ext (by omega)
    exact hk
  · refine ContinuousOn.div_const ((hcont j).continuousOn.add (ContinuousOn.div ?_ ?_ ?_)) _
    · exact ((continuous_const.sub (hcont F)).mul (continuous_const.max
        ((hcont j).sub (((hcont F).sub continuous_const).max continuous_const)))).continuousOn
    · exact (continuous_const.min (hcont F)).continuousOn
    · exact fun p hp => (lt_min one_pos (hpos p hp)).ne'
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg F)
    rw [hψlow]
    · exact hle k p
    · refine le_max_of_le_left ?_
      have h1 : a (k + 1) p ≤ a F p := hmono p k.isLt
      linarith [hcore k p hp, hle k p]
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg F)
    exact (hcore k p hp).ge.trans (hψge p _)
  · filter_upwards [eventually_all.2 fun l : Fin F =>
      if hl : (l : ℕ) < j then
        (isClosed_closure.isOpen_compl.eventually_mem (hp l hl)).mono
          fun q (h : q ∈ (closure (O l))ᶜ) (_ : (l : ℕ) < j) hq => h (subset_closure hq)
      else Eventually.of_forall fun _ h => absurd h hl] with q hq
    have e : a j q = 0 := hstill (Nat.zero_le j) hj fun l _ h => hq l h
    rw [hψlow q _ (e.le.trans (le_max_right _ _)), e, zero_div]
  · have : (0 : ℝ) < F := Nat.cast_pos.2 (Fin.pos k)
    filter_upwards [isOpen_interior.eventually_mem hp, eventually_all.2 fun l : Fin F =>
      if hkl : (k : ℕ) < l then
        (isClosed_closure.isOpen_compl.eventually_mem (hl l hkl)).mono
          fun q (h : q ∈ (closure (O l))ᶜ) (_ : (k : ℕ) < l) hq => h (subset_closure hq)
      else Eventually.of_forall fun _ h => absurd h hkl] with q hqC hq
    have ej : a j q = a (k + 1) q := hstill hkj hj fun l h _ => hq l h
    have eF : a F q = a (k + 1) q := hstill k.isLt le_rfl fun l h _ => hq l h
    rw [ej, ← eF, hψtop q (by rw [eF, hcore k q (interior_subset hqC)]; positivity),
      div_self this.ne']
  · filter_upwards [isOpen_interior.eventually_mem hp, isOpen_interior.eventually_mem hpm,
      eventually_all.2 fun l : Fin F =>
        if hkl : (k : ℕ) < l ∧ (l : ℕ) < j then
          (isClosed_closure.isOpen_compl.eventually_mem (hl l hkl.1 hkl.2)).mono
            fun q (h : q ∈ (closure (O l))ᶜ) (_ : (k : ℕ) < l ∧ (l : ℕ) < j) hq =>
              h (subset_closure hq)
        else Eventually.of_forall fun _ h => absurd h hkl] with q hqk hqm hq
    have ej : a j q = a (k + 1) q :=
      hstill hkj (hjm.trans m.isLt.le) fun l h h' => hq l ⟨h, h'⟩
    rw [ej, hcore k q (interior_subset hqk), hψlow]
    refine le_max_of_le_left ?_
    have h1 : a (m + 1) q ≤ a F q := hmono q m.isLt
    have h2 : ((k : ℝ) + 1) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (hkj.trans_le hjm)
    linarith [hcore m q (interior_subset hqm)]

end DefectTQFT.SurgeryHQFT.OpenBook

end
