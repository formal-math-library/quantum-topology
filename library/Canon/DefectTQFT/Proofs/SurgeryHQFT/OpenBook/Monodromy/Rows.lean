/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Letter

/-!
# The monodromy on the labels of the legs

The degrees of the legs and of the circles of the holes give a row of labels, and the row of the
degrees pulled back along the monodromy of a word is the row at the top of the word.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.wordRow_legRow`: the monodromy acts by the word.
-/

open Complex (I normSq)
open Set

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ}

/-! ### The negative half turn -/

theorem normSq_mem_Ioo_of_not_le {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ¬normSq x ≤ r ^ 2) :
    r < ‖x‖ := by
  rw [Complex.normSq_eq_norm_sq, not_le] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

/-- The exchange carries the twist about one slot of a letter to the twist about the other. -/
theorem rot_centre_rot (a : Fin (n - 1) × Bool) {u v : ℕ}
    (huv : (u = a.1.val ∧ v = a.1.val + 1) ∨ (u = a.1.val + 1 ∧ v = a.1.val)) (φ : ℝ) (p : ℂ) :
    rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) Real.pi
        (rot (u : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) φ p) =
      rot (v : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) φ
        (rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) Real.pi p) := by
  have hs : ((1 : ℝ) / 10) ^ 2 < (1 / 8) ^ 2 := by norm_num
  have hb : ((5 : ℝ) / 8) ^ 2 < (7 / 8) ^ 2 := by norm_num
  have hsum : (u : ℂ) + v = 2 * centre a := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · rw [centre]; push_cast; ring
  have huc : ‖(u : ℂ) - centre a‖ = 1 / 2 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · rw [centre]; push_cast; norm_num
  have hvc : ‖(v : ℂ) - centre a‖ = 1 / 2 := by
    rw [show (v : ℂ) - centre a = -((u : ℂ) - centre a) by linear_combination hsum, norm_neg, huc]
  have hrig : ∀ q : ℂ, ‖q - centre a‖ ≤ 5 / 8 →
      rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) Real.pi q = 2 * centre a - q := fun q hq => by
    rw [rot_of_le _ hb (by rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hq 2),
      Complex.exp_pi_mul_I]
    ring
  by_cases hp : normSq (p - u) ≤ (1 / 8 : ℝ) ^ 2
  · have hn : ‖p - u‖ ≤ 1 / 8 := by
      rw [Complex.normSq_eq_norm_sq] at hp
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hp
    have hne : ‖rot (u : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) φ p - u‖ ≤ 1 / 8 := by
      rw [rot, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hn
    have h₁ := norm_sub_le_norm_sub_add_norm_sub p (u : ℂ) (centre a)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub
      (rot (u : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) φ p) (u : ℂ) (centre a)
    rw [hrig (rot (u : ℂ) _ _ φ p) (by linarith), hrig p (by linarith)]
    rw [rot, rot, show 2 * centre a - p - v = -(p - u) by linear_combination -hsum,
      Complex.normSq_neg]
    linear_combination -hsum
  rw [rot_of_ge φ hs (not_le.1 hp).le]
  refine (rot_of_ge φ hs ?_).symm
  rw [Complex.normSq_eq_norm_sq]
  refine pow_le_pow_left₀ (by norm_num) ?_ 2
  by_cases hc : ‖p - centre a‖ ≤ 5 / 8
  · rw [hrig _ hc, show 2 * centre a - p - v = -(p - u) by linear_combination -hsum, norm_neg]
    exact (normSq_mem_Ioo_of_not_le (by norm_num) hp).le
  · have hq : ‖rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) Real.pi p - centre a‖ = ‖p - centre a‖ := by
      rw [rot, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith [norm_sub_le_norm_sub_add_norm_sub
      (rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) Real.pi p) (v : ℂ) (centre a)]

/-- The negative half turn undoes the positive one. -/
theorem letterTurn_false_true (i : Fin (n - 1)) (p : ℂ) :
    letterTurn (i, false) 1 (letterTurn (i, true) 1 p) = p := by
  have ht : Braid.turnAngle false 1 = Real.pi := by
    simp [Braid.turnAngle, Real.smoothTransition.one_of_one_le le_rfl]
  conv_rhs => rw [← letterTurnInv_letterTurn (i, true) 1 p]
  generalize letterTurn (i, true) 1 p = q
  rw [letterTurn, letterTurnInv, ht, turnAngle_true_one, neg_neg]
  rw [rot_centre_rot (i, false) (Or.inl ⟨rfl, rfl⟩), rot_centre_rot (i, false) (Or.inr ⟨rfl, rfl⟩)]
  rfl

variable {G : Type w'} [Group G] (ρ : PathDegree (punctured n) G)

theorem comap_false_comap_true (i : Fin (n - 1)) {x y : punctured n} (p : Path x y) :
    ((ρ.comap (monodromyMap [(i, false)])).comap (monodromyMap [(i, true)])).deg p = ρ.deg p :=
  ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext (by
    simp only [Path.map_coe, Function.comp_apply, coe_monodromyMap_singleton]
    exact letterTurn_false_true i _)

/-! ### The circles -/

/-- The monodromy carries circles of holes along by the strands. -/
theorem deg_arcLeft_comap (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    (ρ.comap (monodromyMap w)).deg (arcLeft k) = ρ.deg (arcLeft (Braid.strandPerm w k)) :=
  ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext
    (monodromyMap_near w k rfl (by rw [norm_arcOffset]; norm_num))

theorem deg_arcRight_comap (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    (ρ.comap (monodromyMap w)).deg (arcRight k) = ρ.deg (arcRight (Braid.strandPerm w k)) :=
  ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext
    (monodromyMap_near w k rfl (by rw [norm_arcOffset]; norm_num))

/-! ### Rows -/

variable {ι : Type} (d : ι → G) (lab : Fin n → ι)

/-- The row of the degrees of the legs, with labels. -/
def legRow : List (G × ι) :=
  List.ofFn fun k => (ρ.deg (leg k), lab k)

theorem crossRow_ofFn : ∀ (i : ℕ) (e : Bool) {m : ℕ} (hi : i + 1 < m) (f g : Fin m → G × ι),
    g ⟨i, by omega⟩ = (if e then (strandDegree d (f ⟨i, by omega⟩) * (f ⟨i + 1, hi⟩).1,
      (f ⟨i + 1, hi⟩).2) else f ⟨i + 1, hi⟩) →
    g ⟨i + 1, hi⟩ = (if e then f ⟨i, by omega⟩ else
      ((strandDegree d (f ⟨i + 1, hi⟩))⁻¹ * (f ⟨i, by omega⟩).1, (f ⟨i, by omega⟩).2)) →
    (∀ k : Fin m, k.val ≠ i → k.val ≠ i + 1 → g k = f k) →
    crossRow d i e (List.ofFn f) = List.ofFn g
  | 0, e, m + 2, _, f, g, h₀, h₁, h => by
    have e₂ : List.ofFn (fun k : Fin m => f k.succ.succ) = List.ofFn fun k => g k.succ.succ :=
      congrArg List.ofFn (funext fun k => (h _ (by simp) (by simp)).symm)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := g), List.ofFn_succ, e₂]
    cases e <;> simp only [crossRow] <;> simp only [Bool.false_eq_true, if_false, if_true] at h₀ h₁ <;>
      · rw [show g 0 = _ from h₀, show g (Fin.succ 0) = _ from h₁]
        rfl
  | i + 1, e, m + 1, hi, f, g, h₀, h₁, h => by
    rw [List.ofFn_succ, List.ofFn_succ (f := g), crossRow,
      crossRow_ofFn i e (Nat.lt_of_succ_lt_succ hi) (fun k => f k.succ) (fun k => g k.succ) h₀ h₁
        fun k hk hk' => h _ (by simpa using hk) (by simpa using hk'), h 0 (by simp) (by simp)]
  | _, _, 0, hi, _, _, _, _, _ => absurd hi (by omega)
  | 0, _, 1, hi, _, _, _, _, _ => absurd hi (by omega)

/-- **One half turn moves the row by the crossing.** -/
theorem crossRow_legRow (a : Fin (n - 1) × Bool)
    (hd : ∀ k, ρ.deg (arcLeft k) * ρ.deg (arcRight k) = d (lab k)) :
    crossRow d a.1.val a.2 (legRow ρ lab) =
      legRow (ρ.comap (monodromyMap [a])) (lab ∘ Braid.BraidGroup.adjSwap n a.1) := by
  obtain ⟨i, e⟩ := a
  have hn : i.val + 1 < n := by have := i.isLt; omega
  set k₀ : Fin n := ⟨i.val, by omega⟩ with hk₀
  set k₁ : Fin n := ⟨i.val + 1, hn⟩ with hk₁
  have s₀ : Braid.BraidGroup.adjSwap n i k₀ = k₁ := Fin.ext (Braid.adjSwap_val_left i rfl)
  have s₁ : Braid.BraidGroup.adjSwap n i k₁ = k₀ := Fin.ext (Braid.adjSwap_val_right i rfl)
  have hloop : ∀ k, ρ.deg (leg k) * (ρ.deg (arcLeft k) * ρ.deg (arcRight k)) * (ρ.deg (leg k))⁻¹ =
      strandDegree d (ρ.deg (leg k), lab k) := fun k => by rw [hd]; rfl
  refine crossRow_ofFn d i.val e hn _ _ ?_ ?_ fun k hk hk' => Prod.ext
    (deg_leg_letter_other ρ (i, e) k hk hk')
    (congrArg lab (Fin.ext (Braid.adjSwap_val_other i hk hk')))
  all_goals simp only [Function.comp_apply, ← hk₀, ← hk₁, s₀, s₁]
  all_goals cases e
  all_goals simp only [Bool.false_eq_true, if_false, if_true]
  all_goals refine Prod.ext ?_ rfl
  · -- the negative letter at the left slot
    have h := deg_leg_letter_true_right (ρ.comap (monodromyMap [(i, false)])) (i, true) rfl k₁ k₀
      rfl rfl
    rw [comap_false_comap_true] at h
    exact h.symm
  · exact (deg_leg_letter_true_left ρ (i, true) rfl k₀ k₁ rfl rfl).trans
      (by rw [hloop])
  · -- the negative letter at the right slot
    have h := deg_leg_letter_true_left (ρ.comap (monodromyMap [(i, false)])) (i, true) rfl k₀ k₁
      rfl rfl
    rw [comap_false_comap_true] at h
    have h' := deg_leg_letter_true_right (ρ.comap (monodromyMap [(i, false)])) (i, true) rfl k₁ k₀
      rfl rfl
    rw [comap_false_comap_true] at h'
    have hperm : Braid.strandPerm [((i, false) : Fin (n - 1) × Bool)] k₀ = k₁ := by
      rw [Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul, s₀]
    rw [deg_arcLeft_comap, deg_arcRight_comap, hperm, ← h', hd] at h
    show _ = (ρ.deg (leg k₁) * d (lab k₁) * (ρ.deg (leg k₁))⁻¹)⁻¹ * ρ.deg (leg k₀)
    rw [h]
    group
    rfl
  · exact deg_leg_letter_true_right ρ (i, true) rfl k₁ k₀ rfl rfl

/-- **The monodromy of a word moves the row by the word.** -/
theorem wordRow_legRow : ∀ (w : List (Fin (n - 1) × Bool)),
    (∀ k, ρ.deg (arcLeft k) * ρ.deg (arcRight k) = d (lab k)) →
    wordRow d w (legRow ρ lab) = legRow (ρ.comap (monodromyMap w)) (lab ∘ Braid.strandPerm w)
  | [], _ => by
    refine congrArg List.ofFn (funext fun k => Prod.ext ?_ rfl)
    exact ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext rfl
  | a :: w, hd => by
    rw [wordRow, wordRow_legRow w hd,
      crossRow_legRow (ρ.comap (monodromyMap w)) d (lab ∘ Braid.strandPerm w) a fun k => by
        rw [deg_arcLeft_comap, deg_arcRight_comap]
        exact hd _]
    refine congrArg List.ofFn (funext fun k => Prod.ext ?_ ?_)
    · exact ρ.deg_eq_of_apply_eq _ _ fun t => (DFunLike.congr_fun (monodromyMap_cons a w) _).symm
    · simp only [Function.comp_apply, Braid.strandPerm_cons, Equiv.Perm.mul_apply]

end DefectTQFT.SurgeryHQFT.OpenBook

end
