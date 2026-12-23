import Canon.FoamCategories.Webster.Proofs.CapCongr

/-!
# The relations of crossings and dots above a cap

The diagrams below a cap of dots and crossings above it satisfy, modulo what is killed below the
box, the relations of Stendhal diagrams with the red strands of the row above, if a loop under the
box is a scalar. This file has the relations of at most two neighbouring strands.

## Main statements

* `FloerLinks.Webster.Stendhal.crossOp_mul_crossOp_of_lt`,
  `FloerLinks.Webster.Stendhal.crossOp_mul_dotOp_of_ne`: distant
  diagrams commute.
* `FloerLinks.Webster.Stendhal.crossOp_dotOp_left_mem`,
  `FloerLinks.Webster.Stendhal.dotOp_crossOp_left_mem`: dots pass
  crossings.
* `FloerLinks.Webster.Stendhal.crossOp_sq_black_red_mem`,
  `FloerLinks.Webster.Stendhal.crossOp_sq_red_black_mem`: double
  crossings with the red strands.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)
open FoamCat.Webster (gapSkip gapSkip_val)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {l : ℕ} {Λ : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}
  {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {s : I → kˣ}
  {w w' : Triple ν l} {a b p : ℕ} {l₁ l₂ : List (Option I)}

/-- A pair of neighbours is on one side of the box, or has the red strand of the gap. -/
lemma pair_cases (j : Fin (l + 1)) {o o' : Option I} (hw : w.1 = l₁ ++ o :: o' :: l₂)
    (ha : a = l₁.length) :
    a + 1 < gapPos j w.1 ∨ gapPos j w.1 < a ∨ (gapPos j w.1 = a ∧ o = none) ∨
      (gapPos j w.1 = a + 1 ∧ o' = none) := by
  subst ha
  rcases gapPos_cases (j : ℕ) w.1 with hg | hg
  · refine .inl ?_
    rw [hg, hw]
    simp
  · rcases lt_trichotomy (gapPos j w.1) l₁.length with h | h | h
    · exact .inr (.inl h)
    · refine .inr (.inr (.inl ⟨h, ?_⟩))
      rw [h, hw] at hg
      simpa using hg
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · refine .inr (.inr (.inr ⟨h'.symm, ?_⟩))
        rw [← h', hw] at hg
        simpa using hg
      · exact .inl h'

section Values

variable (P Λ g j s)

/-- A crossing on the left of the box. -/
lemma crossOp_of_lt (h : b + 1 < gapPos j w.1) :
    crossOp P Λ g j s b w = tau P Λ (ν + g) b := if_pos h

/-- A crossing on the right of the box. -/
lemma crossOp_of_gt (h : gapPos j w.1 < b) :
    crossOp P Λ g j s b w = tau P Λ (ν + g) (b + (KLR.size g + 2)) := by
  rw [crossOp, if_neg (by omega), if_pos h]

/-- A black strand on the right of the red strand of the gap slides across the box. -/
lemma crossOp_at {i : I} (hb : gapPos j w.1 = b) (h : w.1[b + 1]? = some (some i)) :
    crossOp P Λ g j s b w = ((s i)⁻¹ : kˣ).val •
      (slide P Λ (ν + g) b (KLR.size g + 2) * tau P Λ (ν + g) (b + (KLR.size g + 2))) := by
  rw [crossOp, if_neg (by omega), if_neg (by omega), if_pos hb.symm, h]
  rfl

/-- A black strand on the left of the box slides back across it. -/
lemma crossOp_before {i : I} (hb : gapPos j w.1 = b + 1) (h : w.1[b]? = some (some i)) :
    crossOp P Λ g j s b w = tau P Λ (ν + g) (b + (KLR.size g + 2)) *
      slideBack P Λ (ν + g) b (KLR.size g + 2) := by
  rw [crossOp, if_neg (by omega), if_neg (by omega), if_neg (by omega), h]
  rfl

/-- Two red strands at the gap have the crossing zero. -/
lemma crossOp_at_red (hb : gapPos j w.1 = b) (h : w.1[b + 1]? = some none) :
    crossOp P Λ g j s b w = 0 := by
  rw [crossOp, if_neg (by omega), if_neg (by omega), if_pos hb.symm, h]

/-- Two red strands before the gap have the crossing zero. -/
lemma crossOp_before_red (hb : gapPos j w.1 = b + 1) (h : w.1[b]? = some none) :
    crossOp P Λ g j s b w = 0 := by
  rw [crossOp, if_neg (by omega), if_neg (by omega), if_neg (by omega), h]

/-- A dot on the left of the box. -/
lemma dotOp_of_lt (h : b < gapPos j w.1) : dotOp P Λ g j b w = x P Λ (ν + g) b := if_pos h

/-- A dot on the right of the box. -/
lemma dotOp_of_ge (h : gapPos j w.1 ≤ b) :
    dotOp P Λ g j b w = x P Λ (ν + g) (b + (KLR.size g + 2)) := if_neg (by omega)

end Values

/-- The crossing below the cap carries. -/
lemma carries_crossOp (hR : HasBlackEdges R) (b : ℕ) (w : Triple ν l) :
    Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j (w.swap b)) (crossOp P Λ g j s b w) :=
  fun _ hy => crossOp_mul_mem hR s b hy

/-- The dot below the cap carries. -/
lemma carries_dotOp (b : ℕ) (w : Triple ν l) :
    Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j w) (dotOp P Λ g j b w) :=
  fun _ hy => dotOp_mul_mem b hy

/-- The crossing below the cap, as a member of a window. -/
lemma crossOp_mem_windowAlg (b : ℕ) (w : Triple ν l) :
    (b + 1 < gapPos j w.1 ∧ crossOp P Λ g j s b w ∈ windowAlg P Λ (ν + g) b 2) ∨
      (gapPos j w.1 ≤ b + 1 ∧
        crossOp P Λ g j s b w ∈ windowAlg P Λ (ν + g) b (KLR.size g + 4) ∧
        (gapPos j w.1 < b →
          crossOp P Λ g j s b w ∈ windowAlg P Λ (ν + g) (b + (KLR.size g + 2)) 2)) := by
  rcases lt_or_ge (b + 1) (gapPos j w.1) with h | h
  · exact .inl ⟨h, by
      rw [crossOp_of_lt P Λ j g s h]; exact tau_mem_windowAlg le_rfl (by omega)⟩
  refine .inr ⟨h, ?_, fun h' => ?_⟩
  · unfold crossOp
    split_ifs
    · exact tau_mem_windowAlg le_rfl (by omega)
    · exact tau_mem_windowAlg (by omega) (by omega)
    · split
      · exact Subalgebra.smul_mem _ (slide_mem_windowAlg le_rfl _ (by omega)) _
      · exact zero_mem _
    · split
      · exact slideBack_mem_windowAlg le_rfl _ (by omega)
      · exact zero_mem _
  · rw [crossOp_of_gt P Λ j g s h']
    exact tau_mem_windowAlg le_rfl (by omega)

/-- A crossing moves the gap of the box by at most one. -/
lemma gapPos_swap_cases (w : Triple ν l) (b : ℕ) :
    (gapPos j (w.swap b).1 = gapPos j w.1 ∧
        (b + 1 < gapPos j w.1 ∨ gapPos j w.1 < b)) ∨
      ((b ≤ gapPos j w.1 ∧ gapPos j w.1 ≤ b + 1) ∧
        b ≤ gapPos j (w.swap b).1 ∧ gapPos j (w.swap b).1 ≤ b + 1) := by
  rcases lt_or_ge (b + 1) (KLR.size ν + l) with hlt | hlt
  swap
  · rw [swap_of_le w hlt]
    omega
  obtain ⟨l₁, l₂, o, o', hw, ha⟩ := w.exists_split₂ hlt
  rcases pair_cases j hw ha with h | h | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact .inl ⟨gapPos_swap w (by omega) (by omega), .inl h⟩
  · exact .inl ⟨gapPos_swap w (by omega) (by omega), .inr h⟩
  · refine .inr ⟨⟨by omega, by omega⟩, ?_⟩
    rcases o' with _ | i
    · have : w.swap b = w := Triple.ext (by rw [Triple.swap_val_append hw ha, hw])
      rw [this]; omega
    · have := gapPos_swap_self (j := j) (w := w) (i := i) (by rw [h, hw, ha]; simp)
      rw [h] at this
      omega
  · refine .inr ⟨⟨by omega, by omega⟩, ?_⟩
    rcases o with _ | i
    · have : w.swap b = w := Triple.ext (by rw [Triple.swap_val_append hw ha, hw])
      rw [this]; omega
    · rw [gapPos_swap_pred (i := i) h.symm (by rw [hw, ha]; simp) hlt]
      omega

/-- Distant crossings commute below the cap. -/
theorem crossOp_mul_crossOp_of_lt (h : a + 1 < b) (w : Triple ν l) :
    crossOp P Λ g j s a (w.swap b) * crossOp P Λ g j s b w =
      crossOp P Λ g j s b (w.swap a) * crossOp P Λ g j s a w := by
  have ha := gapPos_swap_cases (j := j) w a
  have hb := gapPos_swap_cases (j := j) w b
  by_cases hL : a + 1 < gapPos j w.1
  · have e1 : crossOp P Λ g j s a (w.swap b) = tau P Λ (ν + g) a :=
      crossOp_of_lt P Λ j g s (by omega)
    have e2 : crossOp P Λ g j s b (w.swap a) = crossOp P Λ g j s b w := by
      have hg : gapPos j (w.swap a).1 = gapPos j w.1 := by omega
      have hget : ∀ r, b ≤ r → (w.swap a).1[r]? = w.1[r]? := fun r hr => by
        rw [Triple.swap, KLR.swapAt_getElem? _ (by omega) (by omega)]
      simp only [crossOp, hg, hget b le_rfl, hget (b + 1) (by omega)]
    rw [e1, e2, crossOp_of_lt P Λ j g s hL]
    rcases crossOp_mem_windowAlg (P := P) (Λ := Λ) (g := g) (s := s) (j := j) b w with
      ⟨-, hm⟩ | ⟨-, hm, -⟩ <;>
    exact commute_windowAlg (by omega) (tau_mem_windowAlg (a := a) (n := 2) le_rfl (by omega)) hm
  · have e1 : crossOp P Λ g j s b w = tau P Λ (ν + g) (b + (KLR.size g + 2)) :=
      crossOp_of_gt P Λ j g s (by omega)
    have e2 : crossOp P Λ g j s b (w.swap a) = tau P Λ (ν + g) (b + (KLR.size g + 2)) :=
      crossOp_of_gt P Λ j g s (by omega)
    have e3 : crossOp P Λ g j s a (w.swap b) = crossOp P Λ g j s a w := by
      have hg : gapPos j (w.swap b).1 = gapPos j w.1 := by omega
      have hget : ∀ r, r ≤ a + 1 → (w.swap b).1[r]? = w.1[r]? := fun r hr => by
        rw [Triple.swap, KLR.swapAt_getElem? _ (by omega) (by omega)]
      simp only [crossOp, hg, hget a (by omega), hget (a + 1) le_rfl]
    rw [e1, e2, e3]
    rcases crossOp_mem_windowAlg (P := P) (Λ := Λ) (g := g) (s := s) (j := j) a w with
      ⟨hlt, -⟩ | ⟨-, hm, -⟩
    · omega
    · exact (commute_windowAlg (by omega)
        (tau_mem_windowAlg (a := b + (KLR.size g + 2)) (n := 2) le_rfl (by omega)) hm).symm

/-- A crossing commutes below the cap with a dot away from it. -/
theorem crossOp_mul_dotOp_of_ne (h : b ≠ a) (h' : b ≠ a + 1) (w : Triple ν l) :
    crossOp P Λ g j s a w * dotOp P Λ g j b w =
      dotOp P Λ g j b (w.swap a) * crossOp P Λ g j s a w := by
  have ha := gapPos_swap_cases (j := j) w a
  have hm := crossOp_mem_windowAlg (P := P) (Λ := Λ) (g := g) (s := s) (j := j) a w
  rcases lt_or_ge b (gapPos j w.1) with hb | hb
  · rw [dotOp_of_lt P Λ j g hb, dotOp_of_lt P Λ j g (w := w.swap a) (by omega)]
    have hx : x P Λ (ν + g) b ∈ windowAlg P Λ (ν + g) b 1 := x_mem_windowAlg le_rfl (by omega)
    rcases hm with ⟨h1, hm⟩ | ⟨h1, hm, -⟩
    · exact commute_windowAlg (by omega) hm hx
    · exact commute_windowAlg (by omega) hm hx
  · rw [dotOp_of_ge P Λ j g hb, dotOp_of_ge P Λ j g (w := w.swap a) (by omega)]
    have hx : x P Λ (ν + g) (b + (KLR.size g + 2)) ∈
        windowAlg P Λ (ν + g) (b + (KLR.size g + 2)) 1 := x_mem_windowAlg le_rfl (by omega)
    rcases hm with ⟨h1, hm⟩ | ⟨h1, hm, hm'⟩
    · exact commute_windowAlg (by omega) hm hx
    · rcases lt_or_ge (gapPos j w.1) a with hg | hg
      · exact commute_windowAlg (by omega) (hm' hg) hx
      · exact commute_windowAlg (by omega) hm hx

/-- A red strand has no dot below the cap. -/
theorem dotOp_red_mem (hw : w.1 = l₁ ++ none :: l₂) (ha : a = l₁.length) :
    dotOp P Λ g j a w ∈ capKilled P Λ R w := by
  refine (carries_dotOp a w).mem fun z => ?_
  suffices dotOp P Λ g j a w * e P Λ (insertBox w (gapPos j w.1) z) = 0 by simp [this]
  have hg := gapPos_le (j : ℕ) w.1
  rw [hw] at hg
  rcases lt_or_ge a (gapPos j w.1) with h | h
  · rw [dotOp_of_lt P Λ j g h]
    exact StendhalAlgebra.x_red P Λ
      (insertBox_val_left (M := [none]) (by simpa using hw) (by simp; omega) z |>.trans
        (List.append_assoc _ _ _)) ha
  · rw [dotOp_of_ge P Λ j g h]
    refine StendhalAlgebra.x_red P Λ
      (insertBox_val_right (M := [none]) (l₂ := l₂) (by simpa using hw) (by omega) z |>.trans
        (List.append_assoc _ _ _)) ?_
    simp; omega

/-- Red strands do not cross below the cap. -/
theorem crossOp_red_mem (hR : HasBlackEdges R) (hw : w.1 = l₁ ++ none :: none :: l₂)
    (ha : a = l₁.length) : crossOp P Λ g j s a w ∈ capKilled P Λ R (w.swap a) := by
  rcases pair_cases j hw ha with h | h | ⟨h, -⟩ | ⟨h, -⟩
  · refine (carries_crossOp hR a w).mem fun z => ?_
    rw [crossOp_of_lt P Λ j g s h, StendhalAlgebra.tau_red P Λ
      (insertBox_val_left (M := [none, none]) (by simpa using hw) (by simp; omega) z |>.trans
        (List.append_assoc _ _ _)) ha]
    exact zero_mem _
  · refine (carries_crossOp hR a w).mem fun z => ?_
    rw [crossOp_of_gt P Λ j g s h, StendhalAlgebra.tau_red P Λ
      (insertBox_val_right (M := [none, none]) (l₂ := l₂) (by simpa using hw) (by omega) z |>.trans
        (List.append_assoc _ _ _)) (by simp; omega)]
    exact zero_mem _
  · rw [crossOp_at_red P Λ j g s h (by rw [hw, ha]; simp)]
    exact zero_mem _
  · rw [crossOp_before_red P Λ j g s h (by rw [hw, ha]; simp)]
    exact zero_mem _

/-- The label above of a red strand on the left of the box. -/
lemma gapSkip_of_left {m : Fin l} (h : (m : ℕ) < j) : (gapSkip j m : ℕ) = m := by
  rw [gapSkip_val, if_pos h]

/-- The label above of a red strand on the right of the box. -/
lemma gapSkip_of_right {m : Fin l} (h : (j : ℕ) ≤ m) : (gapSkip j m : ℕ) = m + 2 := by
  rw [gapSkip_val, if_neg (by omega)]

/-- A crossing, carried back to its triple. -/
lemma carries_crossOp_swap (hR : HasBlackEdges R) (b : ℕ) (w : Triple ν l) :
    Carries P Λ R (isGap_gapPos j (w.swap b)) (isGap_gapPos j w)
      (crossOp P Λ g j s b (w.swap b)) := fun y hy => by
  have := crossOp_mul_mem hR s b (w := w.swap b) hy
  rwa [Triple.swap_swap] at this

/-- Powers of dots below the cap carry. -/
lemma carries_dotOp_pow (b : ℕ) (w : Triple ν l) :
    ∀ n : ℕ, Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j w) (dotOp P Λ g j b w ^ n)
  | 0 => by simpa using carries_one
  | n + 1 => by rw [pow_succ]; exact (carries_dotOp_pow b w n).mul (carries_dotOp b w)

/-- Sums of diagrams that carry carry. -/
lemma carries_sum {ι : Type*} {h : w.IsGap j p} {p' : ℕ} {h' : w'.IsGap j p'} (S : Finset ι)
    {F : ι → StendhalAlgebra P Λ (ν + g)} (hF : ∀ c ∈ S, Carries P Λ R h h' (F c)) :
    Carries P Λ R h h' (∑ c ∈ S, F c) := fun y hy => by
  rw [Finset.sum_mul]; exact sum_mem fun c hc => hF c hc y hy

/-- Polynomials in two dots below the cap carry. -/
lemma carries_evalPair (f : MvPolynomial (Fin 2) k) (b c : ℕ) (w : Triple ν l) :
    Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j w)
      (KLR.evalPair f (dotOp P Λ g j b w) (dotOp P Λ g j c w)) :=
  carries_sum _ fun _ _ => ((carries_dotOp_pow b w _).mul (carries_dotOp_pow c w _)).smul _

open scoped Classical in
/-- A dot below the cap passes a crossing from its left foot. -/
theorem crossOp_dotOp_left_mem (hR : HasBlackEdges R) {o o' : Option I}
    (hw : w.1 = l₁ ++ o :: o' :: l₂) (ha : a = l₁.length) :
    crossOp P Λ g j s a w * dotOp P Λ g j a w -
        dotOp P Λ g j (a + 1) (w.swap a) * crossOp P Λ g j s a w -
      (if o = o' ∧ o ≠ none then 1 else 0) ∈ capKilled P Λ R (w.swap a) := by
  have hlen : a + 1 < KLR.size ν + l := by
    have := w.length_eq; rw [hw] at this; simp at this; omega
  have hsame : o = o' → w.swap a = w := fun h =>
    Triple.ext (by rw [Triple.swap_val_append hw ha, hw, h])
  have C0 : Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j (w.swap a))
      (if o = o' ∧ o ≠ none then (1 : StendhalAlgebra P Λ (ν + g)) else 0) := by
    split_ifs with h
    · intro y hy
      show (1 : StendhalAlgebra P Λ (ν + g)) * y ∈ capKilled P Λ R (w.swap a)
      rw [hsame h.1, one_mul]
      exact hy
    · exact carries_zero
  have side : (a + 1 < gapPos j w.1 ∨ gapPos j w.1 < a) →
      crossOp P Λ g j s a w * dotOp P Λ g j a w -
          dotOp P Λ g j (a + 1) (w.swap a) * crossOp P Λ g j s a w -
        (if o = o' ∧ o ≠ none then 1 else 0) ∈ capKilled P Λ R (w.swap a) := by
    intro hside
    have hg : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
    rw [sub_sub]
    refine ((carries_crossOp hR a w).mul (carries_dotOp a w)).sub_mem
      (((carries_dotOp (a + 1) _).mul (carries_crossOp hR a w)).add C0) fun z => ?_
    suffices h : (crossOp P Λ g j s a w * dotOp P Λ g j a w -
        dotOp P Λ g j (a + 1) (w.swap a) * crossOp P Λ g j s a w) *
          e P Λ (insertBox w (gapPos j w.1) z) =
        (if o = o' ∧ o ≠ none then e P Λ (insertBox w (gapPos j w.1) z) else 0) by
      rw [← sub_sub, idem_frame, sub_mul, h]
      split_ifs <;> simp
    rcases hside with h | h
    · rw [crossOp_of_lt P Λ j g s h, dotOp_of_lt P Λ j g (by omega),
        dotOp_of_lt P Λ j g (by omega)]
      exact StendhalAlgebra.tau_mul_x_left P Λ
        ((insertBox_val_left (M := [o, o']) (by simpa using hw) (by simp; omega) z).trans
          (List.append_assoc _ _ _)) ha
    · rw [crossOp_of_gt P Λ j g s h, dotOp_of_ge P Λ j g (by omega),
        dotOp_of_ge P Λ j g (by omega), Nat.add_right_comm]
      exact StendhalAlgebra.tau_mul_x_left P Λ
        ((insertBox_val_right (M := [o, o']) (l₂ := l₂) (by simpa using hw) (by omega) z).trans
          (List.append_assoc _ _ _)) (by simp; omega)
  rcases pair_cases j hw ha with h | h | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact side (.inl h)
  · exact side (.inr h)
  · rw [if_neg (by simp), sub_zero]
    rcases o' with _ | i
    · rw [crossOp_at_red P Λ j g s h (by rw [hw, ha]; simp)]
      simp
    have hq : gapPos j (w.swap a).1 = a + 1 := by
      have := gapPos_swap_self (j := j) (w := w) (i := i) (by rw [h, hw, ha]; simp)
      rwa [h] at this
    rw [crossOp_at P Λ j g s h (i := i) (by rw [hw, ha]; simp),
      dotOp_of_ge P Λ j g h.le, dotOp_of_ge P Λ j g hq.le]
    have hg' : w.IsGap j a := h ▸ isGap_gapPos j w
    have hs₀ : (w.swap a).IsGap j a := hg'.swap (by omega)
    have hs₁ : (w.swap a).IsGap j (a + 1) := hq ▸ isGap_gapPos j (w.swap a)
    set S := slide P Λ (ν + g) a (KLR.size g + 2) with hS
    set t := tau P Λ (ν + g) (a + (KLR.size g + 2)) with ht
    set X := x P Λ (ν + g) (a + (KLR.size g + 2)) with hX
    set X' := x P Λ (ν + g) (a + 1 + (KLR.size g + 2)) with hX'
    have hcomm : X' * S = S * X' :=
      commute_windowAlg (c := a + 1 + (KLR.size g + 2)) (m := 1) (a := a)
        (n := KLR.size g + 3) (by omega) (x_mem_windowAlg le_rfl (by omega))
        (slide_mem_windowAlg le_rfl _ (by omega))
    have inner : t * X - X' * t ∈ frameKilled P Λ R hs₀ := by
      refine ((carries_tau_right hg' hs₀ le_rfl).mul (carries_x hg' (.inr le_rfl))).sub_mem
        ((carries_x hs₀ (.inr (by omega))).mul (carries_tau_right hg' hs₀ le_rfl)) fun z => ?_
      simp only [idem_frame, ht, hX', Nat.add_right_comm a 1]
      rw [
        StendhalAlgebra.tau_mul_x_left P Λ
        ((insertBox_val_right (M := [none, some i]) (l₂ := l₂) (by simpa using hw) ha.le z).trans
          (List.append_assoc _ _ _)) (by simp; omega), if_neg (by simp)]
      exact zero_mem _
    rw [capKilled_eq hs₁ hq]
    have := Submodule.smul_mem _ ((s i)⁻¹ : kˣ).val
      ((carries_slide hR hs₀ hs₁ (o := some i) (by
        rw [Triple.swap_val_append hw ha, ha]; simp)) _ inner)
    convert this using 1
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_sub, ← mul_assoc, ← hS, hcomm]
  · rw [if_neg (by rintro ⟨rfl, h2⟩; exact h2 rfl), sub_zero]
    rcases o with _ | i
    · rw [crossOp_before_red P Λ j g s h (by rw [hw, ha]; simp)]
      simp
    have hq : gapPos j (w.swap a).1 = a :=
      gapPos_swap_pred (j := j) h.symm (i := i) (by rw [hw, ha]; simp) hlen
    rw [crossOp_before P Λ j g s h (i := i) (by rw [hw, ha]; simp),
      dotOp_of_lt P Λ j g (by omega : a < gapPos j w.1), dotOp_of_ge P Λ j g (by omega)]
    have hg₁ : w.IsGap j (a + 1) := h ▸ isGap_gapPos j w
    have hs₀ : (w.swap a).IsGap j a := by
      have := isGap_gapPos j (w.swap a)
      rwa [hq] at this
    have hg₀ : w.IsGap j a := by simpa using hs₀.swap (b := a) (by omega)
    set B := slideBack P Λ (ν + g) a (KLR.size g + 2) with hB
    set t := tau P Λ (ν + g) (a + (KLR.size g + 2)) with ht
    set X := x P Λ (ν + g) (a + (KLR.size g + 2)) with hX
    set X' := x P Λ (ν + g) (a + 1 + (KLR.size g + 2)) with hX'
    have inner : t * X - X' * t ∈ frameKilled P Λ R hs₀ := by
      refine ((carries_tau_right hg₀ hs₀ le_rfl).mul (carries_x hg₀ (.inr le_rfl))).sub_mem
        ((carries_x hs₀ (.inr (by omega))).mul (carries_tau_right hg₀ hs₀ le_rfl)) fun z => ?_
      simp only [idem_frame, ht, hX', Nat.add_right_comm a 1]
      rw [
        StendhalAlgebra.tau_mul_x_left P Λ
        ((insertBox_val_right (M := [some i, none]) (l₂ := l₂) (by simpa using hw) ha.le z).trans
          (List.append_assoc _ _ _)) (by simp; omega), if_neg (by simp)]
      exact zero_mem _
    rw [capKilled_eq hs₀ hq]
    have h1 : t * (B * x P Λ (ν + g) a - X * B) ∈ frameKilled P Λ R hs₀ :=
      (carries_tau_right hg₀ hs₀ le_rfl) _
        (mem_frameKilled_of_badSpan hR hg₀ (.inl rfl) slideBack_mul_x_first)
    convert add_mem h1 (mul_mem_frameKilled_right inner B) using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

open scoped Classical in
/-- A dot below the cap passes a crossing to its left head. -/
theorem dotOp_crossOp_left_mem (hR : HasBlackEdges R) {o o' : Option I}
    (hw : w.1 = l₁ ++ o :: o' :: l₂) (ha : a = l₁.length) :
    dotOp P Λ g j a (w.swap a) * crossOp P Λ g j s a w -
        crossOp P Λ g j s a w * dotOp P Λ g j (a + 1) w -
      (if o = o' ∧ o ≠ none then 1 else 0) ∈ capKilled P Λ R (w.swap a) := by
  have hlen : a + 1 < KLR.size ν + l := by
    have := w.length_eq; rw [hw] at this; simp at this; omega
  have hsame : o = o' → w.swap a = w := fun h =>
    Triple.ext (by rw [Triple.swap_val_append hw ha, hw, h])
  have C0 : Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j (w.swap a))
      (if o = o' ∧ o ≠ none then (1 : StendhalAlgebra P Λ (ν + g)) else 0) := by
    split_ifs with h
    · intro y hy
      show (1 : StendhalAlgebra P Λ (ν + g)) * y ∈ capKilled P Λ R (w.swap a)
      rw [hsame h.1, one_mul]
      exact hy
    · exact carries_zero
  have side : (a + 1 < gapPos j w.1 ∨ gapPos j w.1 < a) →
      dotOp P Λ g j a (w.swap a) * crossOp P Λ g j s a w -
          crossOp P Λ g j s a w * dotOp P Λ g j (a + 1) w -
        (if o = o' ∧ o ≠ none then 1 else 0) ∈ capKilled P Λ R (w.swap a) := by
    intro hside
    have hg : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
    rw [sub_sub]
    refine ((carries_dotOp a _).mul (carries_crossOp hR a w)).sub_mem
      (((carries_crossOp hR a w).mul (carries_dotOp (a + 1) w)).add C0) fun z => ?_
    suffices h : (dotOp P Λ g j a (w.swap a) * crossOp P Λ g j s a w -
        crossOp P Λ g j s a w * dotOp P Λ g j (a + 1) w) *
          e P Λ (insertBox w (gapPos j w.1) z) =
        (if o = o' ∧ o ≠ none then e P Λ (insertBox w (gapPos j w.1) z) else 0) by
      rw [← sub_sub, idem_frame, sub_mul, h]
      split_ifs <;> simp
    rcases hside with h | h
    · rw [crossOp_of_lt P Λ j g s h, dotOp_of_lt P Λ j g (by omega),
        dotOp_of_lt P Λ j g (by omega)]
      exact StendhalAlgebra.x_mul_tau_left P Λ
        ((insertBox_val_left (M := [o, o']) (by simpa using hw) (by simp; omega) z).trans
          (List.append_assoc _ _ _)) ha
    · rw [crossOp_of_gt P Λ j g s h, dotOp_of_ge P Λ j g (by omega),
        dotOp_of_ge P Λ j g (by omega), Nat.add_right_comm]
      exact StendhalAlgebra.x_mul_tau_left P Λ
        ((insertBox_val_right (M := [o, o']) (l₂ := l₂) (by simpa using hw) (by omega) z).trans
          (List.append_assoc _ _ _)) (by simp; omega)
  rcases pair_cases j hw ha with h | h | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact side (.inl h)
  · exact side (.inr h)
  · rw [if_neg (by simp), sub_zero]
    rcases o' with _ | i
    · rw [crossOp_at_red P Λ j g s h (by rw [hw, ha]; simp)]
      simp
    have hq : gapPos j (w.swap a).1 = a + 1 := by
      have := gapPos_swap_self (j := j) (w := w) (i := i) (by rw [h, hw, ha]; simp)
      rwa [h] at this
    rw [crossOp_at P Λ j g s h (i := i) (by rw [hw, ha]; simp),
      dotOp_of_lt P Λ j g (by omega : a < gapPos j (w.swap a).1), dotOp_of_ge P Λ j g (by omega)]
    have hg' : w.IsGap j a := h ▸ isGap_gapPos j w
    have hs₀ : (w.swap a).IsGap j a := hg'.swap (by omega)
    have hs₁ : (w.swap a).IsGap j (a + 1) := hq ▸ isGap_gapPos j (w.swap a)
    set S := slide P Λ (ν + g) a (KLR.size g + 2) with hS
    set t := tau P Λ (ν + g) (a + (KLR.size g + 2)) with ht
    set X := x P Λ (ν + g) (a + (KLR.size g + 2)) with hX
    set X' := x P Λ (ν + g) (a + 1 + (KLR.size g + 2)) with hX'
    have inner : X * t - t * X' ∈ frameKilled P Λ R hs₀ := by
      refine ((carries_x hs₀ (.inr le_rfl)).mul (carries_tau_right hg' hs₀ le_rfl)).sub_mem
        ((carries_tau_right hg' hs₀ le_rfl).mul (carries_x hg' (.inr (by omega)))) fun z => ?_
      simp only [idem_frame, ht, hX', Nat.add_right_comm a 1]
      rw [
        StendhalAlgebra.x_mul_tau_left P Λ
        ((insertBox_val_right (M := [none, some i]) (l₂ := l₂) (by simpa using hw) ha.le z).trans
          (List.append_assoc _ _ _)) (by simp; omega), if_neg (by simp)]
      exact zero_mem _
    rw [capKilled_eq hs₁ hq]
    have h1 : (S * X - x P Λ (ν + g) a * S) * t ∈ frameKilled P Λ R hs₁ :=
      mul_mem_frameKilled_right
        (mem_frameKilled_of_badSpan hR hs₁ (.inr (by omega)) slide_mul_x_last) t
    have h2 := (carries_slide hR hs₀ hs₁ (o := some i) (by
      rw [Triple.swap_val_append hw ha, ha]; simp)) _ inner
    convert Submodule.smul_mem _ ((s i)⁻¹ : kˣ).val (sub_mem h2 h1) using 1
    simp only [mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1
    abel
  · rw [if_neg (by rintro ⟨rfl, h2⟩; exact h2 rfl), sub_zero]
    rcases o with _ | i
    · rw [crossOp_before_red P Λ j g s h (by rw [hw, ha]; simp)]
      simp
    have hq : gapPos j (w.swap a).1 = a :=
      gapPos_swap_pred (j := j) h.symm (i := i) (by rw [hw, ha]; simp) hlen
    rw [crossOp_before P Λ j g s h (i := i) (by rw [hw, ha]; simp),
      dotOp_of_ge P Λ j g hq.le, dotOp_of_ge P Λ j g h.le]
    have hg₁ : w.IsGap j (a + 1) := h ▸ isGap_gapPos j w
    have hs₀ : (w.swap a).IsGap j a := by
      have := isGap_gapPos j (w.swap a)
      rwa [hq] at this
    have hg₀ : w.IsGap j a := by simpa using hs₀.swap (b := a) (by omega)
    set B := slideBack P Λ (ν + g) a (KLR.size g + 2) with hB
    set t := tau P Λ (ν + g) (a + (KLR.size g + 2)) with ht
    set X := x P Λ (ν + g) (a + (KLR.size g + 2)) with hX
    set X' := x P Λ (ν + g) (a + 1 + (KLR.size g + 2)) with hX'
    have hcomm : X' * B = B * X' :=
      commute_windowAlg (c := a + 1 + (KLR.size g + 2)) (m := 1) (a := a)
        (n := KLR.size g + 3) (by omega) (x_mem_windowAlg le_rfl (by omega))
        (slideBack_mem_windowAlg le_rfl _ (by omega))
    have inner : X * t - t * X' ∈ frameKilled P Λ R hs₀ := by
      refine ((carries_x hs₀ (.inr le_rfl)).mul (carries_tau_right hg₀ hs₀ le_rfl)).sub_mem
        ((carries_tau_right hg₀ hs₀ le_rfl).mul (carries_x hg₀ (.inr (by omega)))) fun z => ?_
      simp only [idem_frame, ht, hX', Nat.add_right_comm a 1]
      rw [
        StendhalAlgebra.x_mul_tau_left P Λ
        ((insertBox_val_right (M := [some i, none]) (l₂ := l₂) (by simpa using hw) ha.le z).trans
          (List.append_assoc _ _ _)) (by simp; omega), if_neg (by simp)]
      exact zero_mem _
    rw [capKilled_eq hs₀ hq]
    convert mul_mem_frameKilled_right inner B using 1
    simp only [sub_mul, mul_assoc, hcomm]

/-- Two black strands crossed twice below the cap. -/
theorem crossOp_sq_black_mem (hR : HasBlackEdges R) {i i' : I}
    (hw : w.1 = l₁ ++ some i :: some i' :: l₂) (ha : a = l₁.length) :
    crossOp P Λ g j s a (w.swap a) * crossOp P Λ g j s a w -
        KLR.evalPair (P.Q i i') (dotOp P Λ g j a w) (dotOp P Λ g j (a + 1) w) ∈
      capKilled P Λ R w := by
  refine ((carries_crossOp_swap hR a w).mul (carries_crossOp hR a w)).sub_mem
    (carries_evalPair _ a (a + 1) w) fun z => ?_
  rw [idem_frame, sub_mul]
  rcases pair_cases j hw ha with h | h | ⟨-, h⟩ | ⟨-, h⟩
  · have hg : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
    rw [crossOp_of_lt P Λ j g s h, crossOp_of_lt P Λ j g s (by omega),
      dotOp_of_lt P Λ j g (by omega), dotOp_of_lt P Λ j g (by omega),
      StendhalAlgebra.tau_sq_black P Λ
        ((insertBox_val_left (M := [some i, some i']) (by simpa using hw) (by simp; omega) z).trans
          (List.append_assoc _ _ _)) ha, sub_self]
    exact zero_mem _
  · have hg : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
    rw [crossOp_of_gt P Λ j g s h, crossOp_of_gt P Λ j g s (by omega),
      dotOp_of_ge P Λ j g (by omega), dotOp_of_ge P Λ j g (by omega), Nat.add_right_comm a 1,
      StendhalAlgebra.tau_sq_black P Λ
        ((insertBox_val_right (M := [some i, some i']) (l₂ := l₂) (by simpa using hw) (by omega)
          z).trans (List.append_assoc _ _ _)) (by simp; omega), sub_self]
    exact zero_mem _
  · simp at h
  · simp at h

/-- A black strand crossed twice below the cap with a red one on its right. -/
theorem crossOp_sq_black_red_mem (hR : HasBlackEdges R) (hs : HasFrameLoops P Λ R s ν) {i : I}
    {m : Fin l} (hw : w.1 = l₁ ++ some i :: none :: l₂) (hm : redCount l₁ = m)
    (ha : a = l₁.length) :
    crossOp P Λ g j s a (w.swap a) * crossOp P Λ g j s a w -
        dotOp P Λ g j a w ^ (Λ (gapSkip j m) i) ∈ capKilled P Λ R w := by
  have hlen : a + 1 < KLR.size ν + l := by
    have := w.length_eq; rw [hw] at this; simp at this; omega
  rcases pair_cases j hw ha with h | h | ⟨-, h⟩ | ⟨h, -⟩
  · refine ((carries_crossOp_swap hR a w).mul (carries_crossOp hR a w)).sub_mem
      (carries_dotOp_pow a w _) fun z => ?_
    have hg : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
    have := redCount_left_lt (isGap_gapPos j w) (M := [some i, none]) (l₂ := l₂)
      (by simpa using hw) (by simp; omega)
    simp [redCount] at this
    rw [idem_frame, sub_mul, crossOp_of_lt P Λ j g s h, crossOp_of_lt P Λ j g s (by omega),
      dotOp_of_lt P Λ j g (by omega),
      StendhalAlgebra.tau_sq_black_red P Λ
        ((insertBox_val_left (M := [some i, none]) (by simpa using hw) (by simp; omega) z).trans
          (List.append_assoc _ _ _))
        (m := gapSkip j m) (by rw [hm, gapSkip_of_left (by omega)]) ha, sub_self]
    exact zero_mem _
  · refine ((carries_crossOp_swap hR a w).mul (carries_crossOp hR a w)).sub_mem
      (carries_dotOp_pow a w _) fun z => ?_
    have hg : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
    have := le_redCount_right (isGap_gapPos j w) hw (by omega)
    rw [idem_frame, sub_mul, crossOp_of_gt P Λ j g s h, crossOp_of_gt P Λ j g s (by omega),
      dotOp_of_ge P Λ j g (by omega),
      StendhalAlgebra.tau_sq_black_red P Λ
        ((insertBox_val_right (M := [some i, none]) (l₂ := l₂) (by simpa using hw) (by omega)
          z).trans (List.append_assoc _ _ _))
        (m := gapSkip j m) (by rw [redCount_insert_right, hm, gapSkip_of_right (by omega)])
        (by simp; omega), sub_self]
    exact zero_mem _
  · simp at h
  · have hb : w.1[a]? = some (some i) := by rw [hw, ha]; simp
    have hq : gapPos j (w.swap a).1 = a := gapPos_swap_pred (j := j) h.symm hb hlen
    have hsw := Triple.swap_val_append hw ha
    rw [crossOp_before P Λ j g s h hb, crossOp_at P Λ j g s hq (i := i) (by rw [hsw, ha]; simp),
      dotOp_of_lt P Λ j g (by omega)]
    have hg₁ : w.IsGap j (a + 1) := h ▸ isGap_gapPos j w
    have hs₀ : (w.swap a).IsGap j a := by
      have := isGap_gapPos j (w.swap a)
      rwa [hq] at this
    have hg₀ : w.IsGap j a := by simpa using hs₀.swap (b := a) (by omega)
    have hj : (m : ℕ) = j := by
      have := hg₀.2
      rw [hw, ha] at this
      simp at this
      omega
    set S := slide P Λ (ν + g) a (KLR.size g + 2) with hS
    set B := slideBack P Λ (ν + g) a (KLR.size g + 2) with hB
    set t := tau P Λ (ν + g) (a + (KLR.size g + 2)) with ht
    set X := x P Λ (ν + g) (a + (KLR.size g + 2)) with hX
    set n := Λ (gapSkip j m) i with hn
    have inner : t * t - X ^ n ∈ frameKilled P Λ R hg₀ := by
      have c1 := carries_tau_right (R := R) (P := P) (Λ := Λ) hg₀ hs₀ le_rfl
      have c2 : Carries P Λ R hs₀ hg₀ t := carries_tau_right_swap hg₀ hs₀ le_rfl
      refine (c2.mul c1).sub_mem (carries_x_pow hg₀ (.inr le_rfl) _) fun z => ?_
      rw [idem_frame, sub_mul, StendhalAlgebra.tau_sq_black_red P Λ
        ((insertBox_val_right (M := [some i, none]) (l₂ := l₂) (by simpa using hw) ha.le z).trans
          (List.append_assoc _ _ _))
        (m := gapSkip j m) (by rw [redCount_insert_right, hm, gapSkip_of_right (by omega)])
        (by simp; omega), sub_self]
      exact zero_mem _
    rw [capKilled_eq hg₁ h]
    have h1 := mul_mem_frameKilled_right ((carries_slide hR hg₀ hg₁ hb) _ inner) B
    have h2 : S * X ^ n - x P Λ (ν + g) a ^ n * S ∈ frameKilled P Λ R hg₁ := by
      induction n with
      | zero => simp
      | succ n ih =>
        have e1 := mul_mem_frameKilled_right ih X
        have e2 := carries_x_pow hg₁ (c := a) (.inl (by omega)) n _
          (mem_frameKilled_of_badSpan hR hg₁ (.inr (by omega))
            (slide_mul_x_last (P := P) (lam := Λ) (ν := ν + g) (a := a) (n := KLR.size g + 2)))
        convert add_mem e1 e2 using 1
        rw [pow_succ, pow_succ, ← hX]
        simp only [sub_mul, mul_sub, mul_assoc, ← hS]
        abel
    have h2' := mul_mem_frameKilled_right h2 B
    have h3 := carries_x_pow hg₁ (c := a) (.inl (by omega)) n _ (hs w a i hg₀ hg₁ hb).1
    have := Submodule.smul_mem _ ((s i)⁻¹ : kˣ).val (add_mem h1 (add_mem h2' h3))
    convert this using 1
    simp only [sub_mul, mul_sub, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
      smul_smul, Units.inv_mul, one_smul, mul_one, ← hS, ← hB]
    abel

/-- A black strand crossed twice below the cap with a red one on its left. -/
theorem crossOp_sq_red_black_mem (hR : HasBlackEdges R) (hs : HasFrameLoops P Λ R s ν) {i : I}
    {m : Fin l} (hw : w.1 = l₁ ++ none :: some i :: l₂) (hm : redCount l₁ = m)
    (ha : a = l₁.length) :
    crossOp P Λ g j s a (w.swap a) * crossOp P Λ g j s a w -
        dotOp P Λ g j (a + 1) w ^ (Λ (gapSkip j m) i) ∈ capKilled P Λ R w := by
  have hlen : a + 1 < KLR.size ν + l := by
    have := w.length_eq; rw [hw] at this; simp at this; omega
  rcases pair_cases j hw ha with h | h | ⟨h, -⟩ | ⟨-, h⟩
  · refine ((carries_crossOp_swap hR a w).mul (carries_crossOp hR a w)).sub_mem
      (carries_dotOp_pow _ w _) fun z => ?_
    have hg : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
    have := redCount_left_lt (isGap_gapPos j w) (M := [none, some i]) (l₂ := l₂)
      (by simpa using hw) (by simp; omega)
    simp [redCount] at this
    rw [idem_frame, sub_mul, crossOp_of_lt P Λ j g s h, crossOp_of_lt P Λ j g s (by omega),
      dotOp_of_lt P Λ j g (by omega),
      StendhalAlgebra.tau_sq_red_black P Λ
        ((insertBox_val_left (M := [none, some i]) (by simpa using hw) (by simp; omega) z).trans
          (List.append_assoc _ _ _))
        (m := gapSkip j m) (by rw [hm, gapSkip_of_left (by omega)]) ha, sub_self]
    exact zero_mem _
  · refine ((carries_crossOp_swap hR a w).mul (carries_crossOp hR a w)).sub_mem
      (carries_dotOp_pow _ w _) fun z => ?_
    have hg : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
    have := le_redCount_right (isGap_gapPos j w) hw (by omega)
    rw [idem_frame, sub_mul, crossOp_of_gt P Λ j g s h, crossOp_of_gt P Λ j g s (by omega),
      dotOp_of_ge P Λ j g (by omega), Nat.add_right_comm a 1,
      StendhalAlgebra.tau_sq_red_black P Λ
        ((insertBox_val_right (M := [none, some i]) (l₂ := l₂) (by simpa using hw) (by omega)
          z).trans (List.append_assoc _ _ _))
        (m := gapSkip j m) (by rw [redCount_insert_right, hm, gapSkip_of_right (by omega)])
        (by simp; omega), sub_self]
    exact zero_mem _
  · have hb : w.1[a + 1]? = some (some i) := by rw [hw, ha]; simp
    have hq : gapPos j (w.swap a).1 = a + 1 := by
      have := gapPos_swap_self (j := j) (w := w) (i := i) (by rw [h]; exact hb)
      rwa [h] at this
    have hsw := Triple.swap_val_append hw ha
    have hb' : (w.swap a).1[a]? = some (some i) := by rw [hsw, ha]; simp
    rw [crossOp_at P Λ j g s h hb, crossOp_before P Λ j g s hq hb', dotOp_of_ge P Λ j g (by omega)]
    have hg₀ : w.IsGap j a := h ▸ isGap_gapPos j w
    have hs₀ : (w.swap a).IsGap j a := hg₀.swap (by omega)
    have hs₁ : (w.swap a).IsGap j (a + 1) := hq ▸ isGap_gapPos j (w.swap a)
    have hj : (m : ℕ) = j := by
      have := hg₀.2
      rw [hw, ha] at this
      simp at this
      omega
    set S := slide P Λ (ν + g) a (KLR.size g + 2) with hS
    set B := slideBack P Λ (ν + g) a (KLR.size g + 2) with hB
    set t := tau P Λ (ν + g) (a + (KLR.size g + 2)) with ht
    set X' := x P Λ (ν + g) (a + 1 + (KLR.size g + 2)) with hX'
    have c1 := carries_tau_right (R := R) (P := P) (Λ := Λ) hg₀ hs₀ le_rfl
    have c2 : Carries P Λ R hs₀ hg₀ t := carries_tau_right_swap hg₀ hs₀ le_rfl
    have inner : t * t - X' ^ (Λ (gapSkip j m) i) ∈ frameKilled P Λ R hg₀ := by
      refine (c2.mul c1).sub_mem (carries_x_pow hg₀ (.inr (by omega)) _) fun z => ?_
      rw [idem_frame, sub_mul, hX', Nat.add_right_comm a 1, StendhalAlgebra.tau_sq_red_black P Λ
        ((insertBox_val_right (M := [none, some i]) (l₂ := l₂) (by simpa using hw) ha.le z).trans
          (List.append_assoc _ _ _))
        (m := gapSkip j m) (by rw [redCount_insert_right, hm, gapSkip_of_right (by omega)])
        (by simp; omega), sub_self]
      exact zero_mem _
    rw [capKilled_eq hg₀ h]
    have h1 := mul_mem_frameKilled_right (c2 _ (hs (w.swap a) a i hs₀ hs₁ hb').2) t
    have := add_mem (Submodule.smul_mem _ ((s i)⁻¹ : kˣ).val h1) inner
    convert this using 1
    simp only [sub_mul, mul_sub, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul, Units.inv_mul, one_smul, one_mul, ← hS, ← hB]
    abel
  · simp at h

end FloerLinks.Webster.Stendhal

end
