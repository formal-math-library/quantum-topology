/-
The sharp bound on the stabilisation of the vertex sums of an adequate diagram.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexMinimal
import Canon.Lemmas.ColoredJones.Tail.VertexStable

/-!
# The first coefficients of the tails

The tails of the vertex sums of colours `N` and `N + 1` of an `A`-adequate diagram agree modulo
`q ^ (N + 1)`: along a fixed difference from the ground state the drop is constant, or it is at
least `8 (N + 1)` in both colours, and the series then change only beyond what the drop leaves.

## Main results

* `Diagram.PD.X_pow_dvd_vertexTail_succ_sub`: consecutive tails.
* `Diagram.PD.exists_tail_vertexTail`: the tail with this bound.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable {D : PD} {τ : D.Dart → ℤ}

/-- The symbols `(q)_a` and `(q)_b` agree modulo `q ^ (min a b + 1)`. -/
theorem X_pow_dvd_qPochhammerSelf_sub {j a b : ℕ} (h : a = b ∨ j ≤ a + 1 ∧ j ≤ b + 1) :
    (X : PowerSeries ℤ) ^ j ∣ qPochhammerSelf X a - qPochhammerSelf X b := by
  rcases h with rfl | ⟨ha, hb⟩
  · simp
  have key : ∀ m a, m ≤ a →
      (X : PowerSeries ℤ) ^ (m + 1) ∣ qPochhammerSelf X a - qPochhammerSelf X m := by
    intro m a hma
    induction a, hma using Nat.le_induction with
    | base => simp
    | succ a hma ih =>
      have hs : qPochhammerSelf (X : PowerSeries ℤ) (a + 1) - qPochhammerSelf X m =
          (qPochhammerSelf X a - qPochhammerSelf X m) -
            X ^ (a + 1) * qPochhammerSelf X a := by
        rw [qPochhammerSelf, prod_Icc_succ_top (by omega), ← qPochhammerSelf]
        ring
      rw [hs]
      exact dvd_sub ih (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)
  rcases le_total a b with hab | hab
  · exact dvd_sub_comm.1 ((pow_dvd_pow _ ha).trans (key a b hab))
  · exact (pow_dvd_pow _ hb).trans (key b a hab)

/-- So do their inverses. -/
theorem X_pow_dvd_invOfUnit_sub {j a b : ℕ} (h : a = b ∨ j ≤ a + 1 ∧ j ≤ b + 1) :
    (X : PowerSeries ℤ) ^ j ∣
      invOfUnit (qPochhammerSelf X a) 1 - invOfUnit (qPochhammerSelf X b) 1 := by
  have h1 := (dvd_neg.2 (X_pow_dvd_qPochhammerSelf_sub h)).mul_right
    (invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) a) 1 *
      invOfUnit (qPochhammerSelf X b) 1)
  convert h1 using 1
  linear_combination invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) b) 1 *
      qPochhammerSelf_X_mul_invOfUnit a -
    invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) a) 1 * qPochhammerSelf_X_mul_invOfUnit b

variable (hτ : D.IsStateTurning τ) (hA : D.IsAAdequate)
include hτ hA

/-- The drop is at least `8` times what the under darts of a crossing lose against the ground
state. -/
theorem eight_mul_underSum_sub_le_vertexDrop {N : ℕ} {m : D.Dart → ℤ} (hb : ∀ d, 0 ≤ m d)
    (he : ∀ d, m d + m (D.edge d) = N) (hc : ∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N)
    (c : D.Crossing) :
    8 * (N * D.underSum (spinVec (groundOut τ)) c - D.underSum m c) ≤ vertexDrop τ N m := by
  classical
  obtain ⟨x, a, hm, hx, ha, hxa⟩ := exists_layers hτ hb he hc
  rw [funext hm, vertexDrop_sum N fun t => spinVec (x t), underSum_sum]
  have h3 : 0 ≤ ∑ t ∈ range N, ∑ u ∈ range N, crossForm (spinVec (x t)) (spinVec (x u)) -
      ∑ t ∈ range N, crossForm (spinVec (x t)) (spinVec (x t)) := by
    rw [← sum_sub_distrib]
    refine sum_nonneg fun t ht => sub_nonneg.2 ?_
    exact single_le_sum (f := fun u => crossForm (spinVec (x t)) (spinVec (x u)))
      (fun u _ => crossForm_spinVec_nonneg _ _) ht
  have h1 : 8 * (N * D.underSum (spinVec (groundOut τ)) c -
      ∑ t ∈ range N, D.underSum (spinVec (x t)) c) ≤
      ∑ t ∈ range N, vertexDrop τ 1 (spinVec (x t)) := by
    rw [show (N : ℤ) * D.underSum (spinVec (groundOut τ)) c =
      ∑ _t ∈ range N, D.underSum (spinVec (groundOut τ)) c by simp, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun t ht => ?_
    rcases eq_or_ne (x t) (groundOut τ) with h | h
    · simp [h, vertexDrop_one_groundOut hτ hA]
    have h8 := eight_le_vertexDrop_one hτ hA (hx t (mem_range.1 ht)) h
    obtain ⟨i, hi⟩ := (by decide : ∀ b, ∃ i : ZMod 4, VertexLocal.label b i = false) (D.oddOver c)
    rw [underSum_spinVec, underSum_spinVec]
    by_cases hu : VertexLocal.underCount (D.oddOver c) (fun i => x t (c, i)) = 0
    · have := sixteen_le_vertexDrop_one hτ hA (hx t (mem_range.1 ht)) h hu
      rw [hu, VertexLocal.underCount_eq _ _ i hi]
      split_ifs <;> omega
    · rw [VertexLocal.underCount_eq _ _ i hi] at hu
      rw [VertexLocal.underCount_eq _ _ i hi, VertexLocal.underCount_eq _ _ i hi]
      split_ifs at hu ⊢ <;> omega
  linarith

/-- **One more ground layer keeps the drop, or the drop is large.** -/
theorem vertexDrop_succ_eq_or_le {N : ℕ} {m : D.Dart → ℤ} (hb : ∀ d, 0 ≤ m d)
    (he : ∀ d, m d + m (D.edge d) = N) (hc : ∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N) :
    vertexDrop τ (N + 1 : ℕ) (fun d => m d + spinVec (groundOut τ) d) = vertexDrop τ N m ∨
      (8 * ((N : ℤ) + 1) ≤ vertexDrop τ N m ∧
        8 * ((N : ℤ) + 1) ≤
          vertexDrop τ (N + 1 : ℕ) fun d => m d + spinVec (groundOut τ) d) := by
  classical
  obtain ⟨x, a, hm, hx, ha, hxa⟩ := exists_layers hτ hb he hc
  set g := spinVec (groundOut τ) with hgdef
  let y : ℕ → D.Dart → ℤ := fun t => if t < N then spinVec (x t) else g
  have hy : ∀ t ∈ range N, y t = spinVec (x t) := fun t ht => if_pos (mem_range.1 ht)
  have hyN : y N = g := if_neg (lt_irrefl N)
  have hm' : (fun d => m d + g d) = fun d => ∑ t ∈ range (N + 1), y t d := funext fun d => by
    rw [sum_range_succ, hyN, sum_congr rfl fun t ht => by rw [hy t ht], hm d]
  have hgg : crossForm g g = 0 := cornerForm_one_groundOut hτ hA
  set A := ∑ t ∈ range N, (crossForm (spinVec (x t)) g + crossForm g (spinVec (x t)))
  have hdiff : vertexDrop τ (N + 1 : ℕ) (fun d => m d + g d) =
      vertexDrop τ N m + 4 * A := by
    rw [hm', vertexDrop_sum, funext hm, vertexDrop_sum N fun t => spinVec (x t)]
    have h1 : ∀ (F : (D.Dart → ℤ) → ℤ), ∑ t ∈ range N, F (y t) =
        ∑ t ∈ range N, F (spinVec (x t)) := fun F => sum_congr rfl fun t ht => by rw [hy t ht]
    have h2 : ∑ t ∈ range (N + 1), ∑ u ∈ range (N + 1), crossForm (y t) (y u) =
        ∑ t ∈ range N, ∑ u ∈ range N, crossForm (spinVec (x t)) (spinVec (x u)) + A := by
      simp only [sum_range_succ, sum_add_distrib, hyN, hgg, A]
      rw [sum_congr rfl fun t ht => sum_congr rfl fun u hu => by rw [hy t ht, hy u hu],
        h1 fun v => crossForm v g, h1 fun v => crossForm g v]
      ring
    rw [h2, sum_range_succ, sum_range_succ, hyN, hgg, vertexDrop_one_groundOut hτ hA,
      h1 fun v => vertexDrop τ 1 v, h1 fun v => crossForm v v]
    ring
  by_cases hA0 : A = 0
  · left
    rw [hdiff, hA0, mul_zero, add_zero]
  right
  obtain ⟨t₀, ht₀, hL⟩ := exists_ne_zero_of_sum_ne_zero hA0
  have h16 : 16 ≤ vertexDrop τ 1 (spinVec (x t₀)) := by
    have h8 : ¬ vertexDrop τ 1 (spinVec (x t₀)) ≤ 8 := fun h =>
      hL (crossForm_add_crossForm_eq_zero hτ hA (hx t₀ (mem_range.1 ht₀)) h)
    have := eight_dvd_vertexDrop_one hτ (hx t₀ (mem_range.1 ht₀))
    omega
  have hL2 : 2 ≤ crossForm (spinVec (x t₀)) g + crossForm g (spinVec (x t₀)) := by
    have h2 := two_dvd_crossForm_add (isSpinState_groundOut hτ) (ha t₀)
      (b := fun _ => 0) (y := g) (fun _ => rfl) (hxa t₀ (mem_range.1 ht₀))
      fun d => by simp [hgdef]
    have := crossForm_spinVec_nonneg (x t₀) (groundOut τ)
    have := crossForm_spinVec_nonneg (groundOut τ) (x t₀)
    simp only [← hgdef] at *
    omega
  have hpos : 2 ≤ A := hL2.trans (single_le_sum (f := fun t =>
    crossForm (spinVec (x t)) g + crossForm g (spinVec (x t))) (fun t _ => by
      have := crossForm_spinVec_nonneg (x t) (groundOut τ)
      have := crossForm_spinVec_nonneg (groundOut τ) (x t)
      simp only [← hgdef] at *
      omega) ht₀)
  suffices hmain : 8 * ((N : ℤ) + 1) ≤ vertexDrop τ N m from ⟨hmain, by omega⟩
  rw [funext hm, vertexDrop_sum N fun t => spinVec (x t)]
  set f := fun t u => crossForm (spinVec (x t)) (spinVec (x u)) with hf
  have hnn : ∀ t u, 0 ≤ f t u := fun t u => crossForm_spinVec_nonneg _ _
  have hoff : ∑ u ∈ (range N).erase t₀, (f t₀ u + f u t₀) ≤
      ∑ t ∈ range N, ∑ u ∈ range N, f t u - ∑ t ∈ range N, f t t := by
    rw [← sum_sub_distrib, ← add_sum_erase _ _ ht₀, sum_add_distrib]
    refine add_le_add ?_ (sum_le_sum fun t ht => ?_)
    · rw [← add_sum_erase _ _ ht₀, add_sub_cancel_left]
    · obtain ⟨hne, ht'⟩ := mem_erase.1 ht
      rw [← add_sum_erase _ _ ht', add_sub_cancel_left]
      exact single_le_sum (f := f t) (fun u _ => hnn t u) (mem_erase.2 ⟨hne.symm, ht₀⟩)
  have heach : 8 * ((N : ℤ) - 1) ≤ ∑ u ∈ (range N).erase t₀,
      (vertexDrop τ 1 (spinVec (x u)) + 4 * (f t₀ u + f u t₀)) := by
    have hcard : (((range N).erase t₀).card : ℤ) = (N : ℤ) - 1 := by
      rw [card_erase_of_mem ht₀, card_range]
      have := mem_range.1 ht₀
      omega
    rw [← hcard, mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun u hu => ?_
    obtain ⟨-, hu'⟩ := mem_erase.1 hu
    have := hnn t₀ u
    have := hnn u t₀
    rcases eq_or_ne (x u) (groundOut τ) with h | h
    · have hz := vertexDrop_one_groundOut hτ hA
      simp only [hf, h, ← hgdef] at hz ⊢
      omega
    · have := eight_le_vertexDrop_one hτ hA (hx u (mem_range.1 hu')) h
      omega
  rw [sum_add_distrib, ← mul_sum] at heach
  rw [← add_sum_erase _ _ ht₀]
  simp only [hf] at hoff heach ⊢
  linarith

/-- Along a fixed difference from the ground state, the terms of consecutive colours agree modulo
`q ^ (N + 1)`. -/
theorem dvd_stateNear_succ_sub (z : D.Dart → ℤ) (N : ℕ) :
    (X : PowerSeries ℤ) ^ (N + 1) ∣
      (if (∀ d, 0 ≤ z d + (N + 1 : ℕ) * spinVec (groundOut τ) d) ∧
          stateNear τ z (N + 1) ∈ D.vertexStates (N + 1)
        then vertexTerm τ (N + 1) (stateNear τ z (N + 1)) else 0) -
      if (∀ d, 0 ≤ z d + (N : ℕ) * spinVec (groundOut τ) d) ∧
          stateNear τ z N ∈ D.vertexStates N
        then vertexTerm τ N (stateNear τ z N) else 0 := by
  classical
  set g := spinVec (groundOut τ) with hgdef
  have hg01 : ∀ d, g d = 0 ∨ g d = 1 := fun d => by
    simp only [hgdef, spinVec]
    split <;> simp
  have hgu : ∀ c, 1 ≤ D.underSum g c := fun c => by
    have h4 := underCount_groundOut_ne_zero hτ hA c
    rw [← underSum_spinVec, ← hgdef] at h4
    have h3 : 0 ≤ D.underSum g c := sum_nonneg fun i _ => by
      rcases hg01 (c, i) with h | h <;> rw [h] <;> split_ifs <;> simp
    omega
  have hge : ∀ d, g d + g (D.edge d) = 1 := fun d => by
    simp only [hgdef, spinVec, (isSpinState_groundOut hτ).1]
    cases groundOut τ d <;> simp
  have hgc : ∀ c, ∑ i : ZMod 4, g (c, i) = 2 := (isSpinState_groundOut hτ).2
  have hU : ∀ (M : ℤ) c, D.underSum (fun d => z d + M * g d) c =
      D.underSum z c + M * D.underSum g c := fun M c => by
    simp only [underSum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  have hcast : ∀ M : ℕ, (∀ d, 0 ≤ z d + (M : ℕ) * g d) →
      (fun d => ((stateNear τ z M d : ℕ) : ℤ)) = fun d => z d + M * g d :=
    fun M h => funext fun d => by
    simp only [stateNear, ← hgdef]
    exact Int.toNat_of_nonneg (h d)
  have hmem : ∀ M : ℕ, (∀ d, 0 ≤ z d + (M : ℕ) * g d) →
      (stateNear τ z M ∈ D.vertexStates M ↔ (∀ d, z d + z (D.edge d) = 0) ∧
        (∀ c, ∑ i : ZMod 4, z (c, i) = 0) ∧
          ∀ c, (M : ℤ) ≤ D.underSum z c + M * D.underSum g c) := by
    intro M hM
    have h := fun d => congrFun (hcast M hM) d
    rw [mem_vertexStates]
    refine and_congr (forall_congr' fun d => ?_) (and_congr (forall_congr' fun c => ?_)
      (forall_congr' fun c => ?_))
    · rw [← Nat.cast_inj (R := ℤ), Nat.cast_add, h, h]
      constructor <;> intro h'
      · linear_combination h' - (M : ℤ) * hge d
      · linear_combination h' + (M : ℤ) * hge d
    · rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
      simp only [h, sum_add_distrib, ← mul_sum, hgc]
      push_cast
      constructor <;> intro h' <;> linarith
    · rw [← Int.ofNat_le, cast_underSum, hcast M hM, hU]
  have hbound : ∀ M : ℕ, (∀ d, 0 ≤ z d + (M : ℕ) * g d) → stateNear τ z M ∈ D.vertexStates M →
      (∀ d, |z d| ≤ vertexExcess τ M (stateNear τ z M)) ∧
        ∀ c, -D.underSum z c ≤ vertexExcess τ M (stateNear τ z M) := by
    intro M hnn hm
    refine ⟨fun d => ?_, fun c => ?_⟩
    · have h := abs_sub_le_vertexExcess hτ hA hm d
      rwa [congrFun (hcast M hnn) d, ← hgdef, add_sub_cancel_right] at h
    · obtain ⟨hb, he, hc⟩ := cast_mem_vertexStates hm
      have h := eight_mul_underSum_sub_le_vertexDrop hτ hA hb he hc c
      rw [← eight_mul_vertexExcess hτ hA hm, hcast M hnn, hU, ← hgdef] at h
      linarith
  have hmono : (∀ d, 0 ≤ z d + (N : ℕ) * g d) ∧ stateNear τ z N ∈ D.vertexStates N →
      (∀ d, 0 ≤ z d + (N + 1 : ℕ) * g d) ∧ stateNear τ z (N + 1) ∈ D.vertexStates (N + 1) := by
    rintro ⟨h, hm⟩
    have h' : ∀ d, 0 ≤ z d + (N + 1 : ℕ) * g d := fun d => by
      have := h d
      rcases hg01 d with hd | hd <;> rw [hd] at this ⊢ <;> push_cast <;> omega
    obtain ⟨h1, h2, h3⟩ := (hmem N h).1 hm
    refine ⟨h', (hmem (N + 1) h').2 ⟨h1, h2, fun c => ?_⟩⟩
    have := h3 c
    have := hgu c
    push_cast
    nlinarith
  have hbig : ∀ M : ℕ, N + 1 ≤ vertexExcess τ M (stateNear τ z M) →
      (X : PowerSeries ℤ) ^ (N + 1) ∣ vertexTerm τ M (stateNear τ z M) := fun M h =>
    Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ h) _) _
  by_cases h₁ : (∀ d, 0 ≤ z d + (N + 1 : ℕ) * g d) ∧
      stateNear τ z (N + 1) ∈ D.vertexStates (N + 1)
  swap
  · rw [if_neg h₁, if_neg (mt hmono h₁)]
    simp
  obtain ⟨hz, hu⟩ := hbound (N + 1) h₁.1 h₁.2
  rw [if_pos h₁]
  by_cases h₀ : (∀ d, 0 ≤ z d + (N : ℕ) * g d) ∧ stateNear τ z N ∈ D.vertexStates N
  swap
  · -- a state that is new in colour `N + 1`
    rw [if_neg h₀, sub_zero]
    refine hbig (N + 1) ?_
    by_cases hnn : ∀ d, 0 ≤ z d + (N : ℕ) * g d
    · obtain ⟨h1, h2, h3⟩ := (hmem (N + 1) h₁.1).1 h₁.2
      obtain ⟨c, hc⟩ : ∃ c, D.underSum z c + N * D.underSum g c < N := by
        by_contra hcon
        push Not at hcon
        exact h₀ ⟨hnn, (hmem N hnn).2 ⟨h1, h2, hcon⟩⟩
      have h3c := h3 c
      push_cast at h3c
      have := hu c
      rcases (hgu c).lt_or_eq with h | h
      · have : 2 * (N : ℤ) ≤ N * D.underSum g c := by nlinarith
        omega
      · rw [← h] at hc h3c
        omega
    · push Not at hnn
      obtain ⟨d, hd⟩ := hnn
      have h1 := h₁.1 d
      have := neg_le_of_abs_le (hz d)
      rcases hg01 d with h | h <;> rw [h] at hd h1 <;> push_cast at hd h1 <;> omega
  obtain ⟨hz₀, hu₀⟩ := hbound N h₀.1 h₀.2
  rw [if_pos h₀]
  obtain ⟨hb, he, hc⟩ := cast_mem_vertexStates h₀.2
  have hsucc := vertexDrop_succ_eq_or_le hτ hA hb he hc
  have hm1 : (fun d => ((stateNear τ z N d : ℕ) : ℤ) + g d) =
      fun d => ((stateNear τ z (N + 1) d : ℕ) : ℤ) := funext fun d => by
    rw [congrFun (hcast N h₀.1) d, congrFun (hcast (N + 1) h₁.1) d]
    push_cast
    ring
  rw [← hgdef, hm1, ← eight_mul_vertexExcess hτ hA h₀.2,
    ← eight_mul_vertexExcess hτ hA h₁.2] at hsucc
  rcases hsucc with hsame | ⟨hd₀, hd₁⟩
  swap
  · exact dvd_sub (hbig _ (by omega)) (hbig _ (by omega))
  have hE : vertexExcess τ (N + 1) (stateNear τ z (N + 1)) =
      vertexExcess τ N (stateNear τ z N) := by
    omega
  set E := vertexExcess τ N (stateNear τ z N) with hEdef
  -- equal drops give equal signs
  have hR : (D.cornerForm (N + 1 : ℕ) fun d => (stateNear τ z (N + 1) d : ℤ)) =
      D.cornerForm N fun d => (stateNear τ z N d : ℤ) := by
    obtain ⟨α, β, γ, haff⟩ := vertexDrop_add_smul_groundOut hτ hA z
    have e₀ := (haff N).2
    have e₁ := (haff (N + 1 : ℕ)).2
    rw [← hgdef, ← hcast N h₀.1, ← eight_mul_vertexExcess hτ hA h₀.2, ← hEdef] at e₀
    rw [← hgdef, ← hcast (N + 1) h₁.1, ← eight_mul_vertexExcess hτ hA h₁.2, hE] at e₁
    push_cast at e₁
    have hα : α = 0 := by linarith
    rw [hcast N h₀.1, hcast (N + 1) h₁.1, hgdef, (haff N).1, (haff (N + 1 : ℕ)).1, hα]
    simp
  rw [vertexTerm, vertexTerm, hE, hR, ← mul_sub, mul_assoc]
  rcases Nat.lt_or_ge N E with hlt | hle
  · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow _ hlt) _) _
  refine Dvd.dvd.mul_left ?_ _
  obtain ⟨j, hj⟩ : ∃ j, N + 1 = E + j := ⟨N + 1 - E, by omega⟩
  rw [show (X : PowerSeries ℤ) ^ (N + 1) = X ^ E * X ^ j by rw [← pow_add, hj]]
  refine mul_dvd_mul_left _ ?_
  have hv₀ := congrFun (hcast N h₀.1)
  have hv₁ := congrFun (hcast (N + 1) h₁.1)
  have hval : ∀ d, stateNear τ z (N + 1) d = stateNear τ z N d ∨
      j ≤ stateNear τ z (N + 1) d + 1 ∧ j ≤ stateNear τ z N d + 1 := fun d => by
    have a₀ := hv₀ d
    have a₁ := hv₁ d
    have := neg_le_of_abs_le (hz₀ d)
    rcases hg01 d with h | h <;> rw [h] at a₀ a₁ <;> push_cast at a₀ a₁
    · left; omega
    · right; omega
  have hku : ∀ c, D.underSum (stateNear τ z (N + 1)) c - (N + 1) =
        D.underSum (stateNear τ z N) c - N ∨
      j ≤ D.underSum (stateNear τ z (N + 1)) c - (N + 1) + 1 ∧
        j ≤ D.underSum (stateNear τ z N) c - N + 1 := fun c => by
    have k₁ : ((D.underSum (stateNear τ z (N + 1)) c : ℕ) : ℤ) =
        D.underSum z c + (N + 1 : ℕ) * D.underSum g c := by
      rw [cast_underSum, hcast (N + 1) h₁.1, hU]
    have k₀ : ((D.underSum (stateNear τ z N) c : ℕ) : ℤ) =
        D.underSum z c + N * D.underSum g c := by
      rw [cast_underSum, hcast N h₀.1, hU]
    have := ((mem_vertexStates D).1 h₁.2).2.2 c
    have := ((mem_vertexStates D).1 h₀.2).2.2 c
    have := hu₀ c
    push_cast at k₁
    rcases (hgu c).lt_or_eq with h | h
    · right
      have : 2 * (N : ℤ) ≤ N * D.underSum g c := by nlinarith
      have : 2 * ((N : ℤ) + 1) ≤ ((N : ℤ) + 1) * D.underSum g c := by nlinarith
      omega
    · left
      rw [← h, mul_one] at k₀ k₁
      omega
  have hsub : ∀ (M : ℕ), stateNear τ z M ∈ D.vertexStates M → ∀ d,
      M - stateNear τ z M d = stateNear τ z M (D.edge d) := fun M hM d => by
    have := ((mem_vertexStates D).1 hM).1 d
    omega
  refine dvd_mul_sub_mul (ColoredJones.Tail.Centred.dvd_prod_sub_prod _ fun d _ => ?_)
    (ColoredJones.Tail.Centred.dvd_prod_sub_prod _ fun c _ => X_pow_dvd_invOfUnit_sub (hku c))
  refine dvd_mul_sub_mul (X_pow_dvd_qPochhammerSelf_sub (hval d)) ?_
  rw [hsub _ h₁.2, hsub _ h₀.2]
  exact X_pow_dvd_invOfUnit_sub (hval (D.edge d))

/-- **Consecutive tails agree modulo `q ^ (N + 1)`.** -/
theorem X_pow_dvd_vertexTail_succ_sub (N : ℕ) :
    (X : PowerSeries ℤ) ^ (N + 1) ∣ vertexTail τ (N + 1) - vertexTail τ N := by
  classical
  refine dvd_mul_sub_mul ?_ ?_
  · have h := dvd_sum (s := Fintype.piFinset fun _ : D.Dart => Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ))
      fun z _ => dvd_stateNear_succ_sub hτ hA z N
    rw [sum_sub_distrib] at h
    have h₁ := dvd_sum_vertexTerm_sub hτ hA (N + 1) (N + 1)
    have h₀ := dvd_sum_vertexTerm_sub hτ hA N (N + 1)
    convert dvd_add (dvd_sub h₁ h₀) h using 1
    ring
  · refine (?_ : (X : PowerSeries ℤ) ^ (N + 1) ∣ _).trans (sub_dvd_pow_sub_pow _ _ _)
    rw [sum_range_succ _ (N + 1), add_sub_cancel_left]

/-- **The tail, with the agreement of the first `N + 1` coefficients of colour `N`.** -/
theorem exists_tail_vertexTail :
    ∃ t : PowerSeries ℤ, ∀ N i : ℕ, i ≤ N → coeff i (vertexTail τ N) = coeff i t := by
  refine ⟨PowerSeries.mk fun i => coeff i (vertexTail τ i), fun N i hi => ?_⟩
  rw [coeff_mk]
  induction N, hi using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [← ih, ← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.1 (X_pow_dvd_vertexTail_succ_sub hτ hA N) i (by omega)

end PD

end Diagram
