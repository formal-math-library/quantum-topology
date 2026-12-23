/-
The presentations of the sporadic types IX to XII.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Descent
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Pattern
import Mathlib.Tactic.IntervalCases

/-!
# The sporadic types

In each of the four families the two halves of a period come from moves `prefixⁿ · middle ·
suffix` with a fixed middle.  After the outer moves are absorbed into the letters the relations no
longer depend on `n`, and each of the four remaining presentations is trivial.

## Main results

* `FarFloer.BergeWords.killsBoth_nine`, `…_ten`, `…_eleven`, `…_twelve`: the four families.
-/

namespace FarFloer.BergeWords

variable {G : Type*} [Group G]

/-- Moves follow each other. -/
theorem subst_append (o o' : List Bool) (w : G × G) : subst (o ++ o') w = subst o' (subst o w) :=
  List.foldl_append ..

/-- A repeated move. -/
theorem subst_replicate (m : ℕ) (w : G × G) :
    subst (List.replicate m true) w = (w.1 * w.2 ^ m, w.2) ∧
      subst (List.replicate m false) w = (w.1, w.1 ^ m * w.2) := by
  induction m generalizing w with
  | zero => simp [subst]
  | succ m ih =>
    simp only [List.replicate_succ', subst_append, (ih w).1, (ih w).2]
    simp only [subst, List.foldl, move, cond_true, cond_false]
    exact ⟨by rw [pow_succ, mul_assoc], by rw [pow_succ', mul_assoc]⟩

/-- The moves `β^n · mid · α^n` on a pair. -/
theorem subst_sandwich_true (mid : List Bool) (n : ℕ) (z x : G) :
    subst (List.replicate n true ++ mid ++ List.replicate n false) (z, x) =
      ((subst mid (z * x ^ n, x)).1,
        (subst mid (z * x ^ n, x)).1 ^ n * (subst mid (z * x ^ n, x)).2) := by
  rw [subst_append, subst_append, (subst_replicate n (z, x)).1, (subst_replicate n _).2]

/-- The moves `α^n · mid · β^(n+1)` on a pair. -/
theorem subst_sandwich_false (mid : List Bool) (n : ℕ) (z x : G) :
    subst (List.replicate n false ++ mid ++ List.replicate (n + 1) true) (z, x) =
      ((subst mid (z, z ^ n * x)).1 * (subst mid (z, z ^ n * x)).2 ^ (n + 1),
        (subst mid (z, z ^ n * x)).2) := by
  rw [subst_append, subst_append, (subst_replicate n (z, x)).2, (subst_replicate (n + 1) _).1]

/-- The matrix of `β^n · mid · α^m`, or of the sandwich the other way round, from that of `mid`. -/
theorem substMatrix_sandwich (mid : List Bool) {a b c d : ℕ} (h : substMatrix mid = (a, b, c, d))
    (n m : ℕ) :
    substMatrix (List.replicate n true ++ mid ++ List.replicate m false) =
        (a, m * a + b, n * a + c, n * (m * a + b) + (m * c + d)) ∧
      substMatrix (List.replicate n false ++ mid ++ List.replicate m true) =
        (a + n * c + m * (b + n * d), b + n * d, c + m * d, d) := by
  have hn : ∀ o : List Bool, ∀ n, substMatrix (List.replicate n true ++ o) =
      ((substMatrix o).1, (substMatrix o).2.1, n * (substMatrix o).1 + (substMatrix o).2.2.1,
        n * (substMatrix o).2.1 + (substMatrix o).2.2.2) ∧
      substMatrix (List.replicate n false ++ o) =
        ((substMatrix o).1 + n * (substMatrix o).2.2.1, (substMatrix o).2.1 + n * (substMatrix o).2.2.2,
          (substMatrix o).2.2.1, (substMatrix o).2.2.2) := by
    intro o n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, substMatrix, ih.1, ih.2, Prod.mk.injEq,
        true_and, and_true]
      constructor <;> constructor <;> ring
  have hm : ∀ m, substMatrix (mid ++ List.replicate m false) = (a, m * a + b, c, m * c + d) ∧
      substMatrix (mid ++ List.replicate m true) = (a + m * b, b, c + m * d, d) := by
    intro m
    induction m with
    | zero => simp [h]
    | succ m ih =>
      simp only [List.replicate_succ', ← List.append_assoc, substMatrix_append, ih.1, ih.2,
        cond_true, cond_false, Prod.mk.injEq, true_and, and_true]
      constructor <;> constructor <;> ring
  rw [List.append_assoc, List.append_assoc, (hn _ n).1, (hn _ n).2, (hm m).1, (hm m).2]
  simp only [Prod.mk.injEq, true_and, and_true]
  ring

/-- **Positive sporadic families.** If moves with matrix `(a, b, c, d)` send `(z, x)` to a pair on
which `U = x` and `x (V x⁻¹ z)² = 1` force triviality, the rotation with window `D + 2`, for
`D = a + 2 b` and `p = (a + c) + 2 (b + d)`, is trivialising with `h = a + c - 1` steps. -/
theorem killsBoth_of_moves {p q : ℕ} (o : List Bool) {a b c d : ℕ}
    (ho : substMatrix o = (a, b, c, d)) (hb : 0 < b + d)
    (hp : p = a + c + (b + d) + (b + d)) (hh : 2 ≤ a + c) (hlt : a + b + b + 1 < p)
    (hq : p ∣ q + (a + b + b))
    (htriv : ∀ (G : Type) [Group G] (z x : G), (subst o (z, x)).1 = x →
      x * ((subst o (z, x)).2 * x⁻¹ * z) * ((subst o (z, x)).2 * x⁻¹ * z) = 1 → z = 1 ∧ x = 1) :
    KillsBoth p q (a + c - 1) (a + b + b + 2) true := by
  intro G _ X Y hR hS
  have hdet := substMatrix_det o
  rw [ho] at hdet
  dsimp only at hdet
  have hdetz : ((a + b : ℕ) : ℤ) * ((b + d : ℕ) : ℤ) - b * ((a + c + (b + d) : ℕ) : ℤ) = 1 := by
    zify at hdet ⊢
    linear_combination hdet
  have hdetz' : (a : ℤ) * ((b + d : ℕ) : ℤ) - b * ((a + c : ℕ) : ℤ) = 1 := by
    zify at hdet ⊢
    linear_combination hdet
  subst hp
  obtain ⟨h2a, h2b⟩ := descend_two X Y (la := a + c + (b + d)) (a := a + b) (lb := b + d) (b := b)
    (by omega) (by omega) hb (by omega) hdetz hlt
  rw [segment_congr (f := descend (a + c + (b + d) + (b + d)) (a + b + b) (a + b + b + 2)) (t := 0)
    fun i _ => hit_eq_descend hq _, segment_add, Nat.zero_add, h2a, h2b] at hR
  have hsub := subst_eq_segment X Y o
  rw [ho] at hsub
  have hsplit := descend_split X Y (la := a + c) (a := a) (lb := b + d) (b := b) (by omega) (by omega)
    hdetz'
  have hAB : christoffel X Y (a + c + (b + d)) (a + b) =
      christoffel X Y (a + c) a * christoffel X Y (b + d) b := by
    rw [christoffel, segment_add, Nat.zero_add, hsplit.1, hsplit.2]
  have hU : christoffel X Y (a + c) a = Y := by
    have h0 : descend (a + c) a a 0 = true := by
      simp [descend, (substMatrix_pos o).1.trans_eq (congrArg Prod.fst ho)]
    have hlast : descend (a + c) a a (a + c - 1) = false := by
      rw [descend, decide_eq_false_iff_not, show -(((a + c - 1 : ℕ) : ℤ) * a) =
        (a : ℤ) + ((a + c : ℕ) : ℤ) * (-(a : ℤ)) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
        Int.add_mul_emod_self_left]
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · rw [mul_zero, zero_add] at hdet
        have := Nat.eq_one_of_mul_eq_one_right hdet
        omega
      · rw [Int.emod_eq_of_lt (by positivity) (by omega)]
        exact lt_irrefl _
    rw [christoffel_eq_letter_mul X Y hh, h0, hlast,
      show a + c - 2 = a + c - 1 - 1 by omega,
      segment_congr (f := hit (a + c + (b + d) + (b + d)) q (a + b + b + 2)) (t := 1) fun i hi => ?_,
      eq_inv_of_mul_eq_one_left hS]
    · simp [letter]
    · rw [hit_eq_descend hq, (descend_wider hdetz hlt (i := 1 + i) (by omega)).2,
        ← (descend_mediant (by omega) (by omega) hdetz).1 (1 + i) (by omega),
        (descend_mediant (by omega) (by omega) hdetz').1 (1 + i) (by omega)]
      simp
      omega
  have h1 : (subst o (X, Y)).1 = Y := by rw [hsub]; exact hU
  refine htriv G X Y h1 ?_
  rw [hAB, hU] at hR
  rw [hsub]
  dsimp only
  rw [← hR]
  group

/-- **Negative sporadic families.** The mirror case: the window is `q - 2` and the two halves of
the period are `U` and `U V`. -/
theorem killsBoth_of_moves_neg {p q : ℕ} (o : List Bool) {a b c d : ℕ}
    (ho : substMatrix o = (a, b, c, d)) (hb : 2 ≤ b + d) (ha : 2 ≤ a + c)
    (hp : p = a + c + (a + c + (b + d))) (hq2 : 2 ≤ q) (hqp : q < p)
    (hq : p = q + (a + (a + b)))
    (htriv : ∀ (G : Type) [Group G] (z x : G), (subst o (z, x)).2 * x⁻¹ * z * x = 1 →
      (subst o (z, x)).1 * x⁻¹ * z * ((subst o (z, x)).1 * (subst o (z, x)).2 * x⁻¹ * z) = 1 →
      z = 1 ∧ x = 1) :
    KillsBoth p q (b + d + 1) (q - 2) true := by
  intro G _ X Y hR hS
  have hdet := substMatrix_det o
  rw [ho] at hdet
  dsimp only at hdet
  have hdetz : ((a : ℕ) : ℤ) * ((a + c + (b + d) : ℕ) : ℤ) - ((a + b : ℕ) : ℤ) * ((a + c : ℕ) : ℤ) =
      1 := by
    zify at hdet ⊢
    linear_combination hdet
  have hdetz' : (a : ℤ) * ((b + d : ℕ) : ℤ) - b * ((a + c : ℕ) : ℤ) = 1 := by
    zify at hdet ⊢
    linear_combination hdet
  have hsub := subst_eq_segment Y X o
  rw [ho] at hsub
  obtain ⟨h2a, h2b⟩ := descend_two Y X (la := a + c) (a := a) (lb := a + c + (b + d)) (b := a + b)
    (by omega) (by omega) (by omega) (by omega) hdetz (by omega)
  rw [← hp] at h2a h2b
  set D := a + (a + b) with hD
  set e := descend p D (D + 2) with he
  -- the exchanged sequence is the window two wider, moved by two steps of the first half
  have hmove : ∀ i, (!hit p q (q - 2) i) = e ((i + (2 * (a + c) - 1)) % p) := fun i => by
    have hp0 : (0 : ℤ) < p := by omega
    have hqz : (p : ℤ) = q + D := by exact_mod_cast hq
    have hPN : (a : ℤ) * p - ((a + c : ℕ) : ℤ) * D = 1 := by
      rw [hp, hD]; push_cast at hdetz ⊢; linarith
    simp only [he, hit, descend, ← decide_not, decide_eq_decide]
    rw [not_lt, ← @Nat.cast_le ℤ]
    push_cast [Nat.cast_sub hq2, Nat.cast_sub (show 1 ≤ 2 * (a + c) by omega)]
    rw [show -((((i : ℤ) + (2 * ((a : ℤ) + c) - 1)) % p) * D) =
        -(((i : ℤ) + (2 * ((a : ℤ) + c) - 1)) * D) +
          p * ((((i : ℤ) + (2 * ((a : ℤ) + c) - 1)) / p) * D) by
        have := Int.mul_ediv_add_emod ((i : ℤ) + (2 * ((a : ℤ) + c) - 1)) p
        linear_combination (-(D : ℤ)) * this,
      Int.add_mul_emod_self_left]
    set ρ := ((i : ℤ) * q) % (p : ℤ) with hρ
    have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ hp0.ne'
    have hρ1 : ρ < p := Int.emod_lt_of_pos _ hp0
    have hdiv := Int.mul_ediv_add_emod ((i : ℤ) * q) p
    rw [← hρ] at hdiv
    rw [show -(((i : ℤ) + (2 * ((a : ℤ) + c) - 1)) * D) =
        ρ + 2 + D + p * ((i * q : ℤ) / p - i - 2 * a) by
      push_cast at hPN
      linear_combination (i : ℤ) * hqz + 2 * hPN - hdiv,
      Int.add_mul_emod_self_left]
    rcases lt_or_ge (ρ + 2 + D) p with hlt' | hge'
    · rw [Int.emod_eq_of_lt (by omega) hlt']
      omega
    · rw [show ρ + 2 + (D : ℤ) = ρ + 2 + D - p + p * 1 by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  have hR' : segment Y X e 0 p = 1 :=
    segment_rotate (e := e) (f := fun i => !hit p q (q - 2) i) (c := 2 * (a + c) - 1) (by omega)
      (fun i _ => hmove i) (by rw [segment_not]; exact hR)
  rw [show p = a + c + (a + c + (b + d)) from hp, segment_add, Nat.zero_add, h2a, h2b] at hR'
  have hAB : christoffel Y X (a + c + (b + d)) (a + b) =
      christoffel Y X (a + c) a * christoffel Y X (b + d) b := by
    rw [christoffel, segment_add, Nat.zero_add,
      (descend_split Y X (by omega) (by omega) hdetz').1,
      (descend_split Y X (by omega) (by omega) hdetz').2]
  have hS' : christoffel Y X (b + d) b * X⁻¹ * Y * X = 1 := by
    have hfirst : segment Y X e (a + c) (a + c) = christoffel Y X (a + c) a := by
      rw [← (descend_split Y X (la := a + c) (a := a) (lb := b + d) (b := b) (by omega) (by omega)
        hdetz').1]
      refine segment_congr fun i hi => ?_
      rw [Nat.zero_add, he, hD, hp, (descend_wider hdetz (by omega) (by omega)).2,
        ← (descend_mediant (by omega) (by omega) hdetz).2 i (by omega)]
      simp
      omega
    have htail : segment Y X e (a + c + (a + c)) (b + d) =
        christoffel Y X (b + d) b * X⁻¹ * Y := by
      have h : segment Y X e (a + c) (a + c + (b + d)) =
          christoffel Y X (a + c) a * segment Y X e (a + c + (a + c)) (b + d) := by
        rw [segment_add, hfirst]
      rw [h2b, hAB, mul_assoc (christoffel Y X (a + c) a), mul_assoc (christoffel Y X (a + c) a)] at h
      exact (mul_left_cancel h).symm
    have hseg : segment Y X e (a + c + (a + c)) (b + d) =
        segment X Y (hit p q (q - 2)) 1 (b + d) := by
      rw [← segment_not]
      refine segment_congr fun i hi => ?_
      have := hmove (1 + i)
      rw [Nat.mod_eq_of_lt (by omega)] at this
      rw [show a + c + (a + c) + i = 1 + i + (2 * (a + c) - 1) by omega, ← this, Bool.not_not]
    rw [show b + d + 1 - 1 = b + d by omega, ← hseg, htail] at hS
    exact hS
  rw [hAB] at hR'
  have h := htriv G Y X (by rw [hsub]; exact hS') (by rw [hsub]; rw [← mul_assoc] at hR' ⊢; exact hR')
  exact ⟨h.2, h.1⟩

/-- **Type IX** with `k = 11 n + 13`. -/
theorem killsBoth_nine {p q : ℕ} (n : ℕ) (hp : p = 22 * n ^ 2 + 53 * n + 32)
    (hq : p ∣ q + (22 * n + 25)) : KillsBoth p q (11 * n + 13) (22 * n + 27) true := by
  have hM := (substMatrix_sandwich [false, false, false, true, false, true]
    (a := 11) (b := 7) (c := 3) (d := 2) rfl n n).1
  have := killsBoth_of_moves (p := p) (q := q) _ hM (by omega) (by rw [hp]; ring) (by omega)
    (by rw [hp]; nlinarith) (by convert hq using 2; ring) fun G _ z x h1 h2 => ?_
  · convert this using 1 <;> first | ring1 | omega
  rw [subst_sandwich_true] at h1 h2
  simp only [subst, List.foldl, move, cond_true, cond_false] at h1 h2
  rw [h1] at h2
  set w := z * x ^ n with hw
  rw [show z = w * (x ^ n)⁻¹ by rw [hw, mul_inv_cancel_right]] at h2
  set u := w * w * w * w * x with hu
  have hx : x = (w * w * w * w)⁻¹ * u := by rw [hu]; group
  have e1 : u * u * w * w * w = 1 := by
    calc u * u * w * w * w = (u * u * w * w * w * x) * x⁻¹ := by group
      _ = x * x⁻¹ := by
          congr 1
          rw [hu]; simp only [mul_assoc] at h1 ⊢; exact h1
      _ = 1 := mul_inv_cancel x
  have e2 : x * (u * w * w * w * w) * (u * w * w * w * w) = 1 := by
    calc x * (u * w * w * w * w) * (u * w * w * w * w)
        = (x ^ n)⁻¹ * (x * (x ^ n * (u * w * w * w * x) * x⁻¹ * (w * (x ^ n)⁻¹)) *
            (x ^ n * (u * w * w * w * x) * x⁻¹ * (w * (x ^ n)⁻¹))) * x ^ n := by group
      _ = (x ^ n)⁻¹ * 1 * x ^ n := by
          congr 2
          rw [hu]; simp only [mul_assoc] at h2 ⊢; exact h2
      _ = 1 := by group
  have hu' : u = w⁻¹ := by
    calc u = (w * w * w) * ((w * w * w * w)⁻¹ * u * (u * w * w * w * w) * (u * w * w * w * w)) *
          (w * w * w * w)⁻¹ := by
            rw [show (w * w * w * w)⁻¹ * u * (u * w * w * w * w) * (u * w * w * w * w) =
              (w * w * w * w)⁻¹ * (u * u * w * w * w) * (w * u * w * w * w * w) by group, e1]
            group
      _ = w⁻¹ := by rw [← hx, e2]; group
  rw [hu'] at e1 hx
  have hw1 : w = 1 := by rw [← e1]; group
  rw [hw1] at hx hw
  have hx1 : x = 1 := by simpa using hx
  rw [hx1, one_pow, mul_one] at hw
  exact ⟨hw.symm, hx1⟩

/-- **Type X** with `k = 11 n + 14`. -/
theorem killsBoth_ten {p q : ℕ} (n : ℕ) (hp : p = 22 * n ^ 2 + 57 * n + 37)
    (hq : p ∣ q + (22 * n + 27)) : KillsBoth p q (11 * n + 14) (22 * n + 29) true := by
  have hM := (substMatrix_sandwich [false, false, true, false, false, true]
    (a := 11) (b := 8) (c := 4) (d := 3) (by rfl) n n).1
  have := killsBoth_of_moves (p := p) (q := q) _ hM (by omega) (by rw [hp]; ring) (by omega)
    (by rw [hp]; nlinarith) (by convert hq using 2; ring) fun G _ z x h1 h2 => ?_
  · convert this using 1 <;> first | ring1 | omega
  rw [subst_sandwich_true] at h1 h2
  simp only [subst, List.foldl, move, cond_true, cond_false] at h1 h2
  rw [h1] at h2
  set w := z * x ^ n with hw
  rw [show z = w * (x ^ n)⁻¹ by rw [hw, mul_inv_cancel_right]] at h2
  set u := w * w * w * x with hu
  have hx : x = (w * w * w)⁻¹ * u := by rw [hu]; group
  have e1 : u * u * u * w * w = 1 := by
    calc u * u * u * w * w = (u * u * u * w * w * x) * x⁻¹ := by group
      _ = x * x⁻¹ := by
          congr 1
          rw [hu]; simp only [mul_assoc] at h1 ⊢; exact h1
      _ = 1 := mul_inv_cancel x
  have e2 : x * (u * u * w * w * w) * (u * u * w * w * w) = 1 := by
    calc x * (u * u * w * w * w) * (u * u * w * w * w)
        = (x ^ n)⁻¹ * (x * (x ^ n * (u * u * w * w * x) * x⁻¹ * (w * (x ^ n)⁻¹)) *
            (x ^ n * (u * u * w * w * x) * x⁻¹ * (w * (x ^ n)⁻¹))) * x ^ n := by group
      _ = (x ^ n)⁻¹ * 1 * x ^ n := by
          congr 2
          rw [hu]; simp only [mul_assoc] at h2 ⊢; exact h2
      _ = 1 := by group
  have hw' : u * u = w⁻¹ := by
    rw [hx, show (w * w * w)⁻¹ * u * (u * u * w * w * w) * (u * u * w * w * w) =
      (w * w * w)⁻¹ * (u * u * u * w * w) * (w * u * u * w * w * w) by group, e1] at e2
    calc u * u = (w * w) * ((w * w * w)⁻¹ * 1 * (w * u * u * w * w * w)) * (w * w * w)⁻¹ := by group
      _ = w⁻¹ := by rw [e2]; group
  have hu1 : u = 1 := by
    rw [show w = (u * u)⁻¹ by rw [hw', inv_inv]] at e1
    calc u = (u * u * u * (u * u)⁻¹ * (u * u)⁻¹)⁻¹ := by group
      _ = 1 := by rw [e1, inv_one]
  have hw1 : w = 1 := by
    rw [hu1, one_mul] at hw'
    exact inv_eq_one.1 hw'.symm
  rw [hu1] at hx
  rw [hw1] at hx hw
  have hx1 : x = 1 := by simpa using hx
  rw [hx1, one_pow, mul_one] at hw
  exact ⟨hw.symm, hx1⟩

/-- A power relation on one element with exponents differing by one. -/
theorem eq_one_of_zpow_eq {w : G} {i j : ℤ} (h : w ^ i = w ^ j) (hij : j = i + 1) : w = 1 := by
  subst hij
  rw [zpow_add_one] at h
  exact (mul_eq_left.1 h.symm)

/-- **Type XI** with `k = -(11 n + 20)`. -/
theorem killsBoth_eleven {p q : ℕ} (n : ℕ) (hp : p = 22 * n ^ 2 + 79 * n + 71)
    (hq : q = 22 * n + 41) : KillsBoth p q (11 * n + 20) (q - 2) true := by
  have hM := (substMatrix_sandwich [true, false, false, true, false, false]
    (a := 3) (b := 8) (c := 4) (d := 11) (by rfl) n (n + 1)).2
  have := killsBoth_of_moves_neg (p := p) (q := q) _ hM (by omega) (by omega)
    (by rw [hp]; ring) (by omega) (by rw [hp, hq]; nlinarith)
    (by rw [hp, hq]; ring) fun G _ z x h1 h2 => ?_
  · convert this using 1; ring_nf
  rw [subst_sandwich_false] at h1 h2
  simp only [subst, List.foldl, move, cond_true, cond_false] at h1 h2
  set y := z ^ n * x with hy
  rw [show x = (z ^ n)⁻¹ * y by rw [hy, inv_mul_cancel_left]] at h1 h2
  set w := z * y with hw
  set V := w * w * w * y * (w * w * w * y) * (w * w * y) with hV
  have e1 : V = y⁻¹ * z⁻¹ * y := by
    calc V = V * ((z ^ n)⁻¹ * y)⁻¹ * z * ((z ^ n)⁻¹ * y) * (y⁻¹ * z⁻¹ * y) := by group
      _ = 1 * (y⁻¹ * z⁻¹ * y) := by
          congr 1
          rw [hV]; simp only [mul_assoc] at h1 ⊢; exact h1
      _ = _ := one_mul _
  have e2 : (w * w * w * y * V ^ (n + 1) * ((z ^ n)⁻¹ * y)⁻¹ * z) *
      ((w * w * w * y * V ^ (n + 1)) * V * ((z ^ n)⁻¹ * y)⁻¹ * z) = 1 := by
    rw [hV]; simp only [mul_assoc] at h2 ⊢; exact h2
  have hpow : V ^ (n + 1) = y⁻¹ * (z ^ (n + 1))⁻¹ * y := by
    rw [e1, ← inv_pow]
    simpa using conj_pow (i := n + 1) (a := y⁻¹) (b := z⁻¹)
  rw [hpow, e1] at e2
  have hz : z = w ^ (6 : ℤ) := by
    calc z = (w * w * w * y * (y⁻¹ * (z ^ (n + 1))⁻¹ * y) * ((z ^ n)⁻¹ * y)⁻¹ * z *
          (w * w * w * y * (y⁻¹ * (z ^ (n + 1))⁻¹ * y) * (y⁻¹ * z⁻¹ * y) * ((z ^ n)⁻¹ * y)⁻¹ * z))⁻¹
          * w ^ (6 : ℤ) := by group
      _ = _ := by rw [e2, inv_one, one_mul]
  have hy' : y = w ^ (-5 : ℤ) := by
    calc y = z⁻¹ * w := by rw [hw, inv_mul_cancel_left]
      _ = _ := by rw [hz]; group
  have hw1 : w = 1 := by
    rw [hV, hz, hy'] at e1
    refine eq_one_of_zpow_eq (i := -7) (j := -6) ?_ rfl
    calc w ^ (-7 : ℤ) = w * w * w * w ^ (-5 : ℤ) * (w * w * w * w ^ (-5 : ℤ)) *
          (w * w * w ^ (-5 : ℤ)) := by group
      _ = _ := e1
      _ = w ^ (-6 : ℤ) := by group
  rw [hw1, one_zpow] at hz hy'
  rw [hz, one_pow, one_mul, hy'] at hy
  exact ⟨hz, hy.symm⟩

/-- **Type XII** with `k = -(11 n + 19)`. -/
theorem killsBoth_twelve {p q : ℕ} (n : ℕ) (hp : p = 22 * n ^ 2 + 75 * n + 64)
    (hq : q = 22 * n + 39) : KillsBoth p q (11 * n + 19) (q - 2) true := by
  have hM := (substMatrix_sandwich [true, false, true, false, false, false]
    (a := 2) (b := 7) (c := 3) (d := 11) (by rfl) n (n + 1)).2
  have := killsBoth_of_moves_neg (p := p) (q := q) _ hM (by omega) (by omega)
    (by rw [hp]; ring) (by omega) (by rw [hp, hq]; nlinarith)
    (by rw [hp, hq]; ring) fun G _ z x h1 h2 => ?_
  · convert this using 1; ring_nf
  rw [subst_sandwich_false] at h1 h2
  simp only [subst, List.foldl, move, cond_true, cond_false] at h1 h2
  set y := z ^ n * x with hy
  rw [show x = (z ^ n)⁻¹ * y by rw [hy, inv_mul_cancel_left]] at h1 h2
  set w := z * y with hw
  set V := w * w * y * (w * w * y * (w * w * y * (w * y))) with hV
  have e1 : V = y⁻¹ * z⁻¹ * y := by
    calc V = V * ((z ^ n)⁻¹ * y)⁻¹ * z * ((z ^ n)⁻¹ * y) * (y⁻¹ * z⁻¹ * y) := by group
      _ = 1 * (y⁻¹ * z⁻¹ * y) := by
          congr 1
          rw [hV]; simp only [mul_assoc] at h1 ⊢; exact h1
      _ = _ := one_mul _
  have e2 : (w * w * y * V ^ (n + 1) * ((z ^ n)⁻¹ * y)⁻¹ * z) *
      ((w * w * y * V ^ (n + 1)) * V * ((z ^ n)⁻¹ * y)⁻¹ * z) = 1 := by
    rw [hV]; simp only [mul_assoc] at h2 ⊢; exact h2
  have hpow : V ^ (n + 1) = y⁻¹ * (z ^ (n + 1))⁻¹ * y := by
    rw [e1, ← inv_pow]
    simpa using conj_pow (i := n + 1) (a := y⁻¹) (b := z⁻¹)
  rw [hpow, e1] at e2
  have hz : z = w ^ (4 : ℤ) := by
    calc z = (w * w * y * (y⁻¹ * (z ^ (n + 1))⁻¹ * y) * ((z ^ n)⁻¹ * y)⁻¹ * z *
          (w * w * y * (y⁻¹ * (z ^ (n + 1))⁻¹ * y) * (y⁻¹ * z⁻¹ * y) * ((z ^ n)⁻¹ * y)⁻¹ * z))⁻¹
          * w ^ (4 : ℤ) := by group
      _ = _ := by rw [e2, inv_one, one_mul]
  have hy' : y = w ^ (-3 : ℤ) := by
    calc y = z⁻¹ * w := by rw [hw, inv_mul_cancel_left]
      _ = _ := by rw [hz]; group
  have hw1 : w = 1 := by
    rw [hV, hz, hy'] at e1
    refine eq_one_of_zpow_eq (i := -5) (j := -4) ?_ rfl
    calc w ^ (-5 : ℤ) = w * w * w ^ (-3 : ℤ) * (w * w * w ^ (-3 : ℤ) * (w * w * w ^ (-3 : ℤ) *
          (w * w ^ (-3 : ℤ)))) := by group
      _ = _ := e1
      _ = w ^ (-4 : ℤ) := by group
  rw [hw1, one_zpow] at hz hy'
  rw [hz, one_pow, one_mul, hy'] at hy
  exact ⟨hz, hy.symm⟩

end FarFloer.BergeWords
