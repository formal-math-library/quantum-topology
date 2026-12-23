import Canon.Lemmas.Braid.GridPosition

/-!
# The rectilinear closed braid of a word: rows and columns

The abscissas `col w NP a u` of the vertical parts and the ordinates `row w NP a u` of the
horizontal parts of the rectilinear closed braid of a word are powers of `2` up to sign.
Distinct parts have distinct values, and a number that is close enough to one of these values is
closer to it than to any other.

## Main results

* `Braid.GridPosition.col_inj`, `Braid.GridPosition.row_inj`: distinct vertical parts have
  distinct abscissas and distinct horizontal parts have distinct ordinates.
* `Braid.GridPosition.abs_sub_col_lt`, `Braid.GridPosition.abs_sub_col_lt_of_left`: a number
  between an abscissa and `5 / 4` of it is closer to it than to any other abscissa.
* `Braid.GridPosition.abs_sub_row_lt_of_inward`, `Braid.GridPosition.abs_sub_row_lt_of_outward`:
  a number in the range of the ordinates of the jog of a step is closer to the ordinate of the
  jog than to any other ordinate.
-/

namespace Braid

namespace GridPosition

/-! ### Powers of two and nearest values -/

/-- Powers of `2` with different integer exponents are different. -/
private theorem two_zpow_inj {e e' : ℤ} (h : (2 : ℝ) ^ e = (2 : ℝ) ^ e') : e = e' :=
  zpow_right_injective₀ (by norm_num) (by norm_num) h

/-- A power of `2` whose exponent is smaller by at least `2` is at most a quarter. -/
private theorem two_zpow_le_quarter {e e' : ℤ} (h : e' + 2 ≤ e) :
    (2 : ℝ) ^ e' ≤ (2 : ℝ) ^ e / 4 := by
  have h1 : (2 : ℝ) ^ e' ≤ (2 : ℝ) ^ (e - 2) := two_zpow_le (by omega)
  have h2 : (2 : ℝ) ^ (e - 2 + 2) = (2 : ℝ) ^ (e - 2) * (2 : ℝ) ^ (2 : ℤ) :=
    zpow_add₀ (by norm_num) _ _
  rw [sub_add_cancel] at h2
  have h3 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  rw [h3] at h2
  linarith

/-- A power of `2` whose exponent is larger than `e + d` is at least twice `2 ^ d * 2 ^ e`. -/
private theorem two_mul_zpow_mul_le {e d e' : ℤ} (h : e + d + 1 ≤ e') :
    2 * (2 : ℝ) ^ d * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ e' := by
  have h1 : (2 : ℝ) ^ (e + d + 1) ≤ (2 : ℝ) ^ e' := two_zpow_le h
  have h2 : (2 : ℝ) ^ (e + d + 1) = (2 : ℝ) ^ e * (2 : ℝ) ^ d * 2 := by
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one]
  linarith

/-- A number between `c > 0` and `5 / 4 * c` is closer to `c` than to any number that is at most
`c / 2` or at least `2 * c`. -/
private theorem abs_sub_lt_of_le_half_or_le {c c' X : ℝ} (hc : 0 < c) (h1 : c ≤ X)
    (h2 : X ≤ 5 / 4 * c) (h : c' ≤ c / 2 ∨ 2 * c ≤ c') : |X - c| < |X - c'| := by
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  rcases h with h | h
  · rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith)]
    linarith

/-- A number between `3 / 4 * y` and `Q * y`, for `y > 0` and `Q ≥ 1`, is closer to `y` than to
any number that is at most `y / 4` or at least `2 * Q * y`. -/
private theorem abs_sub_lt_of_le_quarter_or_le {y y' Y Q : ℝ} (hy : 0 < y) (hQ : 1 ≤ Q)
    (h1 : 3 / 4 * y ≤ Y) (h2 : Y ≤ Q * y) (h : y' ≤ y / 4 ∨ 2 * Q * y ≤ y') :
    |Y - y| < |Y - y'| := by
  have hQy : y ≤ Q * y := le_mul_of_one_le_left hy.le hQ
  rcases h with h | h
  · rw [abs_of_pos (show 0 < Y - y' by linarith), abs_lt]
    constructor <;> linarith
  · rw [abs_of_nonpos (show Y - y' ≤ 0 by linarith), abs_lt]
    constructor <;> linarith

/-- An integer is determined by its product with `N` plus a remainder between `0` and `N`. -/
private theorem eq_of_mul_add_eq {N u u' q q' : ℤ} (hq : 0 ≤ q) (hqN : q < N) (hq' : 0 ≤ q')
    (hq'N : q' < N) (h : u * N + q = u' * N + q') : u = u' := by
  have hN : 0 ≤ N := le_trans hq hqN.le
  rcases lt_trichotomy u u' with hlt | heq | hgt
  · exfalso
    have h3 : (u + 1) * N ≤ u' * N := mul_le_mul_of_nonneg_right (by omega) hN
    linarith
  · exact heq
  · exfalso
    have h3 : (u' + 1) * N ≤ u * N := mul_le_mul_of_nonneg_right (by omega) hN
    linarith

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {NP : ℕ}

/-! ### The exponents -/

/-- Two strands in the same slot of an epoch are equal. -/
private theorem eq_of_slotAt_eq (k : ℕ) {a a' : Fin n}
    (h : ((slotAt w k a : ℕ) : ℤ) = ((slotAt w k a' : ℕ) : ℤ)) : a = a' :=
  (slotAt w k).injective (Fin.ext (by exact_mod_cast h))

/-- The slot of a strand, as an integer, lies between `0` and `n`. -/
private theorem slotAt_mem (k : ℕ) (a : Fin n) :
    (0 : ℤ) ≤ ((slotAt w k a : ℕ) : ℤ) ∧ ((slotAt w k a : ℕ) : ℤ) < n :=
  ⟨Int.natCast_nonneg _, by exact_mod_cast (slotAt w k a).isLt⟩

/-- The exponent of the scale of an epoch between `NP` and the length of the word. -/
private theorem epochExp_of_ge {NP Nw k : ℕ} (hk : NP ≤ k) (hk' : k ≤ Nw) :
    epochExp n NP Nw k = 4 * ((NP : ℤ) * n) - 2 * ((k : ℤ) * n) := by
  unfold epochExp
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · rw [if_pos le_rfl]
    ring
  · rw [if_neg (by omega), if_pos hk']
    ring

/-- The exponent of the scale of the last epoch. -/
private theorem epochExp_length_add_one {NP Nw : ℕ} (h : NP ≤ Nw) :
    epochExp n NP Nw (Nw + 1) = 4 * ((NP : ℤ) * n) - 2 * ((Nw : ℤ) * n) - 2 * n + 1 := by
  unfold epochExp
  rw [if_neg (by omega), if_neg (by omega)]
  push_cast
  ring

/-- The exponent of the abscissa of a vertical part before the top side. -/
private theorem colExp_of_le {u : ℕ} (hu : u ≤ NP) (a : Fin n) :
    colExp w NP a u = -(2 * ((u : ℤ) * n) + 2 * ((slotAt w u a : ℕ) : ℤ)) := by
  unfold colExp levExp
  rw [if_pos hu, epochExp_eq_of_le hu]

/-- The exponent of the abscissa of the left side. -/
private theorem colExp_left (a : Fin n) :
    colExp w NP a (NP + 1) = -(2 * ((NP : ℤ) * n) + 2 * ((slotAt w NP a : ℕ) : ℤ)) := by
  unfold colExp levExp
  rw [if_neg (by omega), if_pos rfl, epochExp_eq_of_le le_rfl]

/-- The exponent of the abscissa of a vertical part after the bottom side. -/
private theorem colExp_of_ge (hNP : NP ≤ w.length) {k : ℕ} (hk : NP ≤ k) (hk' : k ≤ w.length)
    (a : Fin n) :
    colExp w NP a (k + 2) = 2 * ((k : ℤ) * n) - 2 * ((w.length : ℤ) * n) - 2 * n + 1 -
      2 * ((slotAt w k a : ℕ) : ℤ) := by
  unfold colExp levExp
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, epochExp_length_add_one hNP,
    epochExp_of_ge hk hk']
  ring

/-- An abscissa other than that of the left side is a power of `2`. -/
private theorem col_of_ne {u : ℕ} (hu : u ≠ NP + 1) (a : Fin n) :
    col w NP a u = (2 : ℝ) ^ colExp w NP a u := by
  unfold col
  rw [if_neg hu, one_mul]

/-- The abscissa of the left side is the negative of a power of `2`. -/
private theorem col_left (a : Fin n) :
    col w NP a (NP + 1) = -(2 : ℝ) ^ colExp w NP a (NP + 1) := by
  unfold col
  rw [if_pos rfl, neg_one_mul]

/-- The ordinate of a horizontal part up to the top side is a power of `2`. -/
private theorem row_of_le {u : ℕ} (hu : u ≤ NP) (a : Fin n) :
    row w NP a u = (2 : ℝ) ^ rowExpOf w NP a u := by
  unfold row
  rw [if_pos hu, one_mul]

/-- The ordinate of a horizontal part from the bottom side on is the negative of a power of
`2`. -/
private theorem row_of_gt {u : ℕ} (hu : NP < u) (a : Fin n) :
    row w NP a u = -(2 : ℝ) ^ rowExpOf w NP a u := by
  unfold row
  rw [if_neg (by omega), neg_one_mul]

/-- The exponent of the ordinate of the jog of an inward step. -/
private theorem rowExpOf_of_lt {u : ℕ} (hu : u < NP) (a : Fin n) :
    rowExpOf w NP a u = 8 * (n : ℤ) * (jogIdx w NP u a : ℤ) -
      (8 * (n : ℤ) * ((NP : ℤ) * n) + 2 * ((NP : ℤ) * n) + 8 * n) := by
  unfold rowExpOf rowExp
  rw [if_pos hu, if_pos hu]

/-- The exponent of the ordinate of the top side. -/
private theorem rowExpOf_top (a : Fin n) :
    rowExpOf w NP a NP = -(2 * ((NP : ℤ) * n) + 2 * ((slotAt w NP a : ℕ) : ℤ)) := by
  unfold rowExpOf levExp
  rw [if_neg (lt_irrefl _), if_pos rfl, epochExp_eq_of_le le_rfl]

/-- The exponent of the ordinate of the bottom side. -/
private theorem rowExpOf_bottom (a : Fin n) :
    rowExpOf w NP a (NP + 1) = epochExp n NP w.length (w.length + 1) -
      (2 * ((NP : ℤ) * n) + 2 * ((slotAt w NP a : ℕ) : ℤ)) := by
  unfold rowExpOf levExp
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, epochExp_eq_of_le le_rfl]

/-- The exponent of the ordinate of the jog of an outward step. -/
private theorem rowExpOf_of_ge {k : ℕ} (hk : NP ≤ k) (a : Fin n) :
    rowExpOf w NP a (k + 2) = epochExp n NP w.length (w.length + 1) -
      (2 * ((NP : ℤ) * n) + 8 * n) - 8 * (n : ℤ) * (jogIdx w NP k a : ℤ) := by
  unfold rowExpOf rowExp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel,
    if_neg (by omega)]
  ring

/-- The number of the jog of an inward step determines the step and the strand. -/
private theorem jogIdx_inj_of_lt {k k' : ℕ} (hk : k < NP) (hk' : k' < NP) {a a' : Fin n}
    (h : jogIdx w NP k a = jogIdx w NP k' a') : k = k' ∧ a = a' := by
  unfold jogIdx at h
  rw [if_pos hk, if_pos hk'] at h
  have h1 := (slotAt w (k + 1) a).isLt
  have h2 := (slotAt w (k' + 1) a').isLt
  have hkk : k = k' := by
    have hZ : (k : ℤ) * n + ((n - 1 - (slotAt w (k + 1) a : ℕ) : ℕ) : ℤ) =
        (k' : ℤ) * n + ((n - 1 - (slotAt w (k' + 1) a' : ℕ) : ℕ) : ℤ) := by exact_mod_cast h
    have h3 := eq_of_mul_add_eq (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _)
      (by omega) hZ
    exact_mod_cast h3
  subst hkk
  refine ⟨rfl, (slotAt w (k + 1)).injective (Fin.ext ?_)⟩
  omega

/-- The number of the jog of an outward step determines the step and the strand. -/
private theorem jogIdx_inj_of_ge {k k' : ℕ} (hk : NP ≤ k) (hk' : NP ≤ k') {a a' : Fin n}
    (h : jogIdx w NP k a = jogIdx w NP k' a') : k = k' ∧ a = a' := by
  unfold jogIdx at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  have h1 := (slotAt w (k + 1) a).isLt
  have h2 := (slotAt w (k' + 1) a').isLt
  have hkk : k = k' := by
    have hZ : ((k - NP : ℕ) : ℤ) * n + ((slotAt w (k + 1) a : ℕ) : ℤ) =
        ((k' - NP : ℕ) : ℤ) * n + ((slotAt w (k' + 1) a' : ℕ) : ℤ) := by exact_mod_cast h
    have h3 := eq_of_mul_add_eq (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _)
      (by omega) hZ
    omega
  subst hkk
  refine ⟨rfl, (slotAt w (k + 1)).injective (Fin.ext ?_)⟩
  omega

/-! ### Distinct parts have distinct values -/

/-- Distinct vertical parts have distinct abscissas. -/
theorem col_inj (hNP : NP ≤ w.length) {a a' : Fin n} {u u' : ℕ} (hu : u < w.length + 3)
    (hu' : u' < w.length + 3) (h : col w NP a u = col w NP a' u') : a = a' ∧ u = u' := by
  have hpos : ∀ (b : Fin n) (v : ℕ), (0 : ℝ) < (2 : ℝ) ^ colExp w NP b v := fun b v => by
    positivity
  by_cases h1 : u = NP + 1
  · subst h1
    by_cases h2 : u' = NP + 1
    · subst h2
      rw [col_left, col_left, neg_inj] at h
      have he := two_zpow_inj h
      rw [colExp_left, colExp_left] at he
      exact ⟨eq_of_slotAt_eq w NP (by omega), rfl⟩
    · rw [col_left, col_of_ne w h2] at h
      have := hpos a (NP + 1)
      have := hpos a' u'
      linarith
  · by_cases h2 : u' = NP + 1
    · subst h2
      rw [col_left, col_of_ne w h1] at h
      have := hpos a u
      have := hpos a' (NP + 1)
      linarith
    · rw [col_of_ne w h1, col_of_ne w h2] at h
      have he := two_zpow_inj h
      have hq := slotAt_mem w
      rcases Nat.lt_or_ge NP u with hlt | hle
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
        rw [colExp_of_ge w hNP (by omega) (by omega)] at he
        rcases Nat.lt_or_ge NP u' with hlt' | hle'
        · obtain ⟨k', rfl⟩ : ∃ k', u' = k' + 2 := ⟨u' - 2, by omega⟩
          rw [colExp_of_ge w hNP (by omega) (by omega)] at he
          have hkk : (k : ℤ) = k' :=
            eq_of_mul_add_eq (hq k' a').1 (hq k' a').2 (hq k a).1 (hq k a).2 (by linarith)
          have hkk' : k = k' := by exact_mod_cast hkk
          subst hkk'
          exact ⟨eq_of_slotAt_eq w k (by linarith), rfl⟩
        · rw [colExp_of_le w hle'] at he
          omega
      · rw [colExp_of_le w hle] at he
        rcases Nat.lt_or_ge NP u' with hlt' | hle'
        · obtain ⟨k', rfl⟩ : ∃ k', u' = k' + 2 := ⟨u' - 2, by omega⟩
          rw [colExp_of_ge w hNP (by omega) (by omega)] at he
          omega
        · rw [colExp_of_le w hle'] at he
          have huu : (u : ℤ) = u' :=
            eq_of_mul_add_eq (hq u a).1 (hq u a).2 (hq u' a').1 (hq u' a').2 (by linarith)
          have huu' : u = u' := by exact_mod_cast huu
          subst huu'
          exact ⟨eq_of_slotAt_eq w u (by linarith), rfl⟩

/-- Distinct horizontal parts have distinct ordinates. -/
theorem row_inj (hNP : NP ≤ w.length) {a a' : Fin n} {u u' : ℕ} (hu : u < w.length + 3)
    (hu' : u' < w.length + 3) (h : row w NP a u = row w NP a' u') : a = a' ∧ u = u' := by
  have hn : (0 : ℤ) < n := by exact_mod_cast a.pos
  have hpos : ∀ (b : Fin n) (v : ℕ), (0 : ℝ) < (2 : ℝ) ^ rowExpOf w NP b v := fun b v => by
    positivity
  have hq := slotAt_mem w
  rcases Nat.lt_or_ge NP u with hlt | hle
  · rcases Nat.lt_or_ge NP u' with hlt' | hle'
    · rw [row_of_gt w hlt, row_of_gt w hlt', neg_inj] at h
      have he := two_zpow_inj h
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with h1 | h1
      · obtain rfl : u = NP + 1 := h1.symm
        rw [rowExpOf_bottom] at he
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt') with h2 | h2
        · obtain rfl : u' = NP + 1 := h2.symm
          rw [rowExpOf_bottom] at he
          exact ⟨eq_of_slotAt_eq w NP (by omega), rfl⟩
        · obtain ⟨k', rfl⟩ : ∃ k', u' = k' + 2 := ⟨u' - 2, by omega⟩
          rw [rowExpOf_of_ge w (by omega)] at he
          have h3 : (0 : ℤ) ≤ (n : ℤ) * (jogIdx w NP k' a' : ℤ) :=
            mul_nonneg hn.le (Int.natCast_nonneg _)
          have := (hq NP a).2
          linarith
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
        rw [rowExpOf_of_ge w (by omega)] at he
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt') with h2 | h2
        · obtain rfl : u' = NP + 1 := h2.symm
          rw [rowExpOf_bottom] at he
          have h3 : (0 : ℤ) ≤ (n : ℤ) * (jogIdx w NP k a : ℤ) :=
            mul_nonneg hn.le (Int.natCast_nonneg _)
          have := (hq NP a').2
          linarith
        · obtain ⟨k', rfl⟩ : ∃ k', u' = k' + 2 := ⟨u' - 2, by omega⟩
          rw [rowExpOf_of_ge w (by omega)] at he
          have h3 : (n : ℤ) * (jogIdx w NP k a : ℤ) = (n : ℤ) * (jogIdx w NP k' a' : ℤ) := by
            linarith
          have h4 : jogIdx w NP k a = jogIdx w NP k' a' := by
            exact_mod_cast mul_left_cancel₀ hn.ne' h3
          obtain ⟨rfl, rfl⟩ := jogIdx_inj_of_ge w (by omega) (by omega) h4
          exact ⟨rfl, rfl⟩
    · rw [row_of_gt w hlt, row_of_le w hle'] at h
      have := hpos a u
      have := hpos a' u'
      linarith
  · rcases Nat.lt_or_ge NP u' with hlt' | hle'
    · rw [row_of_le w hle, row_of_gt w hlt'] at h
      have := hpos a u
      have := hpos a' u'
      linarith
    · rw [row_of_le w hle, row_of_le w hle'] at h
      have he := two_zpow_inj h
      have hbound : ∀ (b : Fin n) (v : ℕ), v < NP →
          (n : ℤ) * (jogIdx w NP v b : ℤ) ≤ (n : ℤ) * ((NP : ℤ) * n - 1) := fun b v hv => by
        have h3 := jogIdx_upper_P w hv b
        have h4 : ((v : ℤ) + 1) * n ≤ (NP : ℤ) * n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hn.le
        exact mul_le_mul_of_nonneg_left (by linarith) hn.le
      rcases Nat.eq_or_lt_of_le hle with h1 | h1
      · subst h1
        rw [rowExpOf_top] at he
        rcases Nat.eq_or_lt_of_le hle' with h2 | h2
        · subst h2
          rw [rowExpOf_top] at he
          exact ⟨eq_of_slotAt_eq w u' (by omega), rfl⟩
        · rw [rowExpOf_of_lt w h2] at he
          have := hbound a' u' h2
          have := (hq u a).2
          linarith
      · rw [rowExpOf_of_lt w h1] at he
        rcases Nat.eq_or_lt_of_le hle' with h2 | h2
        · subst h2
          rw [rowExpOf_top] at he
          have := hbound a u h1
          have := (hq u' a').2
          linarith
        · rw [rowExpOf_of_lt w h2] at he
          have h3 : (n : ℤ) * (jogIdx w NP u a : ℤ) = (n : ℤ) * (jogIdx w NP u' a' : ℤ) := by
            linarith
          have h4 : jogIdx w NP u a = jogIdx w NP u' a' := by
            exact_mod_cast mul_left_cancel₀ hn.ne' h3
          obtain ⟨rfl, rfl⟩ := jogIdx_inj_of_lt w h1 h2 h4
          exact ⟨rfl, rfl⟩

/-! ### Nearest abscissas and ordinates -/

set_option linter.unusedVariables false in
/-- A number between a positive abscissa and `5 / 4` of it is closer to it than to any other
abscissa. -/
theorem abs_sub_col_lt (hNP : NP ≤ w.length) {a : Fin n} {u : ℕ} (hu : u < w.length + 3)
    (hne : u ≠ NP + 1) {X : ℝ} (h1 : col w NP a u ≤ X) (h2 : X ≤ 5 / 4 * col w NP a u)
    {a' : Fin n} {u' : ℕ} (hu' : u' < w.length + 3) (hcol : col w NP a' u' ≠ col w NP a u) :
    |X - col w NP a u| < |X - col w NP a' u'| := by
  rw [col_of_ne w hne] at h1 h2 hcol ⊢
  have hpos : (0 : ℝ) < (2 : ℝ) ^ colExp w NP a u := by positivity
  have hpos' : (0 : ℝ) < (2 : ℝ) ^ colExp w NP a' u' := by positivity
  apply abs_sub_lt_of_le_half_or_le hpos h1 h2
  by_cases h3 : u' = NP + 1
  · subst h3
    left
    rw [col_left]
    linarith
  · rw [col_of_ne w h3] at hcol ⊢
    rcases lt_trichotomy (colExp w NP a' u') (colExp w NP a u) with h4 | h4 | h4
    · exact Or.inl (two_zpow_le_half h4)
    · exact absurd (by rw [h4]) hcol
    · right
      have := two_zpow_le_half h4
      linarith

set_option linter.unusedVariables false in
/-- A number between `5 / 4` of the negative abscissa of a left side and this abscissa is closer
to it than to any other abscissa. -/
theorem abs_sub_col_lt_of_left (hNP : NP ≤ w.length) {a : Fin n} {X : ℝ}
    (h1 : 5 / 4 * col w NP a (NP + 1) ≤ X) (h2 : X ≤ col w NP a (NP + 1))
    {a' : Fin n} {u' : ℕ} (hu' : u' < w.length + 3)
    (hcol : col w NP a' u' ≠ col w NP a (NP + 1)) :
    |X - col w NP a (NP + 1)| < |X - col w NP a' u'| := by
  rw [col_left] at h1 h2 hcol ⊢
  have hpos : (0 : ℝ) < (2 : ℝ) ^ colExp w NP a (NP + 1) := by positivity
  have hpos' : (0 : ℝ) < (2 : ℝ) ^ colExp w NP a' u' := by positivity
  have key : |-X - (2 : ℝ) ^ colExp w NP a (NP + 1)| < |-X - -col w NP a' u'| := by
    apply abs_sub_lt_of_le_half_or_le hpos (by linarith) (by linarith)
    by_cases h3 : u' = NP + 1
    · subst h3
      rw [col_left, neg_neg]
      rw [col_left] at hcol
      rcases lt_trichotomy (colExp w NP a' (NP + 1)) (colExp w NP a (NP + 1)) with h4 | h4 | h4
      · exact Or.inl (two_zpow_le_half h4)
      · exact absurd (by rw [h4]) hcol
      · right
        have := two_zpow_le_half h4
        linarith
    · left
      rw [col_of_ne w h3]
      linarith
  have e1 : X - -(2 : ℝ) ^ colExp w NP a (NP + 1) =
      -(-X - (2 : ℝ) ^ colExp w NP a (NP + 1)) := by ring
  have e2 : X - col w NP a' u' = -(-X - -col w NP a' u') := by ring
  rw [e1, e2, abs_neg, abs_neg]
  exact key

set_option linter.unusedVariables false in
/-- A number between `3 / 4` of the ordinate of the jog of an inward step and the ordinate
times the ratio of the new and the old inverse levels is closer to this ordinate than to any
other. -/
theorem abs_sub_row_lt_of_inward (hNP : NP ≤ w.length) {a : Fin n} {k : ℕ} (hk : k < NP)
    {Y : ℝ} (h1 : 3 / 4 * row w NP a k ≤ Y)
    (h2 : Y ≤ (2 : ℝ) ^ (levExp w NP (k + 1) a - levExp w NP k a) * row w NP a k)
    {a' : Fin n} {u' : ℕ} (hu' : u' < w.length + 3) (hrow : row w NP a' u' ≠ row w NP a k) :
    |Y - row w NP a k| < |Y - row w NP a' u'| := by
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast a.pos
  have hd : 2 ≤ levExp w NP (k + 1) a - levExp w NP k a ∧
      levExp w NP (k + 1) a - levExp w NP k a ≤ 4 * (n : ℤ) - 2 := by
    have e1 := levExp_upper w NP (k + 1) a
    have e2 := levExp_lower w NP (k + 1) a
    have e3 := levExp_upper w NP k a
    have e4 := levExp_lower w NP k a
    rw [epochExp_succ_of_lt hk] at e1 e2
    omega
  generalize levExp w NP (k + 1) a - levExp w NP k a = d at h2 hd
  rw [row_of_le w hk.le] at h1 h2 hrow ⊢
  have hpos : (0 : ℝ) < (2 : ℝ) ^ rowExpOf w NP a k := by positivity
  have hpos' : (0 : ℝ) < (2 : ℝ) ^ rowExpOf w NP a' u' := by positivity
  have hQ : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
    have := two_zpow_le (show (0 : ℤ) ≤ d by omega)
    rwa [zpow_zero] at this
  apply abs_sub_lt_of_le_quarter_or_le hpos hQ h1 h2
  rcases Nat.lt_or_ge NP u' with hgt | hle
  · left
    rw [row_of_gt w hgt]
    linarith
  · rw [row_of_le w hle] at hrow ⊢
    have hne : rowExpOf w NP a' u' ≠ rowExpOf w NP a k := fun h => hrow (by rw [h])
    have hgap : rowExpOf w NP a' u' + 2 ≤ rowExpOf w NP a k ∨
        rowExpOf w NP a k + d + 1 ≤ rowExpOf w NP a' u' := by
      rw [rowExpOf_of_lt w hk] at hne ⊢
      rcases Nat.eq_or_lt_of_le hle with h3 | h3
      · subst h3
        right
        rw [rowExpOf_top]
        have h4 := jogIdx_upper_P w hk a
        have h5 : ((k : ℤ) + 1) * n ≤ (u' : ℤ) * n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by omega)
        have h6 : (n : ℤ) * (jogIdx w u' k a : ℤ) ≤ (n : ℤ) * ((u' : ℤ) * n - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by omega)
        have h7 := (slotAt_mem w u' a').2
        linarith
      · rw [rowExpOf_of_lt w h3] at hne ⊢
        rcases lt_trichotomy (jogIdx w NP u' a') (jogIdx w NP k a) with h4 | h4 | h4
        · left
          have h5 : (n : ℤ) * ((jogIdx w NP u' a' : ℤ) + 1) ≤ (n : ℤ) * (jogIdx w NP k a : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast h4) (by omega)
          linarith
        · exact absurd (by rw [h4]) hne
        · right
          have h5 : (n : ℤ) * ((jogIdx w NP k a : ℤ) + 1) ≤ (n : ℤ) * (jogIdx w NP u' a' : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast h4) (by omega)
          linarith
    rcases hgap with h | h
    · exact Or.inl (two_zpow_le_quarter h)
    · exact Or.inr (two_mul_zpow_mul_le h)

/-- A number between the (negative) ordinate of the jog of an outward step times the ratio of
the old and the new inverse levels and `3 / 4` of this ordinate is closer to this ordinate than
to any other. -/
theorem abs_sub_row_lt_of_outward (hNP : NP ≤ w.length) {a : Fin n} {k : ℕ} (hk : NP ≤ k)
    (hk' : k ≤ w.length) {Y : ℝ}
    (h1 : (2 : ℝ) ^ (levExp w NP k a - levExp w NP (k + 1) a) * row w NP a (k + 2) ≤ Y)
    (h2 : Y ≤ 3 / 4 * row w NP a (k + 2))
    {a' : Fin n} {u' : ℕ} (hu' : u' < w.length + 3)
    (hrow : row w NP a' u' ≠ row w NP a (k + 2)) :
    |Y - row w NP a (k + 2)| < |Y - row w NP a' u'| := by
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast a.pos
  have hd : 1 ≤ levExp w NP k a - levExp w NP (k + 1) a ∧
      levExp w NP k a - levExp w NP (k + 1) a ≤ 4 * (n : ℤ) - 2 := by
    have e1 := levExp_succ_lt w hNP hk hk' a a
    have e2 := levExp_lower w NP (k + 1) a
    have e3 := levExp_upper w NP k a
    have e4 := epochExp_succ_ge (n := n) hNP hk hk'
    omega
  generalize levExp w NP k a - levExp w NP (k + 1) a = d at h1 hd
  rw [row_of_gt w (show NP < k + 2 by omega)] at h1 h2 hrow ⊢
  have hpos : (0 : ℝ) < (2 : ℝ) ^ rowExpOf w NP a (k + 2) := by positivity
  have hpos' : (0 : ℝ) < (2 : ℝ) ^ rowExpOf w NP a' u' := by positivity
  have hQ : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
    have := two_zpow_le (show (0 : ℤ) ≤ d by omega)
    rwa [zpow_zero] at this
  have key : |-Y - (2 : ℝ) ^ rowExpOf w NP a (k + 2)| < |-Y - -row w NP a' u'| := by
    apply abs_sub_lt_of_le_quarter_or_le hpos hQ (by linarith) (by linarith)
    rcases Nat.lt_or_ge NP u' with hgt | hle
    · rw [row_of_gt w hgt, neg_neg]
      rw [row_of_gt w hgt] at hrow
      have hne : rowExpOf w NP a' u' ≠ rowExpOf w NP a (k + 2) := fun h => hrow (by rw [h])
      have hgap : rowExpOf w NP a' u' + 2 ≤ rowExpOf w NP a (k + 2) ∨
          rowExpOf w NP a (k + 2) + d + 1 ≤ rowExpOf w NP a' u' := by
        rw [rowExpOf_of_ge w hk] at hne ⊢
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h3 | h3
        · obtain rfl : u' = NP + 1 := h3.symm
          right
          rw [rowExpOf_bottom]
          have h4 : (0 : ℤ) ≤ (n : ℤ) * (jogIdx w NP k a : ℤ) :=
            mul_nonneg (by omega) (Int.natCast_nonneg _)
          have h5 := (slotAt_mem w NP a').2
          linarith
        · obtain ⟨k', rfl⟩ : ∃ k', u' = k' + 2 := ⟨u' - 2, by omega⟩
          rw [rowExpOf_of_ge w (show NP ≤ k' by omega)] at hne ⊢
          rcases lt_trichotomy (jogIdx w NP k' a') (jogIdx w NP k a) with h4 | h4 | h4
          · right
            have h5 : (n : ℤ) * ((jogIdx w NP k' a' : ℤ) + 1) ≤
                (n : ℤ) * (jogIdx w NP k a : ℤ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast h4) (by omega)
            linarith
          · exact absurd (by rw [h4]) hne
          · left
            have h5 : (n : ℤ) * ((jogIdx w NP k a : ℤ) + 1) ≤
                (n : ℤ) * (jogIdx w NP k' a' : ℤ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast h4) (by omega)
            linarith
      rcases hgap with h | h
      · exact Or.inl (two_zpow_le_quarter h)
      · exact Or.inr (two_mul_zpow_mul_le h)
    · left
      rw [row_of_le w hle]
      linarith
  have e1 : Y - -(2 : ℝ) ^ rowExpOf w NP a (k + 2) =
      -(-Y - (2 : ℝ) ^ rowExpOf w NP a (k + 2)) := by ring
  have e2 : Y - row w NP a' u' = -(-Y - -row w NP a' u') := by ring
  rw [e1, e2, abs_neg, abs_neg]
  exact key

end GridPosition

end Braid
