/-
Loops around an arc and one of its ends, a puncture.
-/
import Canon.Lemmas.FareySet.ArcOrbit
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Order.Monotone.Basic

/-!
# Loops closely wrapped around an arc and a puncture

Let `b` be a cusp over a puncture and `{b, u}` a lift of an arc with its other end over another
point.  The deck transformations that fix `b` are the powers of one element `g` that turns once
around `b`, and `{u, g u}` lifts the loop closely wrapped around the arc and the puncture: it
crosses none of its translates, and a simple pair is compatible with it exactly when it lifts the
arc, or is compatible with the arc and ends over no lift of the puncture.

* `FareySet.TurnsOnce g b u`; `exists_turnsOnce`, `TurnsOnce.conj`, `TurnsOnce.unique`.
* `FareySet.TurnsOnce.isSimplePair_loop`, `TurnsOnce.pairCompatible_loop_iff`.
* `FareySet.TurnsOnce.eq_or_sbtw_of_loop_eq`: the loop determines the arc, unless the puncture of
  another arc with this loop lies on the other side.
-/

open Set

namespace FareySet

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C]

/-- The element `g` turns once around the cusp `b`, counterclockwise seen from the cusp `u`: it
fixes `b`, the points `b`, `u`, `g u` follow each other, every element fixing `b` is a power of it
and every other cusp is one of the translates of `u` or lies between two neighbouring ones. -/
structure TurnsOnce (g : G) (b u : C) : Prop where
  /-- The element fixes the cusp. -/
  smul_eq : g • b = b
  /-- It moves `u` counterclockwise. -/
  sbtw : sbtw b u (g • u)
  /-- The elements fixing the cusp are its powers. -/
  eq_zpow : ∀ k : G, k • b = b → ∃ n : ℤ, k = g ^ n
  /-- The translates of `u` cut all cusps but `b` into intervals. -/
  exists_between : ∀ x, x ≠ b → ∃ n : ℤ,
    g ^ n • u = x ∨ SBtw.sbtw (g ^ n • u) x (g ^ (n + 1) • u)

variable {g : G} {b u : C}

/-- The fixed cusp differs from the other end. -/
theorem TurnsOnce.ne (h : TurnsOnce g b u) : b ≠ u := by
  intro e
  have := h.sbtw
  rw [e] at this
  exact sbtw_irrefl_left this

/-- Powers of the turn fix the cusp. -/
theorem TurnsOnce.zpow_smul (h : TurnsOnce g b u) (n : ℤ) : g ^ n • b = b := by
  have h1 : g ∈ MulAction.stabilizer G b := h.smul_eq
  exact Subgroup.zpow_mem _ h1 n

variable [IsFareyAction G C]

/-- An element fixing the least point of an order cut from the cyclic one is monotone. -/
theorem lt_iff_smul_lt_smul [LinearOrder C] (hbot : ∀ a : C, b ≤ a)
    (hL : ∀ a c d : C, SBtw.sbtw a c d ↔ (a < c ∧ c < d) ∨ (c < d ∧ d < a) ∨ (d < a ∧ a < c))
    {k : G} (hk : k • b = b) (x y : C) : x < y ↔ k • x < k • y := by
  have hbk : ∀ z, k • z = b ↔ z = b := fun z => by
    conv_lhs => rw [← hk]
    exact smul_left_cancel_iff k
  rcases eq_or_ne y b with rfl | hy
  · rw [hk]
    exact ⟨fun h => absurd (hbot x) (not_le.2 h), fun h => absurd (hbot _) (not_le.2 h)⟩
  rcases eq_or_ne x b with rfl | hx
  · rw [hk]
    exact ⟨fun _ => (hbot _).lt_of_ne fun e => hy ((hbk y).1 e.symm),
      fun _ => (hbot y).lt_of_ne (Ne.symm hy)⟩
  have h1 := sbtw_smul_iff k (a := b) (b := x) (c := y)
  rw [hk] at h1
  have := hbot x
  have := hbot y
  have := hbot (k • x)
  have := hbot (k • y)
  have := mt (hbk x).1 hx
  have := mt (hbk y).1 hy
  simp only [hL] at h1
  grind

/-- The translates of `u` increase. -/
theorem TurnsOnce.strictMono (h : TurnsOnce g b u) [LinearOrder C] (hbot : ∀ a : C, b ≤ a)
    (hL : ∀ a c d : C, SBtw.sbtw a c d ↔ (a < c ∧ c < d) ∨ (c < d ∧ d < a) ∨ (d < a ∧ a < c)) :
    StrictMono fun n : ℤ => g ^ n • u := by
  refine strictMono_int_of_lt_succ fun n => ?_
  rw [zpow_add_one, mul_smul, ← lt_iff_smul_lt_smul hbot hL (h.zpow_smul n)]
  have := h.sbtw
  have := hbot u
  have := hbot (g • u)
  simp only [hL] at *
  grind

/-- A pair apart from `b` which crosses no translate of `{b, u}` lies between two neighbouring
translates of `u`. -/
theorem TurnsOnce.exists_le (h : TurnsOnce g b u) [LinearOrder C] (hbot : ∀ a : C, b ≤ a)
    (hL : ∀ a c d : C, SBtw.sbtw a c d ↔ (a < c ∧ c < d) ∨ (c < d ∧ d < a) ∨ (d < a ∧ a < c))
    {x y : C} (hx : x ≠ b) (hy : y ≠ b)
    (hc : ∀ n : ℤ, ¬ Crosses s(x, y) s(b, g ^ n • u)) :
    ∃ n : ℤ, (g ^ n • u ≤ x ∧ x ≤ g ^ (n + 1) • u) ∧ (g ^ n • u ≤ y ∧ y ≤ g ^ (n + 1) • u) := by
  have hmono := h.strictMono hbot hL
  have key : ∀ {x y : C}, x ≠ b → y ≠ b → x ≤ y →
      (∀ n : ℤ, ¬ Crosses s(x, y) s(b, g ^ n • u)) →
      ∃ n : ℤ, (g ^ n • u ≤ x ∧ x ≤ g ^ (n + 1) • u) ∧ (g ^ n • u ≤ y ∧ y ≤ g ^ (n + 1) • u) := by
    intro x y hx hy hxy hc
    obtain ⟨n, hn⟩ := h.exists_between x hx
    have hn' : g ^ n • u ≤ x ∧ x < g ^ (n + 1) • u := by
      have := hmono (show n < n + 1 by omega)
      rcases hn with rfl | hn
      · exact ⟨le_rfl, this⟩
      · simp only [hL] at hn
        grind
    refine ⟨n, ⟨hn'.1, hn'.2.le⟩, hn'.1.trans hxy, le_of_not_gt fun hlt => hc (n + 1) ?_⟩
    rw [crosses_iff]
    have := hbot x
    have := hbot (g ^ (n + 1) • u)
    simp only [hL]
    grind
  rcases le_total x y with hxy | hxy
  · exact key hx hy hxy hc
  · obtain ⟨n, h1, h2⟩ := key hy hx hxy fun n => by rw [Sym2.eq_swap]; exact hc n
    exact ⟨n, h2, h1⟩

/-- A pair between two neighbouring translates of `u` does not cross the loop. -/
theorem TurnsOnce.not_crosses_loop_of_le (h : TurnsOnce g b u) [LinearOrder C]
    (hbot : ∀ a : C, b ≤ a)
    (hL : ∀ a c d : C, SBtw.sbtw a c d ↔ (a < c ∧ c < d) ∨ (c < d ∧ d < a) ∨ (d < a ∧ a < c))
    {x y : C} {n : ℤ} (hx : g ^ n • u ≤ x ∧ x ≤ g ^ (n + 1) • u)
    (hy : g ^ n • u ≤ y ∧ y ≤ g ^ (n + 1) • u) : ¬ Crosses s(u, g • u) s(x, y) := by
  have hmono := (h.strictMono hbot hL).monotone
  have h0 : g ^ (0 : ℤ) • u = u := by simp
  have h1 : g ^ (1 : ℤ) • u = g • u := by simp
  rw [crosses_iff]
  have := h.sbtw
  have := hbot u
  have := hbot (g • u)
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have := hmono (show n + 1 ≤ 0 by omega)
    simp only [h0, hL] at *
    grind
  · simp only [zero_add, h0, h1, hL] at *
    grind
  · have := hmono (show 1 ≤ n by omega)
    simp only [h1, hL] at *
    grind

/-- The turn moves every cusp but `b` counterclockwise. -/
theorem TurnsOnce.lt_smul (h : TurnsOnce g b u) [LinearOrder C] (hbot : ∀ a : C, b ≤ a)
    (hL : ∀ a c d : C, SBtw.sbtw a c d ↔ (a < c ∧ c < d) ∨ (c < d ∧ d < a) ∨ (d < a ∧ a < c))
    {z : C} (hz : z ≠ b) : z < g • z := by
  obtain ⟨n, hn⟩ := h.exists_between z hz
  have e : g • g ^ n • u = g ^ (n + 1) • u := by rw [← mul_smul, ← zpow_one_add, add_comm]
  have := h.strictMono hbot hL (show n < n + 1 by omega)
  rcases hn with rfl | hn
  · rw [e]
    exact this
  · have h4 : g ^ n • u < z ∧ z < g ^ (n + 1) • u := by
      simp only [hL] at hn
      grind
    have h5 := (lt_iff_smul_lt_smul hbot hL h.smul_eq _ _).1 h4.1
    rw [e] at h5
    exact h4.2.trans h5

/-- A translate of the loop lies between two neighbouring translates of `u`, and apart from
`b`. -/
theorem TurnsOnce.exists_le_loop (h : TurnsOnce g b u) (hab : PairCompatible G s(b, u) s(b, u))
    (horb : ∀ k : G, k • b ≠ u) [LinearOrder C] (hbot : ∀ a : C, b ≤ a)
    (hL : ∀ a c d : C, SBtw.sbtw a c d ↔ (a < c ∧ c < d) ∨ (c < d ∧ d < a) ∨ (d < a ∧ a < c))
    (k : G) : k • u ≠ b ∧ k • g • u ≠ b ∧
      ∃ n : ℤ, (g ^ n • u ≤ k • u ∧ k • u ≤ g ^ (n + 1) • u) ∧
        (g ^ n • u ≤ k • g • u ∧ k • g • u ≤ g ^ (n + 1) • u) := by
  have hne : ∀ j : G, j • u ≠ b := fun j e => horb j⁻¹ (by rw [← e, inv_smul_smul])
  refine ⟨hne k, by rw [← mul_smul]; exact hne _, ?_⟩
  have hmono := h.strictMono hbot hL
  by_cases hk : k • b = b
  · obtain ⟨m, rfl⟩ := h.eq_zpow k hk
    refine ⟨m, ⟨le_rfl, (hmono (show m < m + 1 by omega)).le⟩, ?_, ?_⟩ <;>
      rw [← mul_smul, ← zpow_add_one]
    exact (hmono (show m < m + 1 by omega)).le
  -- both ends lie in the interval of `k b`
  have hpair : ∀ j : G, j • b = k • b →
      ∃ n : ℤ, (g ^ n • u ≤ k • b ∧ k • b ≤ g ^ (n + 1) • u) ∧
        (g ^ n • u ≤ j • u ∧ j • u ≤ g ^ (n + 1) • u) := fun j hj =>
    h.exists_le hbot hL hk (hne j) fun n hc => by
      have h1 := ((pairCompatible_map_left j).2 ((pairCompatible_map_right (g ^ n)).2 hab)) 1
      simp only [Sym2.map_mk, hj, h.zpow_smul, one_smul] at h1
      exact h1 hc
  obtain ⟨n, hb1, hu1⟩ := hpair k rfl
  obtain ⟨n', hb2, hu2⟩ := hpair (k * g) (by rw [mul_smul, h.smul_eq])
  have hne' : ∀ m : ℤ, g ^ m • u ≠ k • b := fun m e =>
    horb ((g ^ m)⁻¹ * k) (by rw [mul_smul, ← e, inv_smul_smul])
  have hnn : n' = n := by
    have e1 := hne' n
    have e2 := hne' n'
    have e3 := hne' (n + 1)
    have e4 := hne' (n' + 1)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hmono.monotone (show n' + 1 ≤ n by omega)
      grind
    · have := hmono.monotone (show n + 1 ≤ n' by omega)
      grind
  subst hnn
  rw [mul_smul] at hu2
  exact ⟨n', hu1, hu2⟩

/-- The loop crosses none of its translates. -/
theorem TurnsOnce.isSimplePair_loop (h : TurnsOnce g b u)
    (hab : PairCompatible G s(b, u) s(b, u)) (horb : ∀ k : G, k • b ≠ u) :
    IsSimplePair G s(u, g • u) := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw b
  refine ⟨fun hd => ?_, fun k => ?_⟩
  · have h1 : u = g • u := by simpa using hd
    have h2 := h.sbtw
    rw [← h1] at h2
    exact sbtw_irrefl_right h2
  · obtain ⟨-, -, n, h1, h2⟩ := h.exists_le_loop hab horb hbot hL k
    simpa using h.not_crosses_loop_of_le hbot hL h1 h2

/-- The simple pairs compatible with the loop are the lifts of the arc and the pairs compatible
with it that end over no lift of the puncture. -/
theorem TurnsOnce.pairCompatible_loop_iff (h : TurnsOnce g b u)
    (hab : PairCompatible G s(b, u) s(b, u)) (horb : ∀ k : G, k • b ≠ u) {x y : C}
    (hxy : IsSimplePair G s(x, y)) :
    PairCompatible G s(x, y) s(u, g • u) ↔
      (∃ k : G, Sym2.map (fun c => k • c) s(b, u) = s(x, y)) ∨
        (PairCompatible G s(x, y) s(b, u) ∧ ∀ k : G, k • b ≠ x ∧ k • b ≠ y) := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw b
  have hmono := h.strictMono hbot hL
  constructor
  · intro hc
    -- a lift of the pair with an end at the puncture
    have atb : ∀ {z w : C}, IsSimplePair G s(z, w) → PairCompatible G s(z, w) s(u, g • u) →
        z = b → ∃ k : G, Sym2.map (fun c => k • c) s(b, u) = s(z, w) := by
      intro z w hzw hc hz
      subst hz
      have hw : w ≠ z := fun e => hzw.1 (by simp [e])
      obtain ⟨n, hn | hn⟩ := h.exists_between w hw
      · exact ⟨g ^ n, by simp [h.zpow_smul, hn]⟩
      · refine absurd ?_ (hc (g ^ n))
        rw [Sym2.map_mk, ← mul_smul, ← zpow_add_one, crosses_iff]
        have := hbot w
        have := hbot (g ^ n • u)
        have := hbot (g ^ (n + 1) • u)
        have : g ^ n • u ≠ z := fun e => h.ne (by
          conv_rhs => rw [← inv_smul_smul (g ^ n) u, e, ← zpow_neg, h.zpow_smul])
        have := hmono (show n < n + 1 by omega)
        simp only [hL] at *
        grind
    by_cases hk : ∃ k : G, k • b = x ∨ k • b = y
    · left
      obtain ⟨k, hk⟩ := hk
      rcases hk with hk | hk
      · have hs := hxy.map k⁻¹
        rw [Sym2.map_mk] at hs
        obtain ⟨j, hj⟩ := atb hs (by
          have := (pairCompatible_map_left k⁻¹).2 hc
          rwa [Sym2.map_mk] at this) (by rw [← hk, inv_smul_smul])
        refine ⟨k * j, ?_⟩
        rw [← map_smul_map_smul, hj, Sym2.map_mk, smul_inv_smul, smul_inv_smul]
      · have hs : IsSimplePair G s(y, x) := by rwa [Sym2.eq_swap]
        have hs' := hs.map k⁻¹
        rw [Sym2.map_mk] at hs'
        obtain ⟨j, hj⟩ := atb hs' (by
          have hc' : PairCompatible G s(y, x) s(u, g • u) := by rwa [Sym2.eq_swap]
          have := (pairCompatible_map_left k⁻¹).2 hc'
          rwa [Sym2.map_mk] at this) (by rw [← hk, inv_smul_smul])
        refine ⟨k * j, ?_⟩
        rw [← map_smul_map_smul, hj, Sym2.map_mk, smul_inv_smul, smul_inv_smul, Sym2.eq_swap]
    · right
      push Not at hk
      refine ⟨fun k hcr => ?_, hk⟩
      -- a translate apart from `b` which crosses `{b, u}` crosses the loop or itself
      have aux : ∀ {z w : C}, IsSimplePair G s(z, w) → PairCompatible G s(z, w) s(u, g • u) →
          z ≠ b → w ≠ b → z < u → u < w → False := by
        intro z w hzw hc hz hw h1 h2
        have h3 := h.lt_smul hbot hL hz
        have h3' := h.lt_smul hbot hL hw
        have h4 : g • z < g • u := (lt_iff_smul_lt_smul hbot hL h.smul_eq _ _).1 h1
        have h5 : g • u < g • w := (lt_iff_smul_lt_smul hbot hL h.smul_eq _ _).1 h2
        have := hbot z
        have := hbot w
        rcases lt_or_ge w (g • u) with hlt | hge
        · refine hc 1 ?_
          simp only [Sym2.map_mk, one_smul]
          rw [crosses_iff]
          simp only [hL]
          grind
        · refine hzw.2 g ?_
          rw [Sym2.map_mk, crosses_iff]
          simp only [hL]
          grind
      have hcr' : Crosses s(k⁻¹ • x, k⁻¹ • y) s(b, u) := by
        rw [← crosses_map_smul_iff k]
        simpa using hcr
      have hx : k⁻¹ • x ≠ b := fun e => (hk k).1 (by rw [← e, smul_inv_smul])
      have hy : k⁻¹ • y ≠ b := fun e => (hk k).2 (by rw [← e, smul_inv_smul])
      have hs := hxy.map k⁻¹
      rw [Sym2.map_mk] at hs
      have hc' : PairCompatible G s(k⁻¹ • x, k⁻¹ • y) s(u, g • u) := by
        have := (pairCompatible_map_left k⁻¹).2 hc
        rwa [Sym2.map_mk] at this
      rw [crosses_iff] at hcr'
      have := hbot (k⁻¹ • x)
      have := hbot (k⁻¹ • y)
      have := hbot u
      rcases le_total (k⁻¹ • x) (k⁻¹ • y) with hle | hle
      · refine aux hs hc' hx hy ?_ ?_ <;> simp only [hL] at hcr' <;> grind
      · rw [Sym2.eq_swap] at hs hc'
        refine aux hs hc' hy hx ?_ ?_ <;> simp only [hL] at hcr' <;> grind
  · rintro (⟨k, hk⟩ | ⟨hc, hend⟩)
    · rw [← hk, pairCompatible_map_left]
      intro j hcr
      obtain ⟨h1, h2, n, h3, h4⟩ := h.exists_le_loop hab horb hbot hL j
      have h0 : g ^ (0 : ℤ) • u = u := by simp
      rw [Sym2.map_mk, crosses_iff] at hcr
      have := hbot u
      have := h.ne
      have := hbot (j • u)
      have := hbot (j • g • u)
      rcases lt_trichotomy n (-1) with hn | rfl | hn
      · have := hmono.monotone (show n + 1 ≤ 0 by omega)
        simp only [h0, hL] at *
        grind
      · simp only [neg_add_cancel, h0, hL] at *
        grind
      · have := hmono.monotone (show 0 ≤ n by omega)
        simp only [h0, hL] at *
        grind
    · intro k hcr
      have hcr' : Crosses s(k⁻¹ • x, k⁻¹ • y) s(u, g • u) := by
        rw [← crosses_map_smul_iff k]
        simpa using hcr
      have hx : k⁻¹ • x ≠ b := fun e => (hend k).1 (by rw [← e, smul_inv_smul])
      have hy : k⁻¹ • y ≠ b := fun e => (hend k).2 (by rw [← e, smul_inv_smul])
      obtain ⟨n, h1, h2⟩ := h.exists_le hbot hL hx hy fun n hn => by
        have := ((pairCompatible_map_left k⁻¹).2 hc) (g ^ n)
        rw [Sym2.map_mk, Sym2.map_mk, h.zpow_smul] at this
        exact this hn
      exact h.not_crosses_loop_of_le hbot hL h1 h2 hcr'.symm

/-- Translates of a turn are turns. -/
theorem TurnsOnce.conj (h : TurnsOnce g b u) (k : G) :
    TurnsOnce (k * g * k⁻¹) (k • b) (k • u) := by
  have hpow : ∀ n : ℤ, (k * g * k⁻¹) ^ n • k • u = k • g ^ n • u := fun n => by
    rw [conj_zpow, mul_smul, mul_smul, inv_smul_smul]
  refine ⟨by rw [mul_smul, mul_smul, inv_smul_smul, h.smul_eq], ?_, fun j hj => ?_,
    fun x hx => ?_⟩
  · rw [mul_smul, mul_smul, inv_smul_smul, sbtw_smul_iff]
    exact h.sbtw
  · obtain ⟨n, hn⟩ := h.eq_zpow (k⁻¹ * j * k) (by rw [mul_smul, mul_smul, hj, inv_smul_smul])
    exact ⟨n, by rw [conj_zpow, ← hn]; group⟩
  · obtain ⟨n, hn⟩ := h.exists_between (k⁻¹ • x) fun e => hx (by rw [← e, smul_inv_smul])
    refine ⟨n, ?_⟩
    rw [hpow, hpow]
    rcases hn with hn | hn
    · exact Or.inl (by rw [hn, smul_inv_smul])
    · refine Or.inr ?_
      rw [← sbtw_smul_iff k⁻¹, inv_smul_smul, inv_smul_smul]
      exact hn

/-- The turn around a cusp is unique. -/
theorem TurnsOnce.unique {g' : G} (h : TurnsOnce g b u) (h' : TurnsOnce g' b u) : g' = g := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw b
  have hmono := h.strictMono hbot hL
  obtain ⟨n, rfl⟩ := h.eq_zpow g' h'.smul_eq
  obtain ⟨m, hm⟩ := h'.eq_zpow g h.smul_eq
  have hnm : n * m = 1 := hmono.injective (by
    simp only [zpow_mul, ← hm, zpow_one])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm with rfl | rfl
  · rw [zpow_one]
  · have h1 := h'.sbtw
    have h2 := hmono (show (-1 : ℤ) < 0 by omega)
    have := hbot (g ^ (-1 : ℤ) • u)
    simp only [zpow_zero, one_smul, hL] at *
    grind

/-- A loop determines the arc it encloses, unless the punctures lie on different sides of it. -/
theorem TurnsOnce.eq_or_sbtw_of_loop_eq (h : TurnsOnce g b u)
    (hab : PairCompatible G s(b, u) s(b, u)) (horb : ∀ k : G, k • b ≠ u) {g' : G} {b' u' : C}
    (h' : TurnsOnce g' b' u') (hab' : PairCompatible G s(b', u') s(b', u'))
    (horb' : ∀ k : G, k • b' ≠ u') (he : s(u', g' • u') = s(u, g • u)) :
    (b' = b ∧ u' = u) ∨ (u' = g • u ∧ g' • u' = u ∧ SBtw.sbtw u b' (g • u)) := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw b
  have hu := h.sbtw
  have := hbot u
  have := hbot b'
  rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · subst e1
    left
    refine ⟨?_, rfl⟩
    by_contra hbb
    -- the arc at `b'` is compatible with the loop, so with the arc at `b`
    have hs' : IsSimplePair G s(b', u') := ⟨by simp [h'.ne], hab'⟩
    have hc : PairCompatible G s(b', u') s(b, u') := by
      have h1 : PairCompatible G s(b', u') s(u', g • u') := by
        rw [← e2]
        exact (h'.pairCompatible_loop_iff hab' horb' hs').2 (Or.inl ⟨1, by simp⟩)
      rcases (h.pairCompatible_loop_iff hab horb hs').1 h1 with ⟨k, hk⟩ | ⟨h2, -⟩
      · rw [← hk, pairCompatible_map_left]
        exact hab
      · exact h2
    have h1 := h'.sbtw
    rw [e2] at h1
    rcases lt_or_ge b' u' with hlt | hge
    · -- crosses `{b, u}` after a turn around `b'`
      have h2 : PairCompatible G s(b', g • u') s(b, u') := by
        have := (pairCompatible_map_left g').2 hc
        rwa [Sym2.map_mk, h'.smul_eq, e2] at this
      refine h2 1 ?_
      simp only [Sym2.map_mk, one_smul]
      rw [crosses_iff]
      simp only [hL] at *
      grind
    · refine hc g ?_
      rw [Sym2.map_mk, h.smul_eq, crosses_iff]
      simp only [hL] at *
      grind
  · right
    refine ⟨e1, e2, ?_⟩
    have h1 := h'.sbtw
    rw [e2, e1] at h1
    simp only [hL] at *
    grind

namespace IdealTriangulation

variable {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

omit [IsFareyAction G C] in
/-- Only finitely many translates of an edge by the elements fixing its end `b` cross a pair. -/
theorem finite_setOf_crosses_smul (T : IdealTriangulation G p cusp ι) (hu : T.IsEdge s(b, u))
    (s : Sym2 C) : {k : G | k • b = b ∧ Crosses s s(b, k • u)}.Finite := by
  have := T.isFareyAction
  refine (Finite.of_injOn (f := fun k => s(b, k • u)) ?_ ?_ (T.finite_crosses s))
  · rintro k ⟨hk, hc⟩
    refine ⟨?_, hc⟩
    have := (T.isEdge_smul_iff k).mpr hu
    rwa [hk] at this
  · rintro k ⟨hk, -⟩ k' ⟨hk', -⟩ e
    have e' : k • u = k' • u := by
      rcases Sym2.eq_iff.1 e with ⟨-, e⟩ | ⟨e1, e2⟩
      · exact e
      · exact e2.trans e1
    refine inv_inv k' ▸ (eq_inv_of_mul_eq_one_right (IsFareyAction.eq_one_of_smul_eq (k'⁻¹ * k) b u
      hu.ne (by rw [mul_smul, hk, ← hk', inv_smul_smul, hk']) ?_))
    rw [mul_smul, e', inv_smul_smul]

/-- Around a cusp with nontrivial stabiliser there is one turn seen from the end of an edge. -/
theorem exists_turnsOnce (T : IdealTriangulation G p cusp ι) (hu : T.IsEdge s(b, u))
    (hb : ∃ k : G, k ≠ 1 ∧ k • b = b) : ∃ g : G, TurnsOnce g b u := by
  classical
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw b
  have hne : ∀ {k : G}, k • b = b → k • u ≠ b := fun {k} hk e =>
    hu.ne (smul_left_cancel k (hk.trans e.symm))
  have hubot : b < u := (hbot u).lt_of_ne hu.ne
  -- an element that moves `u` up
  obtain ⟨g₁, hg₁, hg₁u⟩ : ∃ k : G, k • b = b ∧ u < k • u := by
    obtain ⟨k, hk1, hk⟩ := hb
    rcases lt_trichotomy u (k • u) with h | h | h
    · exact ⟨k, hk, h⟩
    · exact absurd (IsFareyAction.eq_one_of_smul_eq k b u hu.ne hk h.symm) hk1
    · refine ⟨k⁻¹, by rw [inv_smul_eq_iff, hk], ?_⟩
      rw [lt_iff_smul_lt_smul hbot hL hk, smul_inv_smul]
      exact h
  -- the least such translate
  have hfin : {k : G | k • b = b ∧ u < k • u ∧ k • u < g₁ • u}.Finite :=
    (T.finite_setOf_crosses_smul hu s(u, g₁ • u)).subset fun k ⟨hk, h1, h2⟩ => ⟨hk, by
      rw [crosses_iff]
      have := hbot u
      simp only [hL]
      grind⟩
  obtain ⟨g, hg, hmin⟩ := (hfin.insert g₁).exists_minimalFor (fun k => k • u) _
    (insert_nonempty _ _)
  have hg' : g • b = b ∧ u < g • u := by
    rcases hg with rfl | ⟨h1, h2, -⟩
    · exact ⟨hg₁, hg₁u⟩
    · exact ⟨h1, h2⟩
  have hleast : ∀ k : G, k • b = b → u < k • u → g • u ≤ k • u := fun k hk hku => by
    by_contra hlt
    push Not at hlt
    have hle : g • u ≤ g₁ • u := by
      by_contra h
      push Not at h
      exact absurd (hmin (mem_insert _ _) h.le) (not_le.2 h)
    exact absurd (hmin (Or.inr ⟨hk, hku, hlt.trans_le hle⟩) hlt.le) (not_le.2 hlt)
  have hmem : g ∈ MulAction.stabilizer G b := hg'.1
  have hzb : ∀ n : ℤ, g ^ n • b = b := fun n => Subgroup.zpow_mem _ hmem n
  have hmono : StrictMono fun n : ℤ => g ^ n • u := strictMono_int_of_lt_succ fun n => by
    rw [zpow_add_one, mul_smul, ← lt_iff_smul_lt_smul hbot hL (hzb n)]
    exact hg'.2
  have hexists : ∀ x, x ≠ b →
      ∃ n : ℤ, g ^ n • u = x ∨ SBtw.sbtw (g ^ n • u) x (g ^ (n + 1) • u) := by
    intro x hx
    have hcross : ∀ n : ℤ, (u < g ^ n • u ∧ g ^ n • u < x) ∨ (x < g ^ n • u ∧ g ^ n • u < u) →
        g ^ n ∈ {k : G | k • b = b ∧ Crosses s(u, x) s(b, k • u)} := fun n hn => ⟨hzb n, by
      rw [crosses_iff]
      have := hbot x
      have := hbot u
      simp only [hL]
      grind⟩
    have hfin' : {n : ℤ | g ^ n ∈ {k : G | k • b = b ∧ Crosses s(u, x) s(b, k • u)}}.Finite :=
      (T.finite_setOf_crosses_smul hu _).preimage fun m _ n _ e =>
        hmono.injective (congrArg (· • u) e)
    obtain ⟨M, hM⟩ := hfin'.bddAbove
    obtain ⟨N, hN⟩ := hfin'.bddBelow
    have hup : ∀ n : ℤ, g ^ n • u ≤ x → n ≤ max (M + 1) 1 := fun n hn => by
      by_contra hlt
      push Not at hlt
      have h1 := hmono (show 0 < n - 1 by omega)
      have h2 := hmono (show n - 1 < n by omega)
      simp only [zpow_zero, one_smul] at h1
      have := hM (hcross (n - 1) (Or.inl ⟨h1, h2.trans_le hn⟩))
      omega
    have hdown : g ^ (min (N - 1) (-1)) • u ≤ x := by
      by_contra hlt
      push Not at hlt
      have h1 := hmono (show min (N - 1) (-1) < 0 by omega)
      simp only [zpow_zero, one_smul] at h1
      have := hN (hcross _ (Or.inr ⟨hlt, h1⟩))
      omega
    obtain ⟨n, hn, hn'⟩ := Int.exists_greatest_of_bdd (P := fun n => g ^ n • u ≤ x)
      ⟨_, hup⟩ ⟨_, hdown⟩
    refine ⟨n, hn.eq_or_lt.imp_right fun h1 => ?_⟩
    have h2 : x < g ^ (n + 1) • u := lt_of_not_ge fun h => by have := hn' (n + 1) h; omega
    simp only [hL]
    exact Or.inl ⟨h1, h2⟩
  refine ⟨g, hg'.1, ?_, fun k hk => ?_, hexists⟩
  · simp only [hL]
    exact Or.inl ⟨hubot, hg'.2⟩
  · obtain ⟨n, hn | hn⟩ := hexists _ (hne hk)
    · refine ⟨n, ?_⟩
      refine inv_inv (g ^ n) ▸ (eq_inv_of_mul_eq_one_right (IsFareyAction.eq_one_of_smul_eq
        ((g ^ n)⁻¹ * k) b u hu.ne (by rw [mul_smul, hk, inv_smul_eq_iff, hzb]) ?_))
      rw [mul_smul, inv_smul_eq_iff, hn]
    · have hk' : (g ^ (-n) * k) • b = b := by rw [mul_smul, hk, hzb]
      have h0 : u < (g ^ (-n) * k) • u ∧ (g ^ (-n) * k) • u < g • u := by
        have h1 : g ^ n • u < k • u ∧ k • u < g ^ (n + 1) • u := by
          have := hmono (show n < n + 1 by omega)
          simp only [hL] at hn
          grind
        have e : (g ^ (-n) * k) • u = (g ^ n)⁻¹ • k • u := by rw [mul_smul, zpow_neg]
        rw [lt_iff_smul_lt_smul hbot hL (hzb n), lt_iff_smul_lt_smul hbot hL (hzb n)
          ((g ^ (-n) * k) • u), e, smul_inv_smul, ← mul_smul, ← zpow_add_one]
        exact h1
      exact absurd h0.2 (not_lt.2 (hleast _ hk' h0.1))

end IdealTriangulation

end FareySet
