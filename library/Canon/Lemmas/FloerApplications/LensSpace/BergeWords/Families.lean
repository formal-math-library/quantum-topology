/-
The primitive patterns of the Berge families I to V.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Pattern
import Mathlib.Algebra.Ring.Parity

/-!
# The first five families

With `t` the inverse of the order modulo `h²`, the hits among `1, …, h` are spaced by one gap with
one exception differing by one, or by two neighbouring gaps in turn.

## Main results

* `FarFloer.BergeWords.isPrimitivePattern_one`, `…_two`: types I and II.
* `FarFloer.BergeWords.isPrimitivePattern_three_add`, `…_three_sub`: type III.
* `FarFloer.BergeWords.isPrimitivePattern_four_add`, `…_four_sub`: type IV.
* `FarFloer.BergeWords.isPrimitivePattern_five_add`, `…_five_sub`: type V.
-/

namespace FarFloer.BergeWords

variable {G : Type*} [Group G] {X Y : G}

/-- Two neighbouring blocks give back the letters. -/
theorem commute_of_blocks (g : ℕ) (h : Commute (Y ^ g * X) (Y ^ (g + 1) * X)) : Commute X Y := by
  have hY : (Y ^ (g + 1) * X) * (Y ^ g * X)⁻¹ = Y := by
    rw [pow_succ', mul_assoc Y, mul_inv_cancel_right]
  have h1 : Commute (Y ^ g * X) Y := by
    have := h.mul_right ((Commute.refl (Y ^ g * X)).inv_right)
    rwa [hY] at this
  have h2 := ((Commute.refl Y).pow_left g).inv_left.mul_left h1
  rwa [inv_mul_cancel_left] at h2

/-- A word in one block with one exception makes the two blocks commute. -/
theorem commute_of_pow_mul {u v : G} {m n : ℕ} (h : u ^ m * v * u ^ n = 1) : Commute u v := by
  have hv : v = (u ^ m)⁻¹ * (u ^ n)⁻¹ :=
    mul_left_cancel (a := u ^ m) (by rw [mul_inv_cancel_left]; exact eq_inv_of_mul_eq_one_left h)
  rw [hv]
  exact ((Commute.refl u).pow_right m).inv_right.mul_right ((Commute.refl u).pow_right n).inv_right

/-- A word alternating between two blocks makes them commute. -/
theorem commute_of_alternating {u v : G} {m : ℕ} (h : (u * v) ^ m * u = 1) : Commute u v := by
  have hu : u = ((u * v) ^ m)⁻¹ := eq_inv_of_mul_eq_one_right h
  have h1 : Commute u (u * v) := by
    rw [congrArg (Commute · (u * v)) hu]
    exact ((Commute.refl (u * v)).pow_left m).inv_left
  have h2 := (Commute.refl u).inv_right.mul_right h1
  rwa [inv_mul_cancel_left] at h2

variable {h d e : ℕ} {t : ℤ}

/-- A value of the pattern with last letter from its division data. -/
theorem withLast_pattern {m : Bool} {j : ℕ} (hjh : j < h) {N u B : ℤ}
    (heq : j * t = N * (h * h) + h * u + B) (hu0 : 0 ≤ u) (hu : u < h) (hB0 : 0 ≤ B) (hB : B < h)
    (b : Prop) [Decidable b] (hb : (u < t % h) ↔ b) :
    withLast (pattern h t) h m j = decide b := by
  rw [withLast, if_neg (by omega), pattern_eq heq hu0 hu hB0 hB, decide_eq_decide]
  exact hb

/-- Type I: no hit before the last place. -/
theorem isPrimitivePattern_one {i : ℤ} (hh : 2 ≤ h) (hi : IsCoprime i (h : ℤ)) :
    IsPrimitivePattern h (1 + i * h) := by
  have hs : (1 + i * h : ℤ) % h = 1 := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega
  have hoff : ∀ j : ℕ, 1 ≤ j → j < h → withLast (pattern h (1 + i * h)) h true j = false :=
      fun j hj1 hjh => by
    set u := (i * j) % (h : ℤ) with hu
    refine (withLast_pattern hjh (N := (i * j) / h) (u := u) (B := j) ?_
      (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)) (by omega) (by omega)
      False ?_).trans (decide_eq_false id)
    · have := Int.mul_ediv_add_emod (i * j) h
      linear_combination (-(h : ℤ)) * this
    · rw [hs, iff_false]
      intro hlt
      have h0 : (i * j) % (h : ℤ) = 0 := by
        have := Int.emod_nonneg (i * j) (show (h : ℤ) ≠ 0 by omega)
        omega
      have := Int.le_of_dvd (by omega) (hi.symm.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero h0))
      omega
  have key : ∀ (G : Type) [Group G] (X Y : G),
      segment X Y (withLast (pattern h (1 + i * h)) h true) 1 h = Y ^ (h - 1) * X := fun G _ X Y => by
    have hend : withLast (pattern h (1 + i * h)) h true h = true := if_pos rfl
    obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
    exact segment_eq_pow_mul (fun k hk => hoff _ (by omega) (by omega))
      (by rwa [Nat.add_comm 1 n])
  refine ⟨true, fun G _ X Y h1 => ?_, ?_⟩
  · rw [key] at h1
    rw [eq_inv_of_mul_eq_one_right h1]
    exact ((Commute.refl Y).pow_left _).inv_left
  · rw [count, key, hs]
    simp

/-- Type II: one hit in the middle. -/
theorem isPrimitivePattern_two {i : ℤ} (hh : 2 ≤ h) (hi : Int.gcd i h = 2) :
    IsPrimitivePattern h (1 + i * h) := by
  obtain ⟨g, hg⟩ : 2 ∣ h := by
    have := Int.gcd_dvd_right i (h : ℤ); rw [hi] at this; exact_mod_cast this
  obtain ⟨i', hi'⟩ : (2 : ℤ) ∣ i := by have := Int.gcd_dvd_left i (h : ℤ); rwa [hi] at this
  have hco : IsCoprime (g : ℤ) i' := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    have : Int.gcd (2 * i') (2 * g) = 2 := by rw [← hi, hi', hg]; norm_num
    rw [Int.gcd_mul_left, show (2 : ℤ).natAbs = 2 from rfl] at this
    omega
  have hs : (1 + i * h : ℤ) % h = 1 := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega
  have hat : ∀ j : ℕ, 1 ≤ j → j < h →
      withLast (pattern h (1 + i * h)) h false j = decide (j = g) := fun j hj1 hjh => by
    set u := (i * j) % (h : ℤ) with hu
    refine withLast_pattern hjh (N := (i * j) / h) (u := u) (B := j) ?_ (Int.emod_nonneg _ (by omega))
      (Int.emod_lt_of_pos _ (by omega)) (by omega) (by omega) _ ?_
    · have := Int.mul_ediv_add_emod (i * j) h
      linear_combination (-(h : ℤ)) * this
    · rw [hs]
      constructor
      · intro hlt
        have h0 : u = 0 := by have := Int.emod_nonneg (i * j) (show (h : ℤ) ≠ 0 by omega); omega
        obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
        obtain ⟨c', hc'⟩ : (g : ℤ) ∣ j := hco.dvd_of_dvd_mul_left
          ⟨c, by
            rw [hi', hg] at hc; push_cast at hc
            linarith⟩
        have hg0 : (0 : ℤ) < g := by omega
        have h1 : 0 < c' := pos_of_mul_pos_right (a := (g : ℤ)) (by omega) hg0.le
        have h2 : c' < 2 := lt_of_mul_lt_mul_left (a := (g : ℤ)) (by omega) hg0.le
        obtain rfl : c' = 1 := by omega
        omega
      · intro hjg
        have : u = 0 := by
          rw [hu, hi', hjg, hg]; push_cast
          rw [show (2 * i' * (g : ℤ)) = 2 * g * i' by ring, Int.mul_emod_right]
        omega
  have key : ∀ (G : Type) [Group G] (X Y : G),
      segment X Y (withLast (pattern h (1 + i * h)) h false) 1 h = Y ^ (g - 1) * X * Y ^ g :=
      fun G _ X Y => by
    conv_lhs => arg 5; rw [show h = g - 1 + 1 + g by omega]
    have h1 : ∀ k < g - 1, withLast (pattern h (1 + i * h)) h false (1 + k) = false :=
      fun k hk => by rw [hat _ (by omega) (by omega), decide_eq_false_iff_not]; omega
    have h2 : withLast (pattern h (1 + i * h)) h false (1 + (g - 1)) = true := by
      rw [hat _ (by omega) (by omega), decide_eq_true_iff]; omega
    have h3 : ∀ k < g, withLast (pattern h (1 + i * h)) h false (1 + (g - 1 + 1) + k) = false :=
      fun k hk => by
        rcases Nat.lt_or_ge (1 + (g - 1 + 1) + k) h with hlt | hge
        · rw [hat _ (by omega) hlt, decide_eq_false_iff_not]; omega
        · exact if_pos (by omega)
    rw [segment_add, segment_eq_pow_mul h1 h2, segment_eq_pow h3]
  refine ⟨false, fun G _ X Y h1 => ?_, ?_⟩
  · rw [key] at h1
    have hX : X = (Y ^ (g - 1))⁻¹ * (Y ^ g)⁻¹ := by
      refine mul_left_cancel (a := Y ^ (g - 1)) ?_
      rw [mul_inv_cancel_left]
      exact eq_inv_of_mul_eq_one_left h1
    rw [hX]
    exact ((Commute.refl Y).pow_left _).inv_left.mul_left ((Commute.refl Y).pow_left _).inv_left
  · rw [count, key, hs]
    simp

/-- Blocks of length `d`, one exceptional block, and blocks of length `d` again. -/
theorem isPrimitivePattern_of_exception {m : Bool} {H g g' : ℕ} (hs : t % h = 2 * H + 1)
    (hh : H * (g + 1) + (g' + 1) + H * (g + 1) = h) (hgg : g' + 1 = g ∨ g + 1 = g')
    (h1 : ∀ A < H, ∀ k < g, withLast (pattern h t) h m (1 + A * (g + 1) + k) = false)
    (h1' : ∀ A < H, withLast (pattern h t) h m (1 + A * (g + 1) + g) = true)
    (h2 : ∀ k < g', withLast (pattern h t) h m (1 + H * (g + 1) + k) = false)
    (h2' : withLast (pattern h t) h m (1 + H * (g + 1) + g') = true)
    (h3 : ∀ A < H, ∀ k < g,
      withLast (pattern h t) h m (1 + H * (g + 1) + (g' + 1) + A * (g + 1) + k) = false)
    (h3' : ∀ A < H,
      withLast (pattern h t) h m (1 + H * (g + 1) + (g' + 1) + A * (g + 1) + g) = true) :
    IsPrimitivePattern h t := by
  have key : ∀ (G : Type) [Group G] (X Y : G), segment X Y (withLast (pattern h t) h m) 1 h =
      (Y ^ g * X) ^ H * (Y ^ g' * X) * (Y ^ g * X) ^ H := fun G _ X Y => by
    conv_lhs => arg 5; rw [← hh]
    rw [segment_add, segment_add,
      segment_mul_eq_pow (g + 1) fun A hA => segment_eq_pow_mul (h1 A hA) (h1' A hA),
      segment_eq_pow_mul h2 h2', segment_mul_eq_pow (g + 1) fun A hA => ?_]
    refine segment_eq_pow_mul (fun k hk => ?_) ?_
    · rw [← h3 A hA k hk]; congr 1; ring
    · rw [← h3' A hA]; congr 1; ring
  refine ⟨m, fun G _ X Y he => ?_, ?_⟩
  · rw [key] at he
    rcases hgg with rfl | rfl
    · exact commute_of_blocks g' (commute_of_pow_mul he).symm
    · exact commute_of_blocks g (commute_of_pow_mul he)
  · rw [count, key, hs]
    simp
    ring

/-- A middle hit in each block of length `d`, with the first and the last gap joined. -/
theorem isPrimitivePattern_of_centred {E g a b : ℕ} (hs : t % h = E + 1)
    (hh : a + 1 + E * (g + 1) + b = h) (hab : a + b + 1 = g ∨ a + b = g + 1)
    (h1 : ∀ k < a, withLast (pattern h t) h false (1 + k) = false)
    (h1' : withLast (pattern h t) h false (1 + a) = true)
    (h2 : ∀ A < E, ∀ k < g,
      withLast (pattern h t) h false (1 + (a + 1) + A * (g + 1) + k) = false)
    (h2' : ∀ A < E, withLast (pattern h t) h false (1 + (a + 1) + A * (g + 1) + g) = true)
    (h3 : ∀ k < b, withLast (pattern h t) h false (1 + (a + 1 + E * (g + 1)) + k) = false) :
    IsPrimitivePattern h t := by
  have key : ∀ (G : Type) [Group G] (X Y : G), segment X Y (withLast (pattern h t) h false) 1 h =
      (Y ^ a * X) * (Y ^ g * X) ^ E * Y ^ b := fun G _ X Y => by
    conv_lhs => arg 5; rw [← hh]
    rw [segment_add, segment_add, segment_eq_pow_mul h1 h1',
      segment_mul_eq_pow (g + 1) fun A hA => segment_eq_pow_mul (h2 A hA) (h2' A hA),
      segment_eq_pow h3]
  refine ⟨false, fun G _ X Y he => ?_, ?_⟩
  · rw [key, mul_assoc, mul_eq_one_comm, mul_assoc, ← mul_assoc (Y ^ b), ← pow_add,
      Nat.add_comm b a] at he
    have hc : Commute (Y ^ g * X) (Y ^ (a + b) * X) :=
      commute_of_pow_mul (m := E) (n := 0) (by rwa [pow_zero, mul_one])
    rcases hab with rfl | hab
    · exact commute_of_blocks (a + b) hc.symm
    · rw [hab] at hc
      exact commute_of_blocks g hc
  · rw [count, key, hs]
    simp
    ring

/-- Two neighbouring gaps in turn. -/
theorem isPrimitivePattern_of_alternating {H g g' : ℕ} (hs : t % h = 2 * H + 1)
    (hh : H * (g + 1 + (g' + 1)) + (g + 1) = h) (hgg : g' + 1 = g ∨ g + 1 = g')
    (h1 : ∀ A < H, ∀ k < g, withLast (pattern h t) h true (1 + A * (g + 1 + (g' + 1)) + k) = false)
    (h1' : ∀ A < H, withLast (pattern h t) h true (1 + A * (g + 1 + (g' + 1)) + g) = true)
    (h2 : ∀ A < H, ∀ k < g',
      withLast (pattern h t) h true (1 + A * (g + 1 + (g' + 1)) + (g + 1) + k) = false)
    (h2' : ∀ A < H,
      withLast (pattern h t) h true (1 + A * (g + 1 + (g' + 1)) + (g + 1) + g') = true)
    (h3 : ∀ k < g, withLast (pattern h t) h true (1 + H * (g + 1 + (g' + 1)) + k) = false)
    (h3' : withLast (pattern h t) h true (1 + H * (g + 1 + (g' + 1)) + g) = true) :
    IsPrimitivePattern h t := by
  have key : ∀ (G : Type) [Group G] (X Y : G), segment X Y (withLast (pattern h t) h true) 1 h =
      ((Y ^ g * X) * (Y ^ g' * X)) ^ H * (Y ^ g * X) := fun G _ X Y => by
    conv_lhs => arg 5; rw [← hh]
    rw [segment_add, segment_eq_pow_mul h3 h3', segment_mul_eq_pow _ fun A hA => ?_]
    rw [segment_add, segment_eq_pow_mul (h1 A hA) (h1' A hA),
      segment_eq_pow_mul (h2 A hA) (h2' A hA)]
  refine ⟨true, fun G _ X Y he => ?_, ?_⟩
  · rw [key] at he
    rcases hgg with rfl | rfl
    · exact commute_of_blocks g' (commute_of_alternating he).symm
    · exact commute_of_blocks g (commute_of_alternating he)
  · rw [count, key, hs]
    simp
    ring

/-- Type III with `d e = h + 1`, `e` odd. -/
theorem isPrimitivePattern_three_add (hd : 2 ≤ d) (he : d * e = h + 1) (hodd : Odd e)
    (hh : 2 ≤ h) : IsPrimitivePattern h (e * (h + 1)) := by
  obtain ⟨H, rfl⟩ := hodd
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  have heh : 2 * H + 1 < h := by nlinarith
  have hs : ((2 * H + 1 : ℕ) : ℤ) * ((h : ℤ) + 1) % h = 2 * H + 1 := by
    rw [mul_add, mul_one, add_comm, Int.add_mul_emod_self_right]
    push_cast
    exact Int.emod_eq_of_lt (by omega) (by omega)
  set f := withLast (pattern h (((2 * H + 1 : ℕ) : ℤ) * ((h : ℤ) + 1))) h true with hf
  have hval : ∀ A i, i ≤ c + 1 → 1 ≤ A * (c + 2) + i → A ≤ 2 * H →
      f (A * (c + 2) + i) = decide (i = 0 ∧ A ≤ H ∨ i = c + 1 ∧ H ≤ A) := fun A i hi hj hA => by
    by_cases hend : A = 2 * H ∧ i = c + 1
    · obtain ⟨rfl, rfl⟩ := hend
      rw [hf, withLast, if_pos (by nlinarith)]
      exact (decide_eq_true (Or.inr ⟨rfl, by omega⟩)).symm
    have hB : (2 * H + 1) * i + A < h := by
      rcases Nat.lt_or_ge A (2 * H) with hA' | hA'
      · nlinarith [Nat.mul_le_mul_left (2 * H + 1) hi]
      · have : i ≤ c := by omega
        nlinarith [Nat.mul_le_mul_left (2 * H + 1) this]
    have hjh : A * (c + 2) + i < h := by
      rcases Nat.lt_or_ge A (2 * H) with hA' | hA'
      · nlinarith [Nat.mul_le_mul_right (c + 2) (show A + 1 ≤ 2 * H by omega)]
      · have : i ≤ c := by omega
        nlinarith [show A = 2 * H by omega]
    zify at he hB
    rcases Nat.lt_or_ge ((2 * H + 1) * i + 2 * A) h with hw | hw
    · refine withLast_pattern hjh (N := A) (u := (2 * H + 1) * i + 2 * A)
        (B := (2 * H + 1) * i + A) ?_ (by positivity) (by exact_mod_cast hw) (by positivity)
        (by linarith) _ ?_
      · push_cast; linear_combination ((A : ℤ) * (h + 1)) * he
      · rw [hs]
        constructor
        · intro hlt
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · exact Or.inl ⟨rfl, by push_cast at hlt; omega⟩
          · have : (1 : ℤ) ≤ i := by exact_mod_cast hipos
            nlinarith
        · rintro (⟨rfl, hA'⟩ | ⟨rfl, hA'⟩)
          · push_cast; omega
          · exfalso; zify at hw hA'; nlinarith
    · zify at hw
      refine withLast_pattern hjh (N := A + 1) (u := (2 * H + 1) * i + 2 * A - h)
        (B := (2 * H + 1) * i + A) ?_ (by linarith) ?_ (by positivity)
        (by linarith) _ ?_
      · push_cast; linear_combination ((A : ℤ) * (h + 1)) * he
      · have : (A : ℤ) < h := by
          have : (0 : ℤ) ≤ (2 * H + 1) * i := by positivity
          linarith
        linarith
      · rw [hs]
        constructor
        · intro hlt
          refine Or.inr ?_
          have : i = c + 1 := by
            by_contra hne
            have : (i : ℤ) ≤ c := by omega
            nlinarith [show (A : ℤ) ≤ 2 * H by exact_mod_cast hA]
          subst this
          refine ⟨rfl, ?_⟩
          push_cast at hw he
          zify
          nlinarith
        · rintro (⟨rfl, hA'⟩ | ⟨rfl, -⟩)
          · push_cast at hw; zify at hA'; nlinarith [show (0 : ℤ) ≤ c * (2 * H + 1) by positivity]
          · push_cast at he ⊢
            nlinarith [show (A : ℤ) + 1 ≤ 2 * H by omega]
  refine isPrimitivePattern_of_exception (m := true) (H := H) (g := c + 1) (g' := c) hs
    (by nlinarith) (Or.inl rfl) (fun A hA k hk => ?_) (fun A hA => ?_) (fun k hk => ?_) ?_
    (fun A hA k hk => ?_) (fun A hA => ?_)
  · rw [show 1 + A * (c + 1 + 1) + k = A * (c + 2) + (k + 1) by ring, ← hf,
      hval A (k + 1) (by omega) (by omega) (by omega), decide_eq_false_iff_not]
    omega
  · rw [show 1 + A * (c + 1 + 1) + (c + 1) = (A + 1) * (c + 2) + 0 by ring, ← hf,
      hval (A + 1) 0 (by omega) (by nlinarith) (by omega), decide_eq_true_iff]
    omega
  · rw [show 1 + H * (c + 1 + 1) + k = H * (c + 2) + (k + 1) by ring, ← hf,
      hval H (k + 1) (by omega) (by omega) (by omega), decide_eq_false_iff_not]
    omega
  · rw [show 1 + H * (c + 1 + 1) + c = H * (c + 2) + (c + 1) by ring, ← hf,
      hval H (c + 1) le_rfl (by omega) (by omega), decide_eq_true_iff]
    omega
  · rcases k with _ | k
    · rw [show 1 + H * (c + 1 + 1) + (c + 1) + A * (c + 1 + 1) + 0 =
        (H + A + 1) * (c + 2) + 0 by ring, ← hf, hval _ 0 (by omega) (by nlinarith) (by omega),
        decide_eq_false_iff_not]
      omega
    · rw [show 1 + H * (c + 1 + 1) + (c + 1) + A * (c + 1 + 1) + (k + 1) =
        (H + A + 1) * (c + 2) + (k + 1) by ring, ← hf,
        hval _ (k + 1) (by omega) (by omega) (by omega), decide_eq_false_iff_not]
      omega
  · rw [show 1 + H * (c + 1 + 1) + (c + 1) + A * (c + 1 + 1) + (c + 1) =
      (H + A + 1) * (c + 2) + (c + 1) by ring, ← hf,
      hval _ (c + 1) le_rfl (by omega) (by omega), decide_eq_true_iff]
    omega

/-- Type III with `d e = h - 1`, `e` odd. -/
theorem isPrimitivePattern_three_sub (hd : 1 ≤ d) (he : d * e + 1 = h) (hodd : Odd e) :
    IsPrimitivePattern h (e * (1 - h)) := by
  obtain ⟨H, rfl⟩ := hodd
  have heh : 2 * H + 1 < h := by nlinarith
  have hs : ((2 * H + 1 : ℕ) : ℤ) * (1 - (h : ℤ)) % h = 2 * H + 1 := by
    rw [mul_sub, mul_one, Int.sub_eq_add_neg, ← neg_mul, Int.add_mul_emod_self_right]
    push_cast
    exact Int.emod_eq_of_lt (by omega) (by omega)
  set f := withLast (pattern h (((2 * H + 1 : ℕ) : ℤ) * (1 - (h : ℤ)))) h true with hf
  have hval : ∀ A i, 1 ≤ i → i ≤ d + 1 → A * d + i ≤ h → (i = d + 1 → A = 2 * H) → A ≤ 2 * H →
      f (A * d + i) = decide ((i = 1 ∧ H + 1 ≤ A) ∨ (i = d ∧ A < H) ∨ i = d + 1) :=
      fun A i hi1 hi hj hlast hA => by
    by_cases hend : i = d + 1
    · obtain rfl := hend
      rw [hf, withLast, if_pos (by rw [hlast rfl]; nlinarith)]
      exact (decide_eq_true (Or.inr (Or.inr rfl))).symm
    have hid : i ≤ d := by omega
    have hjh : A * d + i < h := by nlinarith [Nat.mul_le_mul_right d hA]
    have hBl : A + 1 ≤ (2 * H + 1) * i := by nlinarith
    have hBu : (2 * H + 1) * i < h + A := by nlinarith [Nat.mul_le_mul_left (2 * H + 1) hid]
    zify at he hBl hBu
    rcases Nat.lt_or_ge (2 * A) ((2 * H + 1) * i) with hw | hw
    · zify at hw
      refine withLast_pattern hjh (N := -(A : ℤ) - 1) (u := 2 * A - (2 * H + 1) * i + h)
        (B := (2 * H + 1) * i - A) ?_ (by linarith) (by linarith) (by linarith) (by linarith) _ ?_
      · push_cast; linear_combination ((A : ℤ) * (1 - h)) * he
      · rw [hs]
        constructor
        · intro hlt
          have hid' : i = d := by
            by_contra hne
            have : (i : ℤ) + 1 ≤ d := by omega
            nlinarith [show (0 : ℤ) ≤ A from A.cast_nonneg]
          subst hid'
          refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          zify
          nlinarith
        · rintro (⟨rfl, hA'⟩ | ⟨rfl, hA'⟩ | rfl)
          · zify at hA'; push_cast at hw; linarith
          · zify at hA'; nlinarith
          · omega
    · have hi1' : i = 1 := by
        by_contra hne
        nlinarith [Nat.mul_le_mul_left (2 * H + 1) (show 2 ≤ i by omega)]
      subst hi1'
      zify at hw
      refine withLast_pattern hjh (N := -(A : ℤ)) (u := 2 * A - (2 * H + 1))
        (B := (2 * H + 1) - A) ?_ (by linarith) ?_ (by linarith) (by linarith) _ ?_
      · push_cast; linear_combination ((A : ℤ) * (1 - h)) * he
      · zify at hA heh; linarith
      · rw [hs]
        have : H + 1 ≤ A := by omega
        zify at hA
        exact ⟨fun _ => Or.inl ⟨rfl, this⟩, fun _ => by linarith⟩
  have hfit : ∀ A, A ≤ 2 * H → A * d + d + 1 ≤ h := fun A hA => by
    rw [← he, show d * (2 * H + 1) = 2 * H * d + d by ring]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right d hA) d) 1
  refine isPrimitivePattern_of_exception (m := true) (H := H) (g := d - 1) (g' := d) hs ?_
    (Or.inr (by omega)) (fun A hA k hk => ?_) (fun A hA => ?_) (fun k hk => ?_) ?_
    (fun A hA k hk => ?_) (fun A hA => ?_) <;>
    simp only [show d - 1 + 1 = d by omega]
  · nlinarith
  · rw [show 1 + A * d + k = A * d + (k + 1) by ring, ← hf,
      hval A (k + 1) (by omega) (by omega) (by have := hfit A (by omega); omega)
        (by omega) (by omega), decide_eq_false_iff_not]
    omega
  · rw [show 1 + A * d + (d - 1) = A * d + d by omega, ← hf,
      hval A d hd (by omega) (by have := hfit A (by omega); omega) (by omega) (by omega),
      decide_eq_true_iff]
    omega
  · rw [show 1 + H * d + k = H * d + (k + 1) by ring, ← hf,
      hval H (k + 1) (by omega) (by omega) (by nlinarith) (by omega) (by omega),
      decide_eq_false_iff_not]
    omega
  · rcases Nat.eq_zero_or_pos H with rfl | hH
    · rw [show 1 + 0 * d + d = 0 * d + (d + 1) by ring, ← hf,
        hval 0 (d + 1) (by omega) le_rfl (by omega) (by omega) le_rfl, decide_eq_true_iff]
      omega
    · rw [show 1 + H * d + d = (H + 1) * d + 1 by ring, ← hf,
        hval (H + 1) 1 le_rfl (by omega) (by nlinarith) (by omega) (by omega), decide_eq_true_iff]
      omega
  · rw [show 1 + H * d + (d + 1) + A * d + k = (H + A + 1) * d + (k + 2) by ring, ← hf,
      hval _ (k + 2) (by omega) (by omega)
        (by have := hfit (H + A + 1) (by omega); omega) (by omega)
        (by omega), decide_eq_false_iff_not]
    omega
  · rw [show 1 + H * d + (d + 1) + A * d + (d - 1) = (H + A + 1) * d + (d + 1) by
      rw [add_mul, add_mul, one_mul]; omega, ← hf]
    rcases Nat.lt_or_ge (A + 1) H with hA' | hA'
    · rw [show (H + A + 1) * d + (d + 1) = (H + A + 2) * d + 1 by ring,
        hval _ 1 le_rfl (by omega) (by nlinarith) (by omega) (by omega), decide_eq_true_iff]
      omega
    · rw [hval _ (d + 1) (by omega) le_rfl (by nlinarith) (by omega) (by omega), decide_eq_true_iff]
      omega

/-- Type IV with `d e = 2 h + 1`. -/
theorem isPrimitivePattern_four_add (hd : 3 ≤ d) (he : d * e = 2 * h + 1) (hh : 2 ≤ h) :
    IsPrimitivePattern h (e * (1 - h)) := by
  have hodd : Odd (d * e) := ⟨h, by omega⟩
  obtain ⟨⟨D, rfl⟩, ⟨H, rfl⟩⟩ := Nat.odd_mul.1 hodd
  have heh : 2 * H + 1 < h := by nlinarith
  have hh' : H * (2 * D + 1) + D = h := by linarith
  have hs : ((2 * H + 1 : ℕ) : ℤ) * (1 - (h : ℤ)) % h = 2 * H + 1 := by
    rw [mul_sub, mul_one, Int.sub_eq_add_neg, ← neg_mul, Int.add_mul_emod_self_right]
    push_cast
    exact Int.emod_eq_of_lt (by omega) (by omega)
  set f := withLast (pattern h (((2 * H + 1 : ℕ) : ℤ) * (1 - (h : ℤ)))) h true with hf
  have hlow : ∀ u i, u ≤ H → i ≤ D → 1 ≤ u * (2 * D + 1) + i →
      f (u * (2 * D + 1) + i) = decide (i = 0 ∨ i = D) := fun u i hu hi hj => by
    by_cases hend : u = H ∧ i = D
    · rw [hf, withLast, if_pos (by rw [hend.1, hend.2]; linarith)]
      exact (decide_eq_true (Or.inr hend.2)).symm
    have hB : u + (2 * H + 1) * i < h := by
      rcases Nat.lt_or_ge u H with hu' | hu'
      · nlinarith [Nat.mul_le_mul_left (2 * H + 1) hi]
      · nlinarith [Nat.mul_le_mul_left (2 * H + 1) (show i + 1 ≤ D by omega)]
    have hjh : u * (2 * D + 1) + i < h := by
      rcases Nat.lt_or_ge u H with hu' | hu'
      · nlinarith [Nat.mul_le_mul_right (2 * D + 1) (show u + 1 ≤ H by omega)]
      · nlinarith [show u = H by omega, show i + 1 ≤ D by omega]
    zify at he hh' hB heh hu
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · refine withLast_pattern hjh (N := -2 * (u : ℤ)) (u := u) (B := u) ?_ (by positivity)
        (by linarith) (by positivity) (by linarith) _ ?_
      · push_cast; linear_combination ((u : ℤ) * (1 - h)) * he
      · rw [hs]; exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
    · have h1i : (1 : ℤ) ≤ i := by exact_mod_cast hipos
      refine withLast_pattern hjh (N := -2 * (u : ℤ) - 1) (u := u - (2 * H + 1) * i + h)
        (B := u + (2 * H + 1) * i) ?_ ?_ ?_ (by positivity) (by linarith) _ ?_
      · push_cast; linear_combination ((u : ℤ) * (1 - h)) * he
      · linarith
      · nlinarith
      · rw [hs]
        constructor
        · intro hlt
          refine Or.inr ?_
          by_contra hne
          have : (i : ℤ) + 1 ≤ D := by omega
          nlinarith
        · rintro (rfl | rfl)
          · omega
          · nlinarith
  have hhigh : ∀ u k, u < H → k < D →
      f (u * (2 * D + 1) + (D + 1 + k)) = false := fun u k hu hk => by
    have hjh : u * (2 * D + 1) + (D + 1 + k) < h := by
      nlinarith [Nat.mul_le_mul_right (2 * D + 1) (show u + 1 ≤ H by omega)]
    zify at he hh' heh hu hk
    have hk0 : (0 : ℤ) ≤ (2 * H + 1) * k := by positivity
    have hkD : (2 * H + 1) * ((k : ℤ) + 1) ≤ (2 * H + 1) * D :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    refine (withLast_pattern hjh (N := -2 * (u : ℤ) - 2)
      (u := u - (2 * H + 1) * (k + 1) + H + 1 + h) (B := u + H + 1 + (2 * H + 1) * k) ?_
      (by linarith) (by linarith) (by positivity) (by linarith) False ?_).trans (decide_eq_false id)
    · push_cast
      linear_combination ((u : ℤ) * (1 - h)) * he + (1 - (h : ℤ)) * hh'
    · rw [hs, iff_false, not_lt]
      linarith
  have hD : D - 1 + 1 = D := by omega
  refine isPrimitivePattern_of_alternating (H := H) (g := D - 1) (g' := D) hs ?_
    (Or.inr (by omega)) (fun A hA k hk => ?_) (fun A hA => ?_) (fun A hA k hk => ?_)
    (fun A hA => ?_) (fun k hk => ?_) ?_ <;> simp only [hD, show D + (D + 1) = 2 * D + 1 by omega]
  · linarith
  · rw [show 1 + A * (2 * D + 1) + k = A * (2 * D + 1) + (k + 1) by ring, ← hf,
      hlow A (k + 1) (by omega) (by omega) (by omega), decide_eq_false_iff_not]
    omega
  · rw [show 1 + A * (2 * D + 1) + (D - 1) = A * (2 * D + 1) + D by omega, ← hf,
      hlow A D (by omega) le_rfl (by omega), decide_eq_true_iff]
    omega
  · rw [show 1 + A * (2 * D + 1) + D + k = A * (2 * D + 1) + (D + 1 + k) by ring, ← hf]
    exact hhigh A k hA hk
  · rw [show 1 + A * (2 * D + 1) + D + D = (A + 1) * (2 * D + 1) + 0 by ring, ← hf,
      hlow (A + 1) 0 (by omega) (by omega) (by nlinarith), decide_eq_true_iff]
    omega
  · rw [show 1 + H * (2 * D + 1) + k = H * (2 * D + 1) + (k + 1) by ring, ← hf,
      hlow H (k + 1) le_rfl (by omega) (by omega), decide_eq_false_iff_not]
    omega
  · exact if_pos (by omega)

/-- Type IV with `d e = 2 h - 1`. -/
theorem isPrimitivePattern_four_sub (hd : 3 ≤ d) (he : d * e + 1 = 2 * h) (hh : 2 ≤ h) :
    IsPrimitivePattern h (e * (1 + h)) := by
  have hodd : Odd (d * e) := ⟨h - 1, by omega⟩
  obtain ⟨⟨D, rfl⟩, ⟨H, rfl⟩⟩ := Nat.odd_mul.1 hodd
  have hh' : H * (2 * D + 1) + D + 1 = h := by linarith
  have heh : 2 * H + 1 < h := by nlinarith
  have hs : ((2 * H + 1 : ℕ) : ℤ) * (1 + (h : ℤ)) % h = 2 * H + 1 := by
    rw [mul_add, mul_one, Int.add_mul_emod_self_right]
    push_cast
    exact Int.emod_eq_of_lt (by omega) (by omega)
  set f := withLast (pattern h (((2 * H + 1 : ℕ) : ℤ) * (1 + (h : ℤ)))) h true with hf
  have hzero : ∀ v, v < H → f ((v + 1) * (2 * D + 1)) = true := fun v hv => by
    have hjh : (v + 1) * (2 * D + 1) < h := by
      nlinarith [Nat.mul_le_mul_right (2 * D + 1) (show v + 1 ≤ H by omega)]
    zify at he hh' heh hv
    refine (withLast_pattern hjh (N := 2 * (v : ℤ) + 2) (u := v) (B := h - (v + 1)) ?_
      (by positivity) (by linarith) (by linarith) (by linarith) True ?_).trans (decide_eq_true trivial)
    · push_cast; linear_combination (((v : ℤ) + 1) * (1 + h)) * he
    · rw [hs, iff_true]; linarith
  have hlow : ∀ u k, u ≤ H → k < D →
      f (u * (2 * D + 1) + (k + 1)) = false := fun u k hu hk => by
    have hjh : u * (2 * D + 1) + (k + 1) < h := by
      nlinarith [Nat.mul_le_mul_right (2 * D + 1) hu]
    zify at he hh' heh hu hk
    have hk0 : (0 : ℤ) ≤ (2 * H + 1) * k := by positivity
    have hkD : (2 * H + 1) * ((k : ℤ) + 1) ≤ (2 * H + 1) * D :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    refine (withLast_pattern hjh (N := 2 * (u : ℤ)) (u := u + (2 * H + 1) * (k + 1))
      (B := (2 * H + 1) * (k + 1) - u) ?_ (by positivity) (by linarith) (by linarith)
      (by linarith) False ?_).trans (decide_eq_false id)
    · push_cast; linear_combination ((u : ℤ) * (1 + h)) * he
    · rw [hs, iff_false, not_lt]
      linarith
  have hhigh : ∀ u k, u ≤ H → k < D → (u = H → k = 0) →
      f (u * (2 * D + 1) + (D + 1 + k)) = decide (k = 0) := fun u k hu hk hlast => by
    rcases Nat.eq_or_lt_of_le hu with rfl | hu
    · obtain rfl := hlast rfl
      rw [hf, withLast, if_pos (by omega)]
      simp
    have hjh : u * (2 * D + 1) + (D + 1 + k) < h := by
      nlinarith [Nat.mul_le_mul_right (2 * D + 1) (show u + 1 ≤ H by omega)]
    zify at he hh' heh hu hk
    have hk0 : (0 : ℤ) ≤ (2 * H + 1) * k := by positivity
    have hkD : (2 * H + 1) * ((k : ℤ) + 1) ≤ (2 * H + 1) * D :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    refine withLast_pattern hjh (N := 2 * (u : ℤ) + 1) (u := u + 1 + H + (2 * H + 1) * k)
      (B := H - u + (2 * H + 1) * k) ?_ (by positivity) (by linarith) (by linarith)
      (by linarith) _ ?_
    · push_cast; linear_combination ((u : ℤ) * (1 + h)) * he + (1 + (h : ℤ)) * hh'
    · rw [hs]
      constructor
      · intro hlt
        by_contra hne
        have : (1 : ℤ) ≤ k := by omega
        nlinarith [show (0 : ℤ) ≤ u from u.cast_nonneg]
      · rintro rfl
        simp
        linarith
  refine isPrimitivePattern_of_alternating (H := H) (g := D) (g' := D - 1) hs ?_
    (Or.inl (by omega)) (fun A hA k hk => ?_) (fun A hA => ?_) (fun A hA k hk => ?_)
    (fun A hA => ?_) (fun k hk => ?_) ?_ <;>
    simp only [show D - 1 + 1 = D by omega, show D + 1 + D = 2 * D + 1 by omega]
  · linarith
  · rw [show 1 + A * (2 * D + 1) + k = A * (2 * D + 1) + (k + 1) by ring, ← hf]
    exact hlow A k hA.le hk
  · rw [show 1 + A * (2 * D + 1) + D = A * (2 * D + 1) + (D + 1 + 0) by ring, ← hf,
      hhigh A 0 hA.le (by omega) (fun _ => rfl)]
    rfl
  · rw [show 1 + A * (2 * D + 1) + (D + 1) + k = A * (2 * D + 1) + (D + 1 + (k + 1)) by ring, ← hf,
      hhigh A (k + 1) hA.le (by omega) (by omega), decide_eq_false_iff_not]
    omega
  · rw [show 1 + A * (2 * D + 1) + (D + 1) + (D - 1) = A * (2 * D + 1) + (2 * D + 1) by omega,
      show A * (2 * D + 1) + (2 * D + 1) = (A + 1) * (2 * D + 1) by ring, ← hf]
    exact hzero A hA
  · rw [show 1 + H * (2 * D + 1) + k = H * (2 * D + 1) + (k + 1) by ring, ← hf]
    exact hlow H k le_rfl hk
  · exact if_pos (by omega)

/-- Type V with `d e = h + 1`, `d` odd. -/
theorem isPrimitivePattern_five_add (hd : 3 ≤ d) (he : d * e = h + 1) (hodd : Odd d)
    (hh : 2 ≤ h) : IsPrimitivePattern h (e * (1 - 2 * h)) := by
  obtain ⟨D, rfl⟩ := hodd
  have heh : e < h := by nlinarith
  obtain ⟨E, rfl⟩ : ∃ E, e = E + 1 := ⟨e - 1, by
    rcases e with _ | e
    · simp at he
    · omega⟩
  have hh' : E * (2 * D + 1) + 2 * D = h := by linarith
  have hs : ((E + 1 : ℕ) : ℤ) * (1 - 2 * (h : ℤ)) % h = E + 1 := by
    rw [mul_sub, mul_one, Int.sub_eq_add_neg, ← mul_assoc, ← neg_mul,
      Int.add_mul_emod_self_right]
    push_cast
    exact Int.emod_eq_of_lt (by omega) (by omega)
  set f := withLast (pattern h (((E + 1 : ℕ) : ℤ) * (1 - 2 * (h : ℤ)))) h false with hf
  have hval : ∀ A i, A ≤ E → i ≤ 2 * D → 1 ≤ A * (2 * D + 1) + i → (A = E → i ≤ 2 * D) →
      f (A * (2 * D + 1) + i) = decide (i = D) := fun A i hA hi hj _ => by
    by_cases hend : A = E ∧ i = 2 * D
    · rw [hf, withLast, if_pos (by rw [hend.1, hend.2]; linarith)]
      exact (decide_eq_false (by omega)).symm
    have hB : A + (E + 1) * i < h := by
      rcases Nat.lt_or_ge A E with hA' | hA'
      · nlinarith [Nat.mul_le_mul_left (E + 1) hi]
      · nlinarith [Nat.mul_le_mul_left (E + 1) (show i + 1 ≤ 2 * D by omega)]
    have hjh : A * (2 * D + 1) + i < h := by
      rcases Nat.lt_or_ge A E with hA' | hA'
      · nlinarith [Nat.mul_le_mul_right (2 * D + 1) (show A + 1 ≤ E by omega)]
      · nlinarith [show A = E by omega, show i + 1 ≤ 2 * D by omega]
    zify at he hh' hB heh hA
    have h0i : (0 : ℤ) ≤ (E + 1) * i := by positivity
    rcases Nat.lt_or_ge (h : ℕ) (A + 2 * (E + 1) * i) with hw | hw
    · zify at hw
      have hiD : (D : ℤ) + 1 ≤ i := by
        by_contra hne
        have : (E + 1) * (i : ℤ) ≤ (E + 1) * D :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      have hiD' : (E + 1) * ((D : ℤ) + 1) ≤ (E + 1) * i :=
        mul_le_mul_of_nonneg_left hiD (by positivity)
      refine withLast_pattern hjh (N := -2 * (A : ℤ) - 2) (u := 2 * h - A - 2 * (E + 1) * i)
        (B := A + (E + 1) * i) ?_ (by linarith) (by linarith) (by positivity) (by linarith) _ ?_
      · push_cast; linear_combination ((A : ℤ) * (1 - 2 * h)) * he
      · rw [hs]
        constructor
        · intro hlt
          exfalso
          have h2D : i = 2 * D := by
            by_contra hne
            have : (E + 1) * ((i : ℤ) + 1) ≤ (E + 1) * (2 * D) :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            linarith
          subst h2D
          have : A = E := by push_cast at hlt; zify; linarith
          exact hend ⟨this, rfl⟩
        · rintro rfl
          omega
    · zify at hw
      by_cases hz : (A : ℤ) + 2 * (E + 1) * i = 0
      · exfalso
        have : A = 0 ∧ i = 0 := by
          constructor
          · zify; linarith [show (0 : ℤ) ≤ A from A.cast_nonneg]
          · by_contra hne
            have : (1 : ℤ) * 1 ≤ (E + 1) * i :=
              mul_le_mul (by omega) (by omega) (by norm_num) (by positivity)
            linarith [show (0 : ℤ) ≤ A from A.cast_nonneg]
        simp [this.1, this.2] at hj
      have hpos : 0 < (A : ℤ) + 2 * (E + 1) * i := lt_of_le_of_ne (by positivity) (Ne.symm hz)
      refine withLast_pattern hjh (N := -2 * (A : ℤ) - 1) (u := h - A - 2 * (E + 1) * i)
        (B := A + (E + 1) * i) ?_ (by linarith) (by linarith) (by positivity) (by linarith) _ ?_
      · push_cast; linear_combination ((A : ℤ) * (1 - 2 * h)) * he
      · rw [hs]
        constructor
        · intro hlt
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
          · have : (E + 1) * ((i : ℤ) + 1) ≤ (E + 1) * D :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            linarith
          · have : (E + 1) * ((D : ℤ) + 1) ≤ (E + 1) * i :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            linarith
        · rintro rfl
          linarith
  refine isPrimitivePattern_of_centred (E := E) (g := 2 * D) (a := D - 1) (b := D) hs ?_
    (Or.inl (by omega)) (fun k hk => ?_) ?_ (fun A hA k hk => ?_) (fun A hA => ?_)
    (fun k hk => ?_) <;> (try simp only [show D - 1 + 1 = D by omega])
  · linarith
  · rw [show 1 + k = 0 * (2 * D + 1) + (k + 1) by ring, ← hf,
      hval 0 (k + 1) (by omega) (by omega) (by omega) (by omega), decide_eq_false_iff_not]
    omega
  · rw [show 1 + (D - 1) = 0 * (2 * D + 1) + D by omega, ← hf,
      hval 0 D (by omega) (by omega) (by omega) (by omega), decide_eq_true_iff]
  · rcases Nat.lt_or_ge k D with hk' | hk'
    · rw [show 1 + D + A * (2 * D + 1) + k = A * (2 * D + 1) + (D + 1 + k) by ring, ← hf,
        hval A (D + 1 + k) (by omega) (by omega) (by omega) (by omega), decide_eq_false_iff_not]
      omega
    · rw [show 1 + D + A * (2 * D + 1) + k = (A + 1) * (2 * D + 1) + (k - D) by
        rw [add_mul, one_mul]; omega, ← hf,
        hval (A + 1) (k - D) (by omega) (by omega) (by nlinarith) (by omega),
        decide_eq_false_iff_not]
      omega
  · rw [show 1 + D + A * (2 * D + 1) + 2 * D = (A + 1) * (2 * D + 1) + D by ring, ← hf,
      hval (A + 1) D (by omega) (by omega) (by nlinarith) (by omega), decide_eq_true_iff]
  · rw [show 1 + (D + E * (2 * D + 1)) + k = E * (2 * D + 1) + (D + 1 + k) by ring, ← hf,
      hval E (D + 1 + k) le_rfl (by omega) (by omega) (by omega), decide_eq_false_iff_not]
    omega

/-- Type V with `d e = h - 1`, `d` odd. -/
theorem isPrimitivePattern_five_sub (he : d * e + 1 = h) (hodd : Odd d) (hh : 2 ≤ h) :
    IsPrimitivePattern h (e * (1 + 2 * h)) := by
  obtain ⟨D, rfl⟩ := hodd
  obtain ⟨E, rfl⟩ : ∃ E, e = E + 1 := ⟨e - 1, by
    rcases e with _ | e
    · simp at he; omega
    · omega⟩
  have heh : E + 1 < h := by nlinarith
  have hh' : E * (2 * D + 1) + 2 * D + 2 = h := by linarith
  have hs : ((E + 1 : ℕ) : ℤ) * (1 + 2 * (h : ℤ)) % h = E + 1 := by
    rw [mul_add, mul_one, ← mul_assoc, Int.add_mul_emod_self_right]
    push_cast
    exact Int.emod_eq_of_lt (by omega) (by omega)
  set f := withLast (pattern h (((E + 1 : ℕ) : ℤ) * (1 + 2 * (h : ℤ)))) h false with hf
  have hval : ∀ A i, A ≤ E → i ≤ 2 * D → f (A * (2 * D + 1) + (i + 1)) = decide (i = D) :=
      fun A i hA hi => by
    have hjh : A * (2 * D + 1) + (i + 1) < h := by
      nlinarith [Nat.mul_le_mul_right (2 * D + 1) hA]
    have hB : A + 1 ≤ (E + 1) * (i + 1) := by nlinarith
    have hB' : (E + 1) * (i + 1) ≤ (E + 1) * (2 * D + 1) := Nat.mul_le_mul_left _ (by omega)
    zify at he hh' heh hA hB hB'
    rcases Nat.lt_or_ge i D with hiD | hiD
    · have : (E + 1) * ((i : ℤ) + 1) ≤ (E + 1) * D :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have : ((E : ℤ) + 1) * 1 ≤ (E + 1) * (i + 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      refine withLast_pattern hjh (N := 2 * (A : ℤ)) (u := 2 * (E + 1) * (i + 1) - A)
        (B := (E + 1) * (i + 1) - A) ?_ (by linarith) (by linarith) (by linarith) (by linarith) _ ?_
      · push_cast; linear_combination ((A : ℤ) * (1 + 2 * h)) * he
      · rw [hs]
        exact ⟨fun hlt => by exfalso; linarith, fun h0 => by omega⟩
    · have : (E + 1) * ((D : ℤ) + 1) ≤ (E + 1) * (i + 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      refine withLast_pattern hjh (N := 2 * (A : ℤ) + 1) (u := 2 * (E + 1) * (i + 1) - A - h)
        (B := (E + 1) * (i + 1) - A) ?_ (by linarith) (by linarith) (by linarith) (by linarith) _ ?_
      · push_cast; linear_combination ((A : ℤ) * (1 + 2 * h)) * he
      · rw [hs]
        constructor
        · intro hlt
          by_contra hne
          have : (E + 1) * ((D : ℤ) + 2) ≤ (E + 1) * (i + 1) :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          linarith
        · rintro rfl
          linarith
  refine isPrimitivePattern_of_centred (E := E) (g := 2 * D) (a := D) (b := D + 1) hs ?_
    (Or.inr (by omega)) (fun k hk => ?_) ?_ (fun A hA k hk => ?_) (fun A hA => ?_)
    (fun k hk => ?_)
  · linarith
  · rw [show 1 + k = 0 * (2 * D + 1) + (k + 1) by ring, ← hf, hval 0 k (by omega) (by omega),
      decide_eq_false_iff_not]
    omega
  · rw [show 1 + D = 0 * (2 * D + 1) + (D + 1) by ring, ← hf, hval 0 D (by omega) (by omega),
      decide_eq_true_iff]
  · rcases Nat.lt_or_ge k D with hk' | hk'
    · rw [show 1 + (D + 1) + A * (2 * D + 1) + k = A * (2 * D + 1) + (D + 1 + k + 1) by ring,
        ← hf, hval A (D + 1 + k) (by omega) (by omega), decide_eq_false_iff_not]
      omega
    · rw [show 1 + (D + 1) + A * (2 * D + 1) + k = (A + 1) * (2 * D + 1) + (k - D + 1) by
        rw [add_mul, one_mul]; omega, ← hf,
        hval (A + 1) (k - D) (by omega) (by omega), decide_eq_false_iff_not]
      omega
  · rw [show 1 + (D + 1) + A * (2 * D + 1) + 2 * D = (A + 1) * (2 * D + 1) + (D + 1) by ring,
      ← hf, hval (A + 1) D (by omega) (by omega), decide_eq_true_iff]
  · rcases Nat.lt_or_ge k D with hk' | hk'
    · rw [show 1 + (D + 1 + E * (2 * D + 1)) + k = E * (2 * D + 1) + (D + 1 + k + 1) by ring,
        ← hf, hval E (D + 1 + k) le_rfl (by omega), decide_eq_false_iff_not]
      omega
    · exact if_pos (by linarith [show k = D by omega])

end FarFloer.BergeWords
