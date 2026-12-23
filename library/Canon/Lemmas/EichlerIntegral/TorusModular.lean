import Canon.Lemmas.EichlerIntegral.QuantumModular
import Canon.Lemmas.EichlerIntegral.TorusMeanZero

/-!
# Quantum modularity of the Eichler integral of a torus knot

The sign of `T(p, q)` is an even function on `ℤ/2pq` that changes sign under multiplication by a
square root of `1` modulo `4pq`, so the radial values of `∑ n χ(n) exp (2πi τ n² / (4pq))` are
quantum modular of weight `3/2` on `Γ(4pq)`.

* `EichlerIntegral.exists_quantum_modular_torus`.
-/

noncomputable section

open Complex Filter Topology
open scoped MatrixGroups

namespace EichlerIntegral

variable {p q : ℕ}

/-- The sign of `T(p, q)` as a function on `ℤ/2pq`. -/
def torusChar (p q : ℕ) (r : ZMod (2 * p * q)) : ℂ := (torusSign p q r.val : ℂ)

/-- The torus character at a natural number is the sign. -/
theorem torusChar_natCast (p q n : ℕ) : torusChar p q (n : ZMod (2 * p * q)) =
    (torusSign p q n : ℂ) := by
  rw [torusChar, ZMod.val_natCast, (torusSign_periodic p q).map_mod_nat]

/-- The torus character lies in the space of weight three halves for some multiplier. -/
theorem exists_flip_mem_space (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    ∃ u : ℤ, (2 * ((2 * p * q : ℕ) : ℤ)) ∣ u ^ 2 - 1 ∧ torusChar p q ∈ space (2 * p * q) 1 u := by
  obtain ⟨u, hu, h13, h24⟩ := exists_flip hp hq hpq (K := 4 * p * q) (by positivity) ⟨2, by ring⟩
  have hu2 : (2 * ((2 * p * q : ℕ) : ℤ)) ∣ u ^ 2 - 1 := by
    refine (dvd_of_eq ?_).trans (hu.trans (dvd_of_eq (by ring)))
    push_cast
    ring
  refine ⟨u, hu2, ?_⟩
  have : NeZero (2 * p * q) := ⟨by positivity⟩
  have hlt := add_lt_mul_of_coprime hp hq hpq
  set a₁ : ZMod (2 * p * q) := ((p * q - p - q : ℕ) : ZMod (2 * p * q))
  set a₂ : ZMod (2 * p * q) := ((p * q + p + q : ℕ) : ZMod (2 * p * q))
  set a₃ : ZMod (2 * p * q) := ((p * q + q - p : ℕ) : ZMod (2 * p * q))
  set a₄ : ZMod (2 * p * q) := ((p * q + p - q : ℕ) : ZMod (2 * p * q))
  have hu13 : (u : ZMod (2 * p * q)) * a₁ = a₃ := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * p * q)).2 h13
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at this
    exact sub_eq_zero.1 this
  have hu24 : (u : ZMod (2 * p * q)) * a₂ = a₄ := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * p * q)).2 h24
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at this
    exact sub_eq_zero.1 this
  have huu := mul_self_eq_one (M := 2 * p * q) hu2
  have h2pq : 2 * p * q = p * q + p * q := by ring
  have h12 : a₁ + a₂ = 0 := by
    rw [← Nat.cast_add, show p * q - p - q + (p * q + p + q) = 2 * p * q by omega, ZMod.natCast_self]
  have h34 : a₃ + a₄ = 0 := by
    rw [← Nat.cast_add, show p * q + q - p + (p * q + p - q) = 2 * p * q by omega, ZMod.natCast_self]
  have hchar : ∀ r, torusChar p q r = (if r = a₁ then 1 else 0) + (if r = a₂ then 1 else 0) -
      (if r = a₄ then 1 else 0) - (if r = a₃ then (1 : ℂ) else 0) := by
    intro r
    have e : ∀ k, k < 2 * p * q → (r.val % (2 * p * q) = k ↔ r = (k : ZMod (2 * p * q))) := by
      intro k hk
      rw [Nat.mod_eq_of_lt (ZMod.val_lt r)]
      exact ⟨fun h => by rw [← h, ZMod.natCast_zmod_val], fun h => by rw [h, ZMod.val_cast_of_lt hk]⟩
    simp only [torusChar, torusSign, residueInd, e _ (show p * q - p - q < 2 * p * q by omega),
      e _ (show p * q + p + q < 2 * p * q by omega), e _ (show p * q + p - q < 2 * p * q by omega),
      e _ (show p * q + q - p < 2 * p * q by omega), Int.cast_sub, Int.cast_add, apply_ite Int.cast,
      Int.cast_one, Int.cast_zero]
    rfl
  have hneg : ∀ r a b : ZMod (2 * p * q), a + b = 0 → (-r = a ↔ r = b) := fun r a b h => by
    rw [neg_eq_iff_eq_neg, eq_neg_of_add_eq_zero_right h]
  have hflip : ∀ r a b : ZMod (2 * p * q), (u : ZMod (2 * p * q)) * a = b →
      (((u : ZMod (2 * p * q)) * r = b ↔ r = a) ∧ ((u : ZMod (2 * p * q)) * r = a ↔ r = b)) := by
    intro r a b h
    have hinv : ∀ z : ZMod (2 * p * q), (u : ZMod (2 * p * q)) * ((u : ZMod (2 * p * q)) * z) = z :=
      fun z => by rw [← mul_assoc (u : ZMod (2 * p * q)), huu, one_mul]
    refine ⟨⟨fun h' => ?_, fun h' => by rw [h', h]⟩, ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · rw [← hinv r, h', ← h, hinv]
    · rw [← h, ← h', hinv]
    · rw [h', ← h, hinv]
  refine ⟨fun r => ?_, fun r => ?_⟩
  · rw [hchar, hchar]
    simp only [hneg r a₁ a₂ h12, hneg r a₂ a₁ (by rw [add_comm, h12]), hneg r a₃ a₄ h34,
      hneg r a₄ a₃ (by rw [add_comm, h34])]
    ring
  · rw [hchar, hchar]
    simp only [(hflip r a₁ a₃ hu13).1, (hflip r a₁ a₃ hu13).2, (hflip r a₂ a₄ hu24).1,
      (hflip r a₂ a₄ hu24).2]
    ring

/-- **Quantum modularity of weight `3/2`,** with a multiplier system. -/
theorem exists_quantum_modular_torus (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    {f : ℚ → ℂ}
    (hf : ∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign p q n : ℂ) *
      cexp (2 * Real.pi * I * ((x : ℂ) + y * I) * (n : ℂ) ^ 2 / (4 * p * q)))
      (𝓝[>] 0) (𝓝 (f x))) :
    ∃ ε : SL(2, ℤ) → ℂ, (∀ γ, IsOfFinOrder (ε γ)) ∧
      (∀ γ ∈ CongruenceSubgroup.Gamma (4 * p * q), ∃ h : ℝ → ℂ,
        AnalyticOnNhd ℝ h {y | moebDen γ y ≠ 0} ∧ ∀ x : ℚ, moebDen γ x ≠ 0 →
          f x - ε γ * halfWeight γ (x : ℂ) ^ 3 * f (moeb γ x) = h x) ∧
      ∀ A ∈ CongruenceSubgroup.Gamma (4 * p * q), ∀ B ∈ CongruenceSubgroup.Gamma (4 * p * q),
        ∀ x : ℝ, moebDen B x ≠ 0 → moebDen (A * B) x ≠ 0 →
          ε (A * B) * halfWeight (A * B) (x : ℂ) ^ 3 =
            ε A * ε B * halfWeight A ((moeb B x : ℝ) : ℂ) ^ 3 * halfWeight B (x : ℂ) ^ 3 := by
  have : NeZero (2 * p * q) := ⟨by positivity⟩
  obtain ⟨u, hu, hmem⟩ := exists_flip_mem_space hp hq hpq
  have hseries : ∀ τ : ℂ, series 1 (torusChar p q) τ = ∑' n : ℕ, (n : ℂ) *
      (torusSign p q n : ℂ) * cexp (2 * Real.pi * I * τ * (n : ℂ) ^ 2 / (4 * p * q)) := by
    intro τ
    refine tsum_congr fun n => ?_
    rw [pow_one, torusChar_natCast]
    congr 2
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
    ring
  have h := exists_quantum_modular (j := 1) le_rfl (by rw [mul_assoc]; exact even_two_mul _) hu hmem
    (f := f) fun x => by simpa [hseries] using hf x
  rw [show 2 * (2 * p * q) = 4 * p * q by ring] at h
  obtain ⟨ε, hε, hmod, hlaw⟩ := h
  refine ⟨ε, hε, hmod, hlaw fun h0 => ?_⟩
  -- the sign of `T(p, q)` is `1` at `pq - p - q`
  have h1 := congrFun h0 ((p * q - p - q : ℕ) : ZMod (2 * p * q))
  rw [torusChar_natCast, Pi.zero_apply, Int.cast_eq_zero] at h1
  have hlt := add_lt_mul_of_coprime hp hq hpq
  have h2pq : 2 * p * q = p * q + p * q := by ring
  rw [torusSign] at h1
  simp only [residueInd, Nat.mod_eq_of_lt (show p * q - p - q < 2 * p * q by omega)] at h1
  split_ifs at h1 <;> omega

end EichlerIntegral
