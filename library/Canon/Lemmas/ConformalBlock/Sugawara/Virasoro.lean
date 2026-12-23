/-
The Virasoro relations of the Segal-Sugawara operators.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.Modes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Virasoro relations of the Segal–Sugawara operators

For smooth currents of level `ℓ` whose Casimir acts on the Lie algebra by `2h`, with `ℓ + h ≠ 0`,
the operators `L n = T n / 2(ℓ + h)` satisfy `[L n, J m x] = -m J (n + m) x` and the Virasoro
relations with central charge `ℓ d / (ℓ + h)`, where `d` is the dimension.

## Main definitions

* `LieAlgebra.Currents.sugawara`: the operator `L n`.

## Main results

* `LieAlgebra.Currents.sugawara_commutator`: the commutators with the currents.
* `LieAlgebra.Currents.sugawara_virasoro`: the Virasoro relations.
* `LieAlgebra.Currents.sugawara_zero_apply`: `L 0` on a vector killed by the positive modes.
-/

open Module Finset

noncomputable section

namespace LieAlgebra

variable {k : Type*} [Field k]

/-- Sums of the positive integers and of their squares in a window round `0`. -/
theorem sum_Icc_ite_pos {a : ℤ} (ha : a ≤ 0) : ∀ c : ℤ, 0 ≤ c →
    2 * ∑ p ∈ Icc a c, (if 0 < p then (p : k) else 0) = (c : k) * (c + 1) ∧
      6 * ∑ p ∈ Icc a c, (p : k) * (if 0 < p then (p : k) else 0) =
        (c : k) * (c + 1) * (2 * c + 1) := by
  intro c hc
  induction c, hc using Int.leInduction with
  | base =>
    have h0 : ∀ p ∈ Icc a 0, (if 0 < p then (p : k) else 0) = 0 := fun p hp =>
      if_neg (not_lt.2 (mem_Icc.1 hp).2)
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun p hp => by rw [h0 p hp, mul_zero]]
    simp
  | succ c hc ih =>
    have hins : Icc a (c + 1) = insert (c + 1) (Icc a c) := by ext p; simp; omega
    rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp), if_pos (by omega)]
    push_cast
    exact ⟨by linear_combination ih.1, by linear_combination ih.2⟩

namespace Currents

variable [CharZero k] {g M : Type*} [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]
  {κ : LinearMap.BilinForm k g} {ℓ h : k} (J : Currents κ ℓ M)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate) (b : Basis ι k g)
  (hs : κ.IsSymm)

/-- The commutator with a product of two modes of the unnormalised operator. -/
theorem sugawaraSum_commutator_pairMode (hi : κ.lieInvariant g)
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκ b i, y⁆⁆ = (2 * h) • y) (m p q : ℤ) :
    J.sugawaraSum hκ b hs m * J.pairMode hκ b p q - J.pairMode hκ b p q * J.sugawaraSum hκ b hs m =
      (-(2 * (ℓ + h))) •
        ((p : k) • J.pairMode hκ b (m + p) q + (q : k) • J.pairMode hκ b p (m + q)) := by
  have hT := J.sugawaraSum_commutator hκ b hs hi hcas m
  simp only [pairMode, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum,
    ← Finset.sum_add_distrib, smul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ T u w : Module.End k M,
      T * (u * w) - u * w * T = (T * u - u * T) * w + u * (T * w - w * T) := fun T u w => by
    noncomm_ring
  rw [key, hT, hT, smul_mul_assoc, mul_smul_comm]
  module

/-- **The commutator of two unnormalised Sugawara operators.** -/
theorem sugawaraSum_commutator_sugawaraSum (hi : κ.lieInvariant g)
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκ b i, y⁆⁆ = (2 * h) • y) (m n : ℤ) :
    J.sugawaraSum hκ b hs m * J.sugawaraSum hκ b hs n -
        J.sugawaraSum hκ b hs n * J.sugawaraSum hκ b hs m =
      (2 * (ℓ + h)) • (((m - n : ℤ) : k) • J.sugawaraSum hκ b hs (m + n) +
        (if m + n = 0 then ℓ * Fintype.card ι * ((m ^ 3 - m : ℤ) : k) / 6 else 0) • 1) := by
  refine LinearMap.ext fun v => ?_
  set T := J.sugawaraSum hκ b hs
  set e : k := 2 * (ℓ + h)
  obtain ⟨N₁, hN₁, hv₁⟩ := J.exists_bound v
  obtain ⟨N₂, -, hv₂⟩ := J.exists_bound (T m v)
  set N := max N₁ N₂
  have hN : 0 ≤ N := hN₁.trans (le_max_left _ _)
  have hv : ∀ q, N ≤ q → ∀ y, J.mode q y v = 0 :=
    fun q hq => hv₁ q ((le_max_left _ _).trans hq)
  have hw : ∀ q, N ≤ q → ∀ y, J.mode q y (T m v) = 0 :=
    fun q hq => hv₂ q ((le_max_right _ _).trans hq)
  set a := -(|n| + 2 * |m| + N + 1) with ha
  set c := |n| + 2 * |m| + N + 1 with hc
  have hn1 := le_abs_self n
  have hn2 := neg_abs_le n
  have hm1 := le_abs_self m
  have hm2 := neg_abs_le m
  set F : ℤ → M := fun p => J.orderedPair hκ b (m + n) p v
  set χ : ℤ → k := fun p => orderConstant ι ℓ (m + n) p
  set G : ℤ → M := fun p => ((p - m : ℤ) : k) • F p
  have hterm : ∀ p, T m (J.orderedPair hκ b n p v) - J.orderedPair hκ b n p (T m v) =
      (-e) • (G (p + m) + ((n - p : ℤ) : k) • F p) +
        ((-e) * ((p : k) * χ (p + m) + ((n - p : ℤ) : k) * χ p)) • v := fun p => by
    have h := LinearMap.congr_fun
      (J.sugawaraSum_commutator_pairMode hκ b hs hi hcas m p (n - p)) v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.add_apply] at h
    rw [orderedPair, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_sub, map_smul,
      sub_sub_sub_cancel_right, h]
    have e1 : J.pairMode hκ b (m + p) (n - p) v = F (p + m) + χ (p + m) • v := by
      rw [show n - p = (m + n) - (p + m) by ring, add_comm m p, J.pairMode_eq_orderedPair]
      simp [F, χ]
    have e2 : J.pairMode hκ b p (m + (n - p)) v = F p + χ p • v := by
      rw [show m + (n - p) = (m + n) - p by ring, J.pairMode_eq_orderedPair]
      simp [F, χ]
    rw [e1, e2]
    simp only [G, add_sub_cancel_right]
    module
  have hF : ∀ p, p ≤ m + n - N ∨ N ≤ p → F p = 0 := fun p hp =>
    J.orderedPair_apply_eq_zero hκ b hs hN hv hp
  have hG : ∑ p ∈ Icc a c, G (p + m) = ∑ p ∈ Icc a c, G p := by
    rw [sum_Icc_add G 0 (a₀ := m + n - N) (b₀ := N)
      (fun p hp => by simp [G, hF p (Or.inl hp.le)])
      (fun p hp => by simp [G, hF p (Or.inr hp.le)]) m (by omega) (by omega) (by omega),
      zsmul_zero, add_zero]
  have hscal : ∑ p ∈ Icc a c, ((p : k) * χ (p + m) + ((n - p : ℤ) : k) * χ p) =
      -(if m + n = 0 then ℓ * Fintype.card ι * ((m ^ 3 - m : ℤ) : k) / 6 else 0) := by
    by_cases hmn : m + n = 0
    · obtain rfl : n = -m := by omega
      set d : k := ℓ * Fintype.card ι
      have hχ : ∀ p, χ p = (if 0 < p then (p : k) else 0) * d := fun p => by
        simp only [χ, orderConstant, hmn, true_and]
        split_ifs <;> ring
      have hshift : ∑ p ∈ Icc a c, (p : k) * χ (p + m) =
          ∑ p ∈ Icc (a + m) (c + m), ((p - m : ℤ) : k) * χ p := by
        refine Finset.sum_nbij' (fun p => p + m) (fun p => p - m) ?_ ?_ (fun p _ => by ring)
          (fun p _ => by ring) fun p _ => by rw [add_sub_cancel_right]
        · intro p hp
          simp only [mem_Icc] at hp ⊢
          omega
        · intro p hp
          simp only [mem_Icc] at hp ⊢
          omega
      rw [Finset.sum_add_distrib, hshift, if_pos hmn]
      have s1 := sum_Icc_ite_pos (k := k) (a := a + m) (by omega) (c + m) (by omega)
      have s2 := sum_Icc_ite_pos (k := k) (a := a) (by omega) c (by omega)
      have r1 : ∑ p ∈ Icc (a + m) (c + m), ((p - m : ℤ) : k) * χ p =
          d * ∑ p ∈ Icc (a + m) (c + m), (p : k) * (if 0 < p then (p : k) else 0) -
            d * (m : k) * ∑ p ∈ Icc (a + m) (c + m), (if 0 < p then (p : k) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by rw [hχ]; push_cast; ring
      have r2 : ∑ p ∈ Icc a c, ((-m - p : ℤ) : k) * χ p =
          -(d * (m : k) * ∑ p ∈ Icc a c, (if 0 < p then (p : k) else 0)) -
            d * ∑ p ∈ Icc a c, (p : k) * (if 0 < p then (p : k) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by rw [hχ]; push_cast; ring
      rw [r1, r2]
      obtain ⟨s11, s12⟩ := s1
      obtain ⟨s21, s22⟩ := s2
      push_cast at s11 s12 ⊢
      linear_combination (d / 6) * s12 - (d * (m : k) / 2) * s11 -
        (d * (m : k) / 2) * s21 - (d / 6) * s22
    · simp [χ, orderConstant, hmn]
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    J.sugawaraSum_apply_eq_sum hκ b hs n hN hv (a := a) (c := c) (by omega) (by omega),
    J.sugawaraSum_apply_eq_sum hκ b hs n hN hw (a := a) (c := c) (by omega) (by omega),
    map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ => hterm p,
    Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, hG,
    ← Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, hscal, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply,
    J.sugawaraSum_apply_eq_sum hκ b hs (m + n) hN hv (a := a) (c := c) (by omega) (by omega)]
  have hsum : ∑ p ∈ Icc a c, (G p + ((n - p : ℤ) : k) • F p) =
      (-((m - n : ℤ) : k)) • ∑ p ∈ Icc a c, F p := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [G, ← add_smul]
    congr 1
    push_cast
    ring
  rw [hsum]
  module

/-- The Segal–Sugawara operator `L n`. -/
def sugawara (h : k) (n : ℤ) : Module.End k M :=
  (2 * (ℓ + h))⁻¹ • J.sugawaraSum hκ b hs n

/-- **The Sugawara operators act on the currents as vector fields**:
`[L n, J m x] = -m J (n + m) x`. -/
theorem sugawara_commutator (hi : κ.lieInvariant g)
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκ b i, y⁆⁆ = (2 * h) • y) (hℓ : ℓ + h ≠ 0)
    (n m : ℤ) (x : g) :
    J.sugawara hκ b hs h n * J.mode m x - J.mode m x * J.sugawara hκ b hs h n =
      (-(m : k)) • J.mode (n + m) x := by
  rw [sugawara, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    J.sugawaraSum_commutator hκ b hs hi hcas, smul_smul]
  congr 1
  field_simp

/-- **The Virasoro relations of the Sugawara operators**, of central charge `ℓ d / (ℓ + h)`. -/
theorem sugawara_virasoro (hi : κ.lieInvariant g)
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκ b i, y⁆⁆ = (2 * h) • y) (hℓ : ℓ + h ≠ 0)
    (m n : ℤ) :
    J.sugawara hκ b hs h m * J.sugawara hκ b hs h n -
        J.sugawara hκ b hs h n * J.sugawara hκ b hs h m =
      ((m - n : ℤ) : k) • J.sugawara hκ b hs h (m + n) +
        (if m + n = 0 then ℓ * Fintype.card ι / (ℓ + h) / 12 * ((m ^ 3 - m : ℤ) : k) else 0) •
          1 := by
  simp only [sugawara, smul_mul_smul_comm, ← smul_sub,
    J.sugawaraSum_commutator_sugawaraSum hκ b hs hi hcas, smul_smul, smul_add]
  have h2 : (2 * (ℓ + h)) ≠ 0 := mul_ne_zero two_ne_zero hℓ
  congr 2
  · field_simp
  · split_ifs <;> field_simp <;> ring

/-- Each vector is killed by all but finitely many operators of positive index. -/
theorem exists_sugawara_apply_eq_zero (v : M) :
    ∃ N : ℤ, ∀ n, N < n → J.sugawara hκ b hs h n v = 0 := by
  obtain ⟨N, hN, hv⟩ := J.exists_bound v
  refine ⟨2 * N, fun n hn => ?_⟩
  rw [sugawara, LinearMap.smul_apply, J.sugawaraSum_apply_eq_sum hκ b hs n hN hv le_rfl le_rfl,
    Icc_eq_empty (by omega), Finset.sum_empty, smul_zero]

/-- On a vector killed by the positive modes the operators of positive index vanish. -/
theorem sugawara_apply_eq_zero {v : M} (hv : ∀ m, 0 < m → ∀ x, J.mode m x v = 0) {n : ℤ}
    (hn : 0 < n) : J.sugawara hκ b hs h n v = 0 := by
  have hv' : ∀ m, 1 ≤ m → ∀ x, J.mode m x v = 0 := fun m hm => hv m hm
  rw [sugawara, LinearMap.smul_apply,
    J.sugawaraSum_apply_eq_sum hκ b hs n zero_le_one hv' le_rfl le_rfl,
    Finset.sum_eq_zero fun p hp => ?_, smul_zero]
  exact J.orderedPair_apply_eq_zero hκ b hs zero_le_one hv' (by omega)

/-- On a vector killed by the positive modes `L 0` is the Casimir divided by `2(ℓ + h)`. -/
theorem sugawara_zero_apply {v : M} (hv : ∀ m, 0 < m → ∀ x, J.mode m x v = 0) :
    J.sugawara hκ b hs h 0 v =
      (2 * (ℓ + h))⁻¹ • ∑ i, J.mode 0 (b i) (J.mode 0 (κ.dualBasis hκ b i) v) := by
  have hv' : ∀ m, 1 ≤ m → ∀ x, J.mode m x v = 0 := fun m hm => hv m hm
  rw [sugawara, LinearMap.smul_apply,
    J.sugawaraSum_apply_eq_sum hκ b hs 0 zero_le_one hv' le_rfl le_rfl,
    Finset.sum_eq_single (0 : ℤ) (fun p hp hp0 => J.orderedPair_apply_eq_zero hκ b hs zero_le_one
      hv' (by omega)) (by simp)]
  simp [orderedPair, orderConstant, pairMode, LinearMap.sum_apply]

end Currents

end LieAlgebra
