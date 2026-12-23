import Canon.Data.Int.ModEq.Elementary
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace IntModEqElementarySanity

open Int

/-- `[n − 1]_n` and `[−1]_n` are the same residue class, for
every modulus `n`.
Catalogue: nt-def-residue-class. -/
theorem residueClass_sub_one_eq_neg_one (n : ℤ) :
    residueClass n (n - 1) = residueClass n (-1) := by
  have h : n - 1 ≡ -1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  ext z
  simp only [residueClass, Set.mem_ofPred_eq]
  exact ⟨fun hz => hz.trans h, fun hz => hz.trans h.symm⟩

/-- Characterisation of `nt-def-residue-class`: `[a]_n = a + nℤ = {a + ny : y ∈ ℤ}`.
Catalogue: nt-def-residue-class. -/
theorem residueClass_eq_add_mul (n a : ℤ) :
    residueClass n a = {z | ∃ y, z = a + n * y} := by
  ext z
  simp only [residueClass, Set.mem_ofPred_eq]
  exact ⟨fun h => Int.modEq_iff_add_fac.1 h.symm, fun h => (Int.modEq_iff_add_fac.2 h).symm⟩

/-- Degenerate case of `nt-def-residue-class`: modulo `0` the residue class of `a` is `{a}`.
Catalogue: nt-def-residue-class. -/
theorem residueClass_zero (a : ℤ) : residueClass 0 a = {a} := by
  ext z
  simp only [residueClass, Set.mem_ofPred_eq, Set.mem_singleton_iff, Int.modEq_zero_iff]

/-- Instance and non-instance of `nt-def-residue-class`: `−4 ∈ [1]_5` and `2 ∉ [1]_5`.
Catalogue: nt-def-residue-class. -/
theorem residueClass_five_one : (-4 : ℤ) ∈ residueClass 5 1 ∧ (2 : ℤ) ∉ residueClass 5 1 := by
  simp only [residueClass, Set.mem_ofPred_eq]
  decide

/-- Characterisation for `nt-def-modular-multiplicative-inverse`: `a` has a multiplicative inverse
modulo `n` if and only if `gcd(a, n) = 1` (for every `n : ℤ`).
Catalogue: nt-def-modular-multiplicative-inverse. -/
theorem exists_isModInverse_iff (n a : ℤ) : (∃ z, IsModInverse n a z) ↔ Int.gcd a n = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  simp only [IsModInverse, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨z, k, hk⟩
    exact ⟨z, k, by linear_combination -hk⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u, v, by linear_combination -h⟩

/-- Instances and a non-instance of `nt-def-modular-multiplicative-inverse`: `8` is an inverse of
`2` modulo `15` and `7` is not; `2` is an inverse of `−3` modulo `7`.
Catalogue: nt-def-modular-multiplicative-inverse. -/
theorem isModInverse_examples :
    IsModInverse 15 2 8 ∧ ¬IsModInverse 15 2 7 ∧ IsModInverse 7 (-3) 2 := by
  unfold IsModInverse
  decide

/-- Degenerate case of `nt-def-modular-multiplicative-inverse`: modulo `1` (the zero ring) every
integer is an inverse of every integer, `0` included.
Catalogue: nt-def-modular-multiplicative-inverse. -/
theorem isModInverse_one (a z : ℤ) : IsModInverse 1 a z :=
  Int.modEq_one

/-- Computation for `nt-con-multiplication-by-a-map-on-residues-mod-n` (Shoup's
table modulo `15`): `τ_3(7) = 21 mod 15 = 6`; and with a negative multiplier,
`τ_{−1}(2) = −2 mod 5 = 3`.
Catalogue: nt-con-multiplication-by-a-map-on-residues-mod-n. -/
theorem mulModMap_examples :
    (mulModMap 15 3 7 : ℕ) = 6 ∧ (mulModMap 5 (-1) 2 : ℕ) = 3 := by
  decide

/-- Characterisation of `nt-con-multiplication-by-a-map-on-residues-mod-n`: `τ_a(z) ≡ az (mod n)`.
Catalogue: nt-con-multiplication-by-a-map-on-residues-mod-n. -/
theorem mulModMap_modEq (n : ℕ) (a : ℤ) (z : Fin n) :
    ((mulModMap n a z : ℕ) : ℤ) ≡ a * (z : ℕ) [ZMOD n] := by
  have hn : (0 : ℤ) < n := by have := z.pos; omega
  show (((a * (z : ℕ) % n).toNat : ℕ) : ℤ) ≡ _ [ZMOD n]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
  exact Int.mod_modEq _ _

/-- Characterisation of `nt-con-multiplication-by-a-map-on-residues-mod-n` in its easiest
instances: `τ_2` is a bijection of `I_5` (`gcd(2, 5) = 1`), while `τ_3` is not injective on
`I_15` (`τ_3(0) = τ_3(5) = 0`).
Catalogue: nt-con-multiplication-by-a-map-on-residues-mod-n. -/
theorem mulModMap_bijective_five_not_fifteen :
    Function.Bijective (mulModMap 5 2) ∧ mulModMap 15 3 0 = mulModMap 15 3 5 := by
  decide

/-- The class of `s mod n` in `ℤ/|n|ℤ` is `num · den⁻¹`. -/
theorem intCast_emod (s : ℚ) (n : ℤ) :
    ((s.emod n : ℤ) : ZMod n.natAbs) = (s.num : ZMod n.natAbs) * (s.den : ZMod n.natAbs)⁻¹ := by
  unfold Rat.emod
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).2 (Int.modEq_natAbs.2 (Int.mod_modEq _ n)),
    ZMod.intCast_zmod_cast]

/-- For `n > 0`, `s mod n` lies in `{0, …, n − 1}`. -/
theorem emod_mem_Ico (s : ℚ) {n : ℤ} (hn : 0 < n) : 0 ≤ s.emod n ∧ s.emod n < n :=
  ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩

/-- Test of `nt-def-the-mod-operation-extended-to-rational-numbers`:
for every fraction `b / a` with `gcd(a, n) = 1`, the value `z = (b/a) mod n` satisfies
`az ≡ b (mod n)`; so whichever such fraction represents `s`, the value solves its congruence.
Catalogue: nt-def-the-mod-operation-extended-to-rational-numbers. -/
theorem mul_emod_div_modEq (a b n : ℤ) (h : Int.gcd a n = 1) :
    a * ((b : ℚ) / a).emod n ≡ b [ZMOD n] := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hn : n.natAbs = 1 := by simpa using h
    rw [← Int.modEq_natAbs, hn, Nat.cast_one]
    exact Int.modEq_one
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  set s : ℚ := (b : ℚ) / a with hs
  have hden : (s.den : ℤ) ∣ a := by
    have := Rat.den_dvd b a
    rwa [Rat.divInt_eq_div] at this
  have hcop : Nat.Coprime s.den n.natAbs := by
    have h2 : IsCoprime (s.den : ℤ) n :=
      (Int.isCoprime_iff_gcd_eq_one.2 h).of_isCoprime_of_dvd_left hden
    have h3 := Int.isCoprime_iff_gcd_eq_one.1 h2
    rwa [Int.gcd_eq_natAbs, Int.natAbs_natCast] at h3
  have hsa : s * a = b := by rw [hs]; exact div_mul_cancel₀ _ ha'
  have hq : (s.num : ℚ) * a = b * s.den := by
    rw [← Rat.mul_den_eq_num s, mul_right_comm, hsa]
  have hz : s.num * a = b * (s.den : ℤ) := by exact_mod_cast hq
  have hz' : (s.num : ZMod n.natAbs) * a = b * (s.den : ZMod n.natAbs) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod n.natAbs) hz
  have hu := ZMod.coe_mul_inv_eq_one _ hcop
  rw [← Int.modEq_natAbs, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, intCast_emod]
  calc (a : ZMod n.natAbs) * (s.num * (s.den : ZMod n.natAbs)⁻¹)
      = (s.num * a) * (s.den : ZMod n.natAbs)⁻¹ := by ring
    _ = b * ((s.den : ZMod n.natAbs) * (s.den : ZMod n.natAbs)⁻¹) := by rw [hz', mul_assoc]
    _ = b := by rw [hu, mul_one]

/-- Agreement for `nt-def-the-mod-operation-extended-to-rational-numbers`: on an integer `b` the
extended operation is the integer `b mod n` (`Int.emod`), for every `n`, including `n = 0`
(where it is `b`) and `b < 0`.
Catalogue: nt-def-the-mod-operation-extended-to-rational-numbers. -/
theorem emod_intCast (b n : ℤ) : (b : ℚ).emod n = b % n := by
  have h := mul_emod_div_modEq 1 b n (by simp)
  simp only [Int.cast_one, div_one, one_mul] at h
  calc (b : ℚ).emod n = (b : ℚ).emod n % n := by unfold Rat.emod; rw [Int.emod_emod]
    _ = b % n := h

/-- Computation for `nt-def-the-mod-operation-extended-to-rational-numbers`: `4/3 mod 7 = 6`
(as `3 · 6 ≡ 4 (mod 7)`) and `−1/2 mod 5 = 2` (as `2 · 2 ≡ −1 (mod 5)`).
Catalogue: nt-def-the-mod-operation-extended-to-rational-numbers. -/
theorem emod_examples : ((4 : ℚ) / 3).emod 7 = 6 ∧ ((-1 : ℚ) / 2).emod 5 = 2 := by
  have h1 := mul_emod_div_modEq 3 4 7 (by decide)
  have h2 := mul_emod_div_modEq 2 (-1) 5 (by decide)
  rw [show ((4 : ℤ) : ℚ) / ((3 : ℤ) : ℚ) = 4 / 3 by norm_num] at h1
  rw [show ((-1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) = -1 / 2 by norm_num] at h2
  have r1 := emod_mem_Ico ((4 : ℚ) / 3) (n := 7) (by norm_num)
  have r2 := emod_mem_Ico ((-1 : ℚ) / 2) (n := 5) (by norm_num)
  unfold Int.ModEq at h1 h2
  omega

/-- Characterisation of `nt-not-a-1-mod-n`: when `gcd(a, n) = 1`, `a⁻¹ mod n` is a
multiplicative inverse of `a` modulo `n`.
Catalogue: nt-not-a-1-mod-n. -/
theorem isModInverse_invMod (a n : ℤ) (h : Int.gcd a n = 1) : IsModInverse n a (invMod a n) := by
  have := mul_emod_div_modEq a 1 n h
  rw [Int.cast_one, one_div] at this
  exact this

/-- Computation for `nt-not-a-1-mod-n`: `2⁻¹ mod 15 = 8` and `(−2)⁻¹ mod 15 = 7`.
Catalogue: nt-not-a-1-mod-n. -/
theorem invMod_examples : invMod 2 15 = 8 ∧ invMod (-2) 15 = 7 := by
  have h1 := isModInverse_invMod 2 15 (by decide)
  have h2 := isModInverse_invMod (-2) 15 (by decide)
  have r1 := emod_mem_Ico ((2 : ℤ) : ℚ)⁻¹ (n := 15) (by norm_num)
  have r2 := emod_mem_Ico ((-2 : ℤ) : ℚ)⁻¹ (n := 15) (by norm_num)
  unfold IsModInverse Int.ModEq at h1 h2
  unfold invMod at h1 h2 ⊢
  omega

/-- Degenerate case of `nt-not-a-1-mod-n`: modulo `0` (where `ℤ/0ℤ = ℤ`) the unit `−1` is its own
inverse, `(−1)⁻¹ mod 0 = −1`, not its absolute value.
Catalogue: nt-not-a-1-mod-n. -/
theorem invMod_neg_one_zero : invMod (-1) 0 = -1 := by
  unfold invMod
  rw [show ((-1 : ℤ) : ℚ)⁻¹ = ((-1 : ℤ) : ℚ) by norm_num, emod_intCast]
  exact Int.emod_zero _

end IntModEqElementarySanity
