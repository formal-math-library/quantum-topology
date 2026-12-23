/-
The genus two Macdonald polynomials as rescaled eigenvectors.
-/
import Canon.DAHA.GenusTwo.Macdonald
import Canon.Lemmas.DAHA.GenusTwo.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The Macdonald family

The eigenvector of given excesses, rescaled by one product of bracket ratios for each label,
satisfies the Pieri rules with the coefficients of Arthamonov and Shakirov. The rescaling needs
one bracket beyond genericity to be non-zero, that at `(-1, 2)`, which cancels in the
coefficients.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {u w : Kˣ}

/-- The bracket at doubled arguments is a ratio of brackets. -/
theorem bracket_two_mul (u w : Kˣ) (n m : ℤ) :
    bracket u w (2 * n) (2 * m) = qtBracket ((u : K) ^ 2) ((w : K) ^ 2) n m /
      qtBracket ((u : K) ^ 2) ((w : K) ^ 2) 1 0 := by
  have e : ∀ (v : K) (i : ℤ), v ^ (2 * i) = (v ^ 2) ^ i := fun v i => by
    rw [zpow_mul, zpow_ofNat]
  simp [bracket, qtBracket, e, zpow_neg, zpow_ofNat]
  ring

/-- The rescaling factor of one label. -/
def labelFactor (u w : Kˣ) (j : ℤ) : K :=
  ∏ i ∈ Finset.range j.toNat, qtBracket ((u : K) ^ 2) ((w : K) ^ 2) i 2 /
    qtBracket ((u : K) ^ 2) ((w : K) ^ 2) i 1

/-- The rescaling factor grows by a ratio of brackets. -/
theorem labelFactor_succ (u w : Kˣ) {j : ℤ} (hj : 0 ≤ j) :
    labelFactor u w (j + 1) = labelFactor u w j * (qtBracket ((u : K) ^ 2) ((w : K) ^ 2) j 2 /
      qtBracket ((u : K) ^ 2) ((w : K) ^ 2) j 1) := by
  lift j to ℕ using hj
  rw [labelFactor, labelFactor, show ((j : ℤ) + 1).toNat = j + 1 by omega, Finset.prod_range_succ,
    Int.toNat_natCast]

/-- The rescaling factor does not vanish. -/
theorem labelFactor_ne_zero (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (j : ℤ) :
    labelFactor u w j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero
    (h.bracket_ne_zero i 2 (by omega) (by omega) (by omega))
    (h.bracket_one_ne_zero (by omega))

/-- The four Pieri coefficients, rescaled, are the four coefficients of a rule in excesses. -/
theorem pieriCoefficient_rescale (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    pieriCoefficient u w 1 1 (y + z) (x + z) (x + y) *
        (labelFactor u w (y + z + 1) * labelFactor u w (x + z + 1)) =
      raiseCoeff ((u : K) ^ 2) ((w : K) ^ 2) x y z *
        (labelFactor u w (y + z) * labelFactor u w (x + z)) ∧
    pieriCoefficient u w (-1) 1 (y + z) (x + z) (x + y) *
        (labelFactor u w (y + z - 1) * labelFactor u w (x + z + 1)) =
      shiftCoeff ((u : K) ^ 2) ((w : K) ^ 2) x y z *
        (labelFactor u w (y + z) * labelFactor u w (x + z)) ∧
    pieriCoefficient u w 1 (-1) (y + z) (x + z) (x + y) *
        (labelFactor u w (y + z + 1) * labelFactor u w (x + z - 1)) =
      shiftCoeff ((u : K) ^ 2) ((w : K) ^ 2) y x z *
        (labelFactor u w (y + z) * labelFactor u w (x + z)) ∧
    pieriCoefficient u w (-1) (-1) (y + z) (x + z) (x + y) *
        (labelFactor u w (y + z - 1) * labelFactor u w (x + z - 1)) =
      lowerCoeff ((u : K) ^ 2) ((w : K) ^ 2) x y z *
        (labelFactor u w (y + z) * labelFactor u w (x + z)) := by
  have hd : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) 1 0 ≠ 0 :=
    h.bracket_ne_zero 1 0 zero_le_one le_rfl (by omega)
  have two : ∀ j, -1 ≤ j → qtBracket ((u : K) ^ 2) ((w : K) ^ 2) j 2 ≠ 0 := fun j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · exact h₂
    · exact h.bracket_ne_zero _ _ (by omega) (by omega) (by omega)
  have neg : ∀ n m, qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-n) (-m) =
      -qtBracket ((u : K) ^ 2) ((w : K) ^ 2) n m := fun n m => by
    simp [qtBracket, zpow_neg, mul_comm]
  have B := bracket_two_mul u w
  have hP := h.bracket_one_ne_zero (n := y + z) (by omega)
  have hQ := h.bracket_one_ne_zero (n := x + z) (by omega)
  have hP₂ := two (y + z) (by omega)
  have hQ₂ := two (x + z) (by omega)
  have hP₂' := two (y + z - 1) (by omega)
  have hQ₂' := two (x + z - 1) (by omega)
  have down : ∀ j, 0 < j → labelFactor u w j = labelFactor u w (j - 1) *
      (qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (j - 1) 2 /
        qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (j - 1) 1) := fun j hj => by
    simpa using labelFactor_succ u w (show 0 ≤ j - 1 by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pieriCoefficient]
    rw [show (1 : ℤ) * (y + z) + 1 * (x + z) + (x + y) = 2 * (x + y + z) by ring,
      show (1 : ℤ) * (y + z) + 1 * (x + z) - (x + y) = 2 * z by ring,
      show (1 : ℤ) + 1 + 2 = 2 * 2 by rfl, show (1 : ℤ) + 1 = 2 * 1 by rfl,
      show (1 : ℤ) + 3 = 2 * 2 by rfl, show (4 : ℤ) = 2 * 2 by rfl]
    simp only [B, labelFactor_succ u w (show 0 ≤ y + z by omega),
      labelFactor_succ u w (show 0 ≤ x + z by omega), raiseCoeff, pieriDen]
    push_cast
    field_simp
  · rcases (show y = 0 ∨ 1 ≤ y by omega) with rfl | hy'
    · simp only [pieriCoefficient]
      rw [show (-1 : ℤ) * (0 + z) + 1 * (x + z) - (x + 0) = 2 * 0 by ring,
        show (-1 : ℤ) + 1 = 2 * 0 by rfl]
      simp only [B, qtBracket_zero_zero, shiftCoeff_zero]
      simp
    simp only [pieriCoefficient]
    rw [show (-1 : ℤ) * (y + z) + 1 * (x + z) + (x + y) = 2 * x by ring,
      show (-1 : ℤ) * (y + z) + 1 * (x + z) - (x + y) = 2 * -y by ring,
      show (-1 : ℤ) + 1 + 2 = 2 * 1 by rfl, show (-1 : ℤ) + 1 = 2 * -0 by rfl,
      show (-1 : ℤ) + 3 = 2 * 1 by rfl, show (1 : ℤ) + 3 = 2 * 2 by rfl,
      show (4 : ℤ) = 2 * 2 by rfl]
    have hP' := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
    simp only [B, neg, down (y + z) (by omega), labelFactor_succ u w (show 0 ≤ x + z by omega),
      shiftCoeff, pieriDen]
    push_cast
    field_simp
  · rcases (show x = 0 ∨ 1 ≤ x by omega) with rfl | hx'
    · simp only [pieriCoefficient]
      rw [show (1 : ℤ) * (y + z) + -1 * (0 + z) - (0 + y) = 2 * 0 by ring,
        show (1 : ℤ) + -1 = 2 * 0 by rfl]
      simp only [B, qtBracket_zero_zero, shiftCoeff_zero]
      simp
    simp only [pieriCoefficient]
    rw [show (1 : ℤ) * (y + z) + -1 * (x + z) + (x + y) = 2 * y by ring,
      show (1 : ℤ) * (y + z) + -1 * (x + z) - (x + y) = 2 * -x by ring,
      show (1 : ℤ) + -1 + 2 = 2 * 1 by rfl, show (1 : ℤ) + -1 = 2 * -0 by rfl,
      show (-1 : ℤ) + 3 = 2 * 1 by rfl, show (1 : ℤ) + 3 = 2 * 2 by rfl,
      show (4 : ℤ) = 2 * 2 by rfl]
    have hQ' := h.bracket_one_ne_zero (n := x + z - 1) (by omega)
    simp only [B, neg, down (x + z) (by omega), labelFactor_succ u w (show 0 ≤ y + z by omega),
      shiftCoeff, pieriDen]
    push_cast
    field_simp
  · rcases (show z = 0 ∨ 1 ≤ z by omega) with rfl | hz'
    · simp only [pieriCoefficient]
      rw [show (-1 : ℤ) * (y + 0) + -1 * (x + 0) + (x + y) = 2 * 0 by ring,
        show (-1 : ℤ) + -1 + 2 = 2 * 0 by rfl]
      simp only [B, qtBracket_zero_zero, lowerCoeff_zero]
      simp
    simp only [pieriCoefficient]
    rw [show (-1 : ℤ) * (y + z) + -1 * (x + z) + (x + y) = 2 * -z by ring,
      show (-1 : ℤ) * (y + z) + -1 * (x + z) - (x + y) = 2 * -(x + y + z) by ring,
      show (-1 : ℤ) + -1 + 2 = 2 * -0 by rfl, show (-1 : ℤ) + -1 = 2 * -1 by rfl,
      show (-1 : ℤ) + 3 = 2 * 1 by rfl, show (4 : ℤ) = 2 * 2 by rfl]
    have hP' := h.bracket_one_ne_zero (n := y + z - 1) (by omega)
    have hQ' := h.bracket_one_ne_zero (n := x + z - 1) (by omega)
    simp only [B, neg, down (y + z) (by omega), down (x + z) (by omega), lowerCoeff, pieriDen]
    push_cast
    field_simp

/-- The genus two Macdonald polynomial of a triple of labels. -/
def macdonaldElement (u w : Kˣ) (j : Fin 3 → ℤ) : symmetricPolynomials K :=
  if Even (j 0 + j 1 + j 2) then
    (labelFactor u w (j 0) * labelFactor u w (j 1) * labelFactor u w (j 2)) •
      eigenElement u w ((j 1 + j 2 - j 0) / 2) ((j 0 + j 2 - j 1) / 2) ((j 0 + j 1 - j 2) / 2)
  else 0

variable [CharZero K]

omit [CharZero K] in
/-- The Macdonald polynomial at labels given by excesses. -/
theorem macdonaldElement_eq (u w : Kˣ) {j : Fin 3 → ℤ} {a b c : ℤ} (h₀ : j 0 = b + c)
    (h₁ : j 1 = a + c) (h₂ : j 2 = a + b) :
    macdonaldElement u w j = (labelFactor u w (b + c) * labelFactor u w (a + c) *
      labelFactor u w (a + b)) • eigenElement u w a b c := by
  rw [macdonaldElement, h₀, h₁, h₂, if_pos ⟨a + b + c, by ring⟩]
  congr 2 <;> omega

/-- Admissible triples are the labels of non-negative excesses. -/
theorem exists_excess {j : Fin 3 → ℤ} (hj : IsAdmissible j) :
    ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ j 0 = b + c ∧ j 1 = a + c ∧ j 2 = a + b := by
  obtain ⟨-, htri, n, hn⟩ := hj
  have t₀ : j 0 ≤ j 1 + j 2 := htri 0
  have t₁ : j 1 ≤ j 2 + j 0 := htri 1
  have t₂ : j 2 ≤ j 0 + j 1 := htri 2
  exact ⟨n - j 0, n - j 1, n - j 2, by omega, by omega, by omega, by omega, by omega, by omega⟩

omit [CharZero K] in
/-- The Macdonald polynomial of a triple that is not admissible is zero. -/
theorem macdonaldElement_eq_zero (u w : Kˣ) {j : Fin 3 → ℤ} (hj : ¬ IsAdmissible j) :
    macdonaldElement u w j = 0 := by
  rw [macdonaldElement]
  split_ifs with he
  · rw [show eigenElement u w ((j 1 + j 2 - j 0) / 2) ((j 0 + j 2 - j 1) / 2)
      ((j 0 + j 1 - j 2) / 2) = 0 from Subtype.ext ?_, smul_zero]
    simp only [eigenElement, eigenVector, eigenPoly]
    rw [if_neg]
    · simp
    · intro hd
      obtain ⟨n, hn⟩ := he
      refine hj ⟨fun k => ?_, fun k => ?_, n, hn⟩ <;> fin_cases k <;> simp <;> omega
  · rfl

/-- The Macdonald elements form a Macdonald family. -/
theorem isMacdonaldFamily_macdonaldElement (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) :
    IsMacdonaldFamily u w (fun j => (macdonaldElement u w j : RatFun K)) := by
  refine ⟨fun j hj => by simp [macdonaldElement_eq_zero u w hj], ?_, fun j hj k => ?_,
    fun j => let ⟨p, _, hp⟩ := (macdonaldElement u w j).2; ⟨p, hp⟩⟩
  · show (macdonaldElement u w 0 : RatFun K) = 1
    rw [macdonaldElement_eq u w (a := 0) (b := 0) (c := 0) rfl rfl rfl]
    simp [labelFactor, eigenElement]
  have frame : ∀ (k : Fin 3) (E : ℤ → ℤ → ℤ → RatFun K) (x y z : ℤ) (f : RatFun K),
      0 ≤ x → 0 ≤ y → 0 ≤ z → j (k + 1) = y + z → j (k + 2) = x + z → j k = x + y →
      (∀ (x y z : ℤ) (i : Fin 3 → ℤ), i (k + 1) = y + z → i (k + 2) = x + z → i k = x + y →
        (macdonaldElement u w i : RatFun K) = (labelFactor u w (y + z) * labelFactor u w (x + z) *
          labelFactor u w (x + y)) • E x y z) →
      f * E x y z = pieriSum ((u : K) ^ 2) ((w : K) ^ 2) E x y z →
      f * (macdonaldElement u w j : RatFun K) =
        ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
          pieriCoefficient u w a b (j (k + 1)) (j (k + 2)) (j k) •
            (macdonaldElement u w (j + Pi.single (k + 1) a + Pi.single (k + 2) b) :
              RatFun K) := by
    intro k E x y z f hx hy hz e₁ e₂ e₀ hE hrule
    have hne : k ≠ k + 1 ∧ k ≠ k + 2 :=
      (by decide : ∀ k : Fin 3, k ≠ k + 1 ∧ k ≠ k + 2) k
    obtain ⟨c₁, c₂, c₃, c₄⟩ := pieriCoefficient_rescale h h₂ hx hy hz
    rw [hE x y z j e₁ e₂ e₀, mul_smul_comm, hrule]
    simp only [Finset.sum_pair (show (1 : ℤ) ≠ -1 by decide)]
    rw [hE x y (z + 1) _ (by simp [e₁]; ring) (by simp [e₂]; ring)
        (by simp [e₀, hne.1, hne.2]),
      hE (x - 1) (y + 1) z _ (by simp [e₁]; ring) (by simp [e₂]; ring)
        (by simp [e₀, hne.1, hne.2]),
      hE (x + 1) (y - 1) z _ (by simp [e₁]; ring) (by simp [e₂]; ring)
        (by simp [e₀, hne.1, hne.2]),
      hE x y (z - 1) _ (by simp [e₁]; ring) (by simp [e₂]; ring)
        (by simp [e₀, hne.1, hne.2])]
    rw [e₁, e₂, e₀]
    simp only [pieriSum]
    rw [show y + (z + 1) = y + z + 1 by ring, show x + (z + 1) = x + z + 1 by ring,
      show y + 1 + z = y + z + 1 by ring, show x - 1 + z = x + z - 1 by ring,
      show x - 1 + (y + 1) = x + y by ring, show y - 1 + z = y + z - 1 by ring,
      show x + 1 + z = x + z + 1 by ring, show x + 1 + (y - 1) = x + y by ring,
      show y + (z - 1) = y + z - 1 by ring, show x + (z - 1) = x + z - 1 by ring]
    set L := labelFactor u w (x + y)
    linear_combination (norm := module) -(c₁ • (L • E x y (z + 1))) -
      c₂ • (L • E (x + 1) (y - 1) z) - c₃ • (L • E (x - 1) (y + 1) z) -
      c₄ • (L • E x y (z - 1))
  obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2'⟩ := exists_excess hj
  have hf := isPieriFamily_eigenVector h
  have hM : ∀ (x y z : ℤ) (i : Fin 3 → ℤ), i 0 = y + z → i 1 = x + z → i 2 = x + y →
      (macdonaldElement u w i : RatFun K) = (labelFactor u w (y + z) * labelFactor u w (x + z) *
        labelFactor u w (x + y)) • eigenVector u w x y z := fun x y z i q₀ q₁ q₂ => by
    rw [macdonaldElement_eq u w q₀ q₁ q₂]; rfl
  fin_cases k
  · refine frame 0 (fun x y z => eigenVector u w z x y) b c a _ hb hc ha (h1.trans (by ring))
      (h2'.trans (by ring)) h0 (fun x y z i q₁ q₂ q₀ => ?_) (hf.one a b c ha hb hc)
    rw [hM z x y i q₀ (q₁.trans (by ring)) (q₂.trans (by ring)), add_comm z x, add_comm z y]
    congr 1
    ring
  · refine frame 1 (fun x y z => eigenVector u w y z x) c a b _ hc ha hb (h2'.trans rfl)
      (h0.trans (by ring)) (h1.trans (by ring)) (fun x y z i q₁ q₂ q₀ => ?_)
      ((hf.two a b c ha hb hc).trans (pieriSum_comm _ _ _ _).symm)
    rw [hM y z x i (q₂.trans (by ring)) (q₀.trans (by ring)) q₁, add_comm z x, add_comm y x]
    congr 1
    ring
  · exact frame 2 (eigenVector u w) a b c _ ha hb hc h0 h1 h2' (fun x y z i q₁ q₂ q₀ =>
      hM x y z i q₁ q₂ q₀) (hf.three a b c ha hb hc)

end GenusTwoDAHA
