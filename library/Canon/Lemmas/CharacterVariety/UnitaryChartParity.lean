/-
Parity components of a combination of traces of words which vanishes at the unitary solutions
of a relation with a commutator.
-/
import Canon.Lemmas.CharacterVariety.UnitaryChart

/-!
# Parity components of a trace identity at unitary solutions

Let `R₁ [A, B] R₂ = 1` be a relation between matrices of `SU(2)` in which the letters `a₀` and
`b₀` of the handle `(A, B)` do not occur in the words `R₁` and `R₂`.  Changing the sign of `A`
or of `B` gives another unitary solution, and multiplies the trace of a word by a sign given by
the parities of the numbers of letters `a₀` and `b₀` of the word.  So a linear combination of
traces of words which vanishes at all unitary solutions splits into four combinations, one for
each pair of parities, which vanish at all unitary solutions as well.
-/

open Matrix

namespace CharacterVariety

/-- A matrix of `SU(2)` multiplied by a real number of square one is a matrix of `SU(2)`. -/
theorem smul_mem_specialUnitaryGroup_of_sq_eq_one {σ : ℂ} (hσ : σ ^ 2 = 1)
    (hσ' : star σ = σ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ specialUnitaryGroup (Fin 2) ℂ) : σ • M ∈ specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 hM
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · rw [star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm, hσ', ← sq, hσ, one_smul]
    exact mem_unitaryGroup_iff.1 h1
  · rw [det_smul_fin_two, hσ, one_mul, h2]

/-- **Changing the signs of a handle.**  If a combination of traces of words vanishes at the
unitary solutions of the relation `R₁ [A, B] R₂ = 1`, whose words `R₁` and `R₂` do not contain
the letters `a₀` and `b₀` of the handle, then so does the combination in which the trace of
every word is multiplied by `σ` to the number of its letters `a₀` and by `τ` to the number of
its letters `b₀`, for real numbers `σ` and `τ` of square one. -/
theorem sum_pow_mul_pow_mul_trace_listMatrix_eq_zero_of_unitary {α : Type*} [DecidableEq α]
    {a₀ b₀ : α} (hab : a₀ ≠ b₀) (R₁ R₂ : List (α × Bool))
    (hR₁ : ∀ p ∈ R₁, p.1 ≠ a₀ ∧ p.1 ≠ b₀) (hR₂ : ∀ p ∈ R₂, p.1 ≠ a₀ ∧ p.1 ≠ b₀)
    {K : Type*} [Fintype K] (c : K → ℂ) (L : K → List (α × Bool))
    (hU : ∀ U : α → specialUnitaryGroup (Fin 2) ℂ,
      listMatrix (fun a => (U a).1) R₁ *
          ((U a₀).1 * (U b₀).1 * (U a₀).1.adjugate * (U b₀).1.adjugate) *
          listMatrix (fun a => (U a).1) R₂ = 1 →
      ∑ k, c k * (listMatrix (fun a => (U a).1) (L k)).trace = 0)
    {σ τ : ℂ} (hσ : σ ^ 2 = 1) (hσ' : star σ = σ) (hτ : τ ^ 2 = 1) (hτ' : star τ = τ)
    (U : α → specialUnitaryGroup (Fin 2) ℂ)
    (hrel : listMatrix (fun a => (U a).1) R₁ *
          ((U a₀).1 * (U b₀).1 * (U a₀).1.adjugate * (U b₀).1.adjugate) *
          listMatrix (fun a => (U a).1) R₂ = 1) :
    ∑ k, c k * (σ ^ letterCount a₀ (L k) * τ ^ letterCount b₀ (L k) *
      (listMatrix (fun a => (U a).1) (L k)).trace) = 0 := by
  set Y : α → Matrix (Fin 2) (Fin 2) ℂ := fun a => (U a).1 with hY
  have hV : (fun a => ((Function.update (Function.update U a₀
        ⟨σ • (U a₀).1, smul_mem_specialUnitaryGroup_of_sq_eq_one hσ hσ' (U a₀).2⟩) b₀
        ⟨τ • (U b₀).1, smul_mem_specialUnitaryGroup_of_sq_eq_one hτ hτ' (U b₀).2⟩) a).1) =
      Function.update (Function.update Y a₀ (σ • Y a₀)) b₀ (τ • Y b₀) := by
    funext a
    by_cases h1 : a = b₀
    · subst h1
      rw [Function.update_self, Function.update_self]
    · by_cases h2 : a = a₀
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self, Function.update_of_ne h1,
          Function.update_self]
      · rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h2]
  have h := hU (Function.update (Function.update U a₀
      ⟨σ • (U a₀).1, smul_mem_specialUnitaryGroup_of_sq_eq_one hσ hσ' (U a₀).2⟩) b₀
      ⟨τ • (U b₀).1, smul_mem_specialUnitaryGroup_of_sq_eq_one hτ hτ' (U b₀).2⟩) (by
    have e₁ : listMatrix (Function.update (Function.update Y a₀ (σ • Y a₀)) b₀ (τ • Y b₀)) R₁ =
        listMatrix Y R₁ :=
      listMatrix_congr fun q hq => by
        rw [Function.update_of_ne (hR₁ q hq).2, Function.update_of_ne (hR₁ q hq).1]
    have e₂ : listMatrix (Function.update (Function.update Y a₀ (σ • Y a₀)) b₀ (τ • Y b₀)) R₂ =
        listMatrix Y R₂ :=
      listMatrix_congr fun q hq => by
        rw [Function.update_of_ne (hR₂ q hq).2, Function.update_of_ne (hR₂ q hq).1]
    have h1 : σ * τ * σ * τ = 1 := by
      calc σ * τ * σ * τ = σ ^ 2 * τ ^ 2 := by ring
        _ = 1 := by rw [hσ, hτ, one_mul]
    rw [hV, e₁, e₂, Function.update_of_ne hab, Function.update_self, Function.update_self,
      adjugate_smul_fin_two, adjugate_smul_fin_two, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, h1, one_smul]
    exact hrel)
  rw [hV] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [listMatrix_update_update_smul hab, trace_smul, smul_eq_mul]

/-- **Parity components.**  If a combination of traces of words vanishes at the unitary
solutions of the relation `R₁ [A, B] R₂ = 1`, whose words `R₁` and `R₂` do not contain the
letters `a₀` and `b₀` of the handle, then so does its part made of the words with given
parities of the numbers of letters `a₀` and of letters `b₀`. -/
theorem sum_filter_trace_listMatrix_eq_zero_of_unitary {α : Type*} [DecidableEq α] {a₀ b₀ : α}
    (hab : a₀ ≠ b₀) (R₁ R₂ : List (α × Bool))
    (hR₁ : ∀ p ∈ R₁, p.1 ≠ a₀ ∧ p.1 ≠ b₀) (hR₂ : ∀ p ∈ R₂, p.1 ≠ a₀ ∧ p.1 ≠ b₀)
    {K : Type*} [Fintype K] (c : K → ℂ) (L : K → List (α × Bool))
    (hU : ∀ U : α → specialUnitaryGroup (Fin 2) ℂ,
      listMatrix (fun a => (U a).1) R₁ *
          ((U a₀).1 * (U b₀).1 * (U a₀).1.adjugate * (U b₀).1.adjugate) *
          listMatrix (fun a => (U a).1) R₂ = 1 →
      ∑ k, c k * (listMatrix (fun a => (U a).1) (L k)).trace = 0)
    {ε₂ ε₁ : ℕ} (h₂ : ε₂ < 2) (h₁ : ε₁ < 2) (U : α → specialUnitaryGroup (Fin 2) ℂ)
    (hrel : listMatrix (fun a => (U a).1) R₁ *
          ((U a₀).1 * (U b₀).1 * (U a₀).1.adjugate * (U b₀).1.adjugate) *
          listMatrix (fun a => (U a).1) R₂ = 1) :
    ∑ k with (letterCount a₀ (L k) % 2, letterCount b₀ (L k) % 2) = (ε₂, ε₁),
      c k * (listMatrix (fun a => (U a).1) (L k)).trace = 0 := by
  have hp : ((1 : ℂ)) ^ 2 = 1 ∧ star (1 : ℂ) = 1 := ⟨by norm_num, by simp⟩
  have hn : ((-1 : ℂ)) ^ 2 = 1 ∧ star (-1 : ℂ) = -1 := ⟨by norm_num, by simp⟩
  have E := fun (σ τ : ℂ) (hσ : σ ^ 2 = 1 ∧ star σ = σ) (hτ : τ ^ 2 = 1 ∧ star τ = τ) =>
    sum_pow_mul_pow_mul_trace_listMatrix_eq_zero_of_unitary hab R₁ R₂ hR₁ hR₂ c L hU hσ.1 hσ.2
      hτ.1 hτ.2 U hrel
  have key : ∀ k : K,
      (if (letterCount a₀ (L k) % 2, letterCount b₀ (L k) % 2) = (ε₂, ε₁) then
        c k * (listMatrix (fun a => (U a).1) (L k)).trace else 0) =
      (1 / 4 : ℂ) *
        (c k * ((1 : ℂ) ^ letterCount a₀ (L k) * (1 : ℂ) ^ letterCount b₀ (L k) *
            (listMatrix (fun a => (U a).1) (L k)).trace) +
          (-1 : ℂ) ^ ε₂ * (c k * ((-1 : ℂ) ^ letterCount a₀ (L k) *
            (1 : ℂ) ^ letterCount b₀ (L k) * (listMatrix (fun a => (U a).1) (L k)).trace)) +
          (-1 : ℂ) ^ ε₁ * (c k * ((1 : ℂ) ^ letterCount a₀ (L k) *
            (-1 : ℂ) ^ letterCount b₀ (L k) * (listMatrix (fun a => (U a).1) (L k)).trace)) +
          (-1 : ℂ) ^ (ε₂ + ε₁) * (c k * ((-1 : ℂ) ^ letterCount a₀ (L k) *
            (-1 : ℂ) ^ letterCount b₀ (L k) *
            (listMatrix (fun a => (U a).1) (L k)).trace))) := by
    intro k
    rw [neg_one_pow_eq_pow_mod_two (n := letterCount a₀ (L k)),
      neg_one_pow_eq_pow_mod_two (n := letterCount b₀ (L k))]
    have ha : letterCount a₀ (L k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hb : letterCount b₀ (L k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    generalize letterCount a₀ (L k) % 2 = x at ha
    generalize letterCount b₀ (L k) % 2 = y at hb
    interval_cases x <;> interval_cases y <;> interval_cases ε₂ <;> interval_cases ε₁ <;>
      simp <;> ring
  rw [Finset.sum_filter, Finset.sum_congr rfl fun k _ => key k, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, E 1 1 hp hp, E (-1) 1 hn hp, E 1 (-1) hp hn,
    E (-1) (-1) hn hn]
  simp

end CharacterVariety
