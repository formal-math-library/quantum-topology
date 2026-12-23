/-
The characters of a finite cyclic group in `SL₂(ℂ)`.
-/
import Canon.CharacterVariety.Character
import Canon.Lemmas.Matrix.HyperbolicSL2
import Canon.Lemmas.Skein.ChebyshevRoots
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The `SL₂(ℂ)`-characters of a finite cyclic group

For a two-by-two matrix `A` of determinant one the trace of `A ^ k` is the value at `tr A` of the
Chebyshev polynomial `T_k` with `T_0 = 2`, `T_1 = x` (Mathlib's `Polynomial.Chebyshev.C`).  Hence a
character of a cyclic group is determined by its value at a generator, and for a cyclic group of
finite order `m` that value is a solution of `T_m (t) = 2`; conversely each solution is `μ + μ⁻¹`
for an `m`-th root of unity `μ`, the trace of a diagonal representation.

## Main results

* `Matrix.trace_pow_fin_two_eq_eval_C`: `tr (A ^ k) = T_k (tr A)` when `det A = 1`.
* `CharacterVariety.character_pow`: `χ (g ^ k) = T_k (χ g)` for a character `χ`.
* `CharacterVariety.ncard_characterSet_of_isCyclic`: a cyclic group of finite order `m` has
  exactly `m / 2 + 1` characters in `SL₂(ℂ)` (integer division).
-/

open Polynomial

namespace Matrix

/-- For a two-by-two matrix `A` of determinant one over a commutative ring, the trace of `A ^ k`
is the value at `tr A` of the Chebyshev polynomial `T_k` with `T_0 = 2` and `T_1 = x`. -/
theorem trace_pow_fin_two_eq_eval_C {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (h : A.det = 1) (k : ℕ) : (A ^ k).trace = (Chebyshev.C R k).eval A.trace := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [Matrix.trace_one]
    | 1 => simp
    | (k + 2) =>
      rw [trace_pow_add_two_fin_two A h k, ih k (by omega), ih (k + 1) (by omega)]
      have h2 := Chebyshev.C_add_two R (k : ℤ)
      push_cast
      rw [h2]
      simp

end Matrix

namespace CharacterVariety

/-- The value of a character at a power `g ^ k` is the value of the Chebyshev polynomial `T_k` at
its value at `g`. -/
theorem character_pow {G : Type*} [Group G] (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (g : G) (k : ℕ) : character ρ (g ^ k) = (Chebyshev.C ℂ k).eval (character ρ g) := by
  unfold character
  rw [map_pow, Matrix.SpecialLinearGroup.coe_pow]
  exact Matrix.trace_pow_fin_two_eq_eval_C _ (ρ g).2 k

/-- A finite cyclic group of order `m` has exactly `m / 2 + 1` characters in `SL₂(ℂ)` (integer
division): a character is determined by its value at a generator, and the values that occur are
the numbers `μ + μ⁻¹` for the `m`-th roots of unity `μ`. -/
theorem ncard_characterSet_of_isCyclic (G : Type*) [Group G] [IsCyclic G] [Finite G] :
    (characterSet G).ncard = Nat.card G / 2 + 1 := by
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
  have hm : orderOf g₀ = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have hpow : ∀ g : G, ∃ k : ℕ, g₀ ^ k = g := fun g =>
    ((isOfFinOrder_of_finite g₀).mem_powers_iff_mem_zpowers).2 (hg₀ g)
  have hinj : Set.InjOn (fun χ : G → ℂ => χ g₀) (characterSet G) := by
    rintro _ ⟨ρ, rfl⟩ _ ⟨ρ', rfl⟩ h
    funext g
    obtain ⟨k, rfl⟩ := hpow g
    rw [character_pow, character_pow]
    exact congrArg (fun t => (Chebyshev.C ℂ k).eval t) h
  have himg : (fun χ : G → ℂ => χ g₀) '' characterSet G =
      {t : ℂ | (Chebyshev.C ℂ (Nat.card G)).eval t = 2} := by
    ext t
    constructor
    · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
      show (Chebyshev.C ℂ (Nat.card G)).eval (character ρ g₀) = 2
      rw [← character_pow, ← hm, pow_orderOf_eq_one]
      simp [character]
    · intro ht
      obtain ⟨μ, hμ, rfl⟩ := Chebyshev.exists_add_inv_eq t
      have hμm : μ ^ Nat.card G = 1 :=
        (Chebyshev.eval_C_add_inv_eq_two_mul_iff (k := Nat.card G) (ε := 1) (one_mul 1) hμ).1
          (by simpa using ht)
      let D : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
        ⟨Matrix.diagonal ![μ, μ⁻¹], by simp [hμ]⟩
      have hD : D ^ Nat.card G = 1 := by
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_pow]
        simp only [D, Matrix.diagonal_pow]
        fin_cases i <;> fin_cases j <;> simp [hμm, Matrix.diagonal]
      have hD' : orderOf D ∣ orderOf g₀ := by
        rw [hm]
        exact orderOf_dvd_of_pow_eq_one hD
      refine ⟨_, ⟨monoidHomOfForallMemZpowers hg₀ hD', rfl⟩, ?_⟩
      show character (monoidHomOfForallMemZpowers hg₀ hD') g₀ = _
      unfold character
      rw [monoidHomOfForallMemZpowers_apply_gen]
      simp [D]
  rw [← hinj.ncard_image, himg, Chebyshev.ncard_setOf_eval_C_eq_two _ Nat.card_pos]

end CharacterVariety
