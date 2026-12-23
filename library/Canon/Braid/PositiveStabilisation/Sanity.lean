import Canon.Braid.PositiveStabilisation
import Canon.Lemmas.Braid.ExponentSum
import Mathlib.Tactic

/-!
# Tests for the positive Markov moves

Positive Markov moves are Markov moves that add one strand; conjugations and inverse moves are
allowed in an equivalence and are no moves themselves, and a negative stabilisation is neither: the exponent sum less the number of
strands is unchanged by positive moves and is lowered by `2` by a negative one.
-/

namespace Braid

namespace PositiveStabilisationSanity

open BraidGroup

/-- A conjugation joins positively equivalent braids. -/
theorem positiveMarkovEquiv_conj {n : ℕ} (α γ : BraidGroup n) :
    PositiveMarkovEquiv ⟨n, γ⟩ ⟨n, α⁻¹ * γ * α⟩ :=
  .rel _ _ (Or.inl ⟨α, rfl⟩)

/-- The two generators of `B_3` are conjugate, so they are positively equivalent. -/
theorem positiveMarkovEquiv_generators : PositiveMarkovEquiv ⟨3, σ 0⟩ ⟨3, σ 1⟩ := by
  have h := positiveMarkovEquiv_conj (σ (1 : Fin 2) * σ 0 : BraidGroup 3) (σ 0)
  have e : (σ (1 : Fin 2) * σ 0)⁻¹ * σ (0 : Fin 2) * (σ 1 * σ 0) = (σ 1 : BraidGroup 3) := by
    have hb : σ (0 : Fin 2) * σ 1 * σ 0 = (σ 1 * σ 0 * σ 1 : BraidGroup 3) := σ_braid rfl
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, hb]
  rwa [e] at h

/-- Multiplying by the last generator of `B_{n+2}` is a positive move from `B_{n+1}`. -/
theorem positiveMarkovMove_stab {n : ℕ} (γ : BraidGroup (n + 1)) :
    PositiveMarkovMove ⟨n + 1, γ⟩ ⟨n + 2, inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)⟩ :=
  ⟨Fin.last n, rfl, rfl⟩

/-- A positive move adds exactly one strand. -/
theorem fst_of_positiveMarkovMove {x y : Σ n, BraidGroup n} (h : PositiveMarkovMove x y) :
    y.1 = x.1 + 1 := by
  obtain ⟨i, -, rfl⟩ := h
  rfl

/-- Non-example. A destabilisation is the inverse of a positive move and no positive move, though
it joins positively equivalent braids. -/
theorem not_positiveMarkovMove_destab :
    ¬ PositiveMarkovMove ⟨2, σ 0⟩ ⟨1, 1⟩ ∧ PositiveMarkovEquiv ⟨2, σ 0⟩ ⟨1, 1⟩ := by
  refine ⟨fun h => absurd (fst_of_positiveMarkovMove h) (by decide), .symm _ _ (.rel _ _ ?_)⟩
  have h := positiveMarkovMove_stab (n := 0) 1
  rw [map_one, one_mul] at h
  exact Or.inr (Or.inl h)

/-- Non-example. A conjugation is no positive move. -/
theorem not_positiveMarkovMove_conj {n : ℕ} (α γ : BraidGroup n) :
    ¬ PositiveMarkovMove ⟨n, γ⟩ ⟨n, α⁻¹ * γ * α⟩ :=
  fun h => absurd (fst_of_positiveMarkovMove h) (Nat.succ_ne_self n).symm

/-- The permutation of the strands of a braid in `B_3`, for the tests. -/
def perm₃ : BraidGroup 3 →* Equiv.Perm (Fin 3) :=
  lift (fun i => Equiv.swap i.castSucc i.succ) (by decide) (by decide)

/-- Non-example. The new crossing is between the two last strands: `σ₀ σ₀` in `B_3` is no
positive stabilisation of `σ₀` in `B_2`. -/
theorem not_positiveMarkovMove_first_generator :
    ¬ PositiveMarkovMove ⟨2, σ 0⟩ ⟨3, σ 0 * σ 0⟩ := by
  rintro ⟨i, hi, h⟩
  obtain rfl : i = 1 := Fin.ext (by simpa using hi)
  have e := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rw [show inclSucc 2 (σ 0) = (σ 0 : BraidGroup 3) from lift_σ _ _ _ 0] at e
  have := congrArg (fun b => perm₃ b 0) e
  simp [perm₃] at this
  exact absurd this (by decide)

/-- Non-example. The new crossing comes after the braid: `σ₁ σ₀` in `B_3` is no positive
stabilisation of `σ₀` in `B_2`, though it is a conjugate of one. -/
theorem not_positiveMarkovMove_left :
    ¬ PositiveMarkovMove ⟨2, σ 0⟩ ⟨3, σ 1 * σ 0⟩ := by
  rintro ⟨i, hi, h⟩
  obtain rfl : i = 1 := Fin.ext (by simpa using hi)
  have e := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rw [show inclSucc 2 (σ 0) = (σ 0 : BraidGroup 3) from lift_σ _ _ _ 0] at e
  have := congrArg (fun b => perm₃ b 0) e
  simp [perm₃] at this
  exact absurd this (by decide)

/-- A positive move is a Markov move. -/
theorem markovMove_of_positive {x y : Σ n, BraidGroup n} (h : PositiveMarkovMove x y) :
    MarkovMove x y := by
  obtain ⟨i, hi, h⟩ := h
  exact Or.inr (Or.inl ⟨i, hi, Or.inl h⟩)

/-- Positive Markov equivalence is an equivalence relation. -/
theorem positiveMarkovEquiv_equivalence : Equivalence PositiveMarkovEquiv :=
  ⟨fun x => Relation.EqvGen.refl x, fun h => Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- Braids that are positively Markov equivalent are joined by a finite sequence of conjugations,
positive moves and inverse moves, taken forwards. -/
theorem positiveMarkovEquiv_iff_chain {x y : Σ n, BraidGroup n} :
    PositiveMarkovEquiv x y ↔ Relation.ReflTransGen (fun a b =>
      (∃ α : BraidGroup a.1, b = ⟨a.1, α⁻¹ * a.2 * α⟩) ∨ PositiveMarkovMove a b ∨
        PositiveMarkovMove b a) x y := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact .single h
    | refl _ => exact .refl
    | symm a b _ ih =>
      clear * - ih
      induction ih with
      | refl => exact .refl
      | tail _ h ih =>
        refine .head ?_ ih
        rcases h with ⟨α, rfl⟩ | h | h
        · exact Or.inl ⟨α⁻¹, by simp [mul_assoc]⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)

/-- Positively Markov equivalent braids are Markov equivalent. -/
theorem markovEquiv_of_positive {x y : Σ n, BraidGroup n} (h : PositiveMarkovEquiv x y) :
    MarkovEquiv x y := by
  induction h with
  | rel _ _ h =>
    rcases h with h | h | h
    · exact .rel _ _ (Or.inl h)
    · exact .rel _ _ (markovMove_of_positive h)
    · exact .symm _ _ (.rel _ _ (markovMove_of_positive h))
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The inclusion of `B_n` into `B_{n+1}` keeps the exponent sum. -/
theorem exponentSum_inclSucc (n : ℕ) (β : BraidGroup n) :
    exponentSum (n + 1) (inclSucc n β) = exponentSum n β := by
  have h : (exponentSum (n + 1)).comp (inclSucc n) = exponentSum n := by
    ext i
    simp [inclSucc]
  exact DFunLike.congr_fun h β

/-- The exponent sum less the number of strands, the self-linking number of the closed braid, is
unchanged by one positive move. -/
theorem toAdd_exponentSum_sub_of_move {x y : Σ n, BraidGroup n} (h : PositiveMarkovMove x y) :
    Multiplicative.toAdd (exponentSum y.1 y.2) - y.1 =
      Multiplicative.toAdd (exponentSum x.1 x.2) - x.1 := by
  obtain ⟨i, -, rfl⟩ := h
  simp only [map_mul, exponentSum_inclSucc, exponentSum_σ, toAdd_mul, toAdd_ofAdd]
  push_cast
  ring

/-- The exponent sum less the number of strands is the same for positively Markov equivalent
braids. -/
theorem toAdd_exponentSum_sub_of_equiv {x y : Σ n, BraidGroup n} (h : PositiveMarkovEquiv x y) :
    Multiplicative.toAdd (exponentSum y.1 y.2) - y.1 =
      Multiplicative.toAdd (exponentSum x.1 x.2) - x.1 := by
  induction h with
  | rel _ _ h =>
    rcases h with ⟨α, rfl⟩ | h | h
    · simp [map_mul, map_inv]
    · exact toAdd_exponentSum_sub_of_move h
    · exact (toAdd_exponentSum_sub_of_move h).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- Example. The trivial braid on one strand stabilises positively to the generator of `B_2`,
and this one to `σ₀ σ₁` in `B_3`: the new crossing involves the two last strands. -/
theorem positiveMarkovEquiv_unknot :
    PositiveMarkovMove ⟨1, 1⟩ ⟨2, σ 0⟩ ∧ PositiveMarkovMove ⟨2, σ 0⟩ ⟨3, σ 0 * σ 1⟩ ∧
      PositiveMarkovEquiv ⟨1, 1⟩ ⟨3, σ 0 * σ 1⟩ := by
  have h1 : PositiveMarkovMove ⟨1, 1⟩ ⟨2, σ 0⟩ := by
    have h := positiveMarkovMove_stab (n := 0) 1
    rwa [map_one, one_mul] at h
  have h2 : PositiveMarkovMove ⟨2, σ 0⟩ ⟨3, σ 0 * σ 1⟩ := by
    have h := positiveMarkovMove_stab (n := 1) (σ 0)
    rwa [show inclSucc 2 (σ 0) = (σ 0 : BraidGroup 3) from lift_σ _ _ _ 0] at h
  exact ⟨h1, h2, .trans _ _ _ (.rel _ _ (Or.inr (Or.inl h1))) (.rel _ _ (Or.inr (Or.inl h2)))⟩

/-- Non-example. A negative stabilisation is a Markov move, and it is no sequence of positive
moves. -/
theorem not_positiveMarkovEquiv_negative_stab :
    MarkovMove ⟨1, 1⟩ ⟨2, (σ 0)⁻¹⟩ ∧ ¬ PositiveMarkovEquiv ⟨1, 1⟩ ⟨2, (σ 0)⁻¹⟩ := by
  refine ⟨?_, fun h => ?_⟩
  · refine Or.inr (Or.inl ⟨Fin.last 0, rfl, Or.inr ?_⟩)
    simp
  · have := toAdd_exponentSum_sub_of_equiv h
    simp at this

/-- Non-example. The generator of `B_2` and its inverse are Markov equivalent, and not
positively. -/
theorem not_positiveMarkovEquiv_mirror : ¬ PositiveMarkovEquiv ⟨2, σ 0⟩ ⟨2, (σ 0)⁻¹⟩ := by
  intro h
  have := toAdd_exponentSum_sub_of_equiv h
  simp at this

/-- Non-example. One positive move does not lead from the trivial braid on one strand to a braid
on three strands. -/
theorem not_positiveMarkovMove_two_steps : ¬ PositiveMarkovMove ⟨1, 1⟩ ⟨3, σ 0 * σ 1⟩ := by
  rintro ⟨i, -, h⟩
  simpa using congrArg Sigma.fst h

/-- The braid on no strand has no stabilisation. -/
theorem not_positiveMarkovMove_zero_one : ¬ PositiveMarkovMove ⟨0, 1⟩ ⟨1, 1⟩ := by
  rintro ⟨i, -, -⟩
  exact i.elim0

/-- Adding a straight strand is no positive move. -/
theorem not_positiveMarkovEquiv_add_strand : ¬ PositiveMarkovEquiv ⟨1, 1⟩ ⟨2, 1⟩ := by
  intro h
  have := toAdd_exponentSum_sub_of_equiv h
  simp at this

end PositiveStabilisationSanity

end Braid
