import Canon.Braid.Stabilisation
import Canon.Lemmas.Braid.ExponentSum

/-!
# Lemmas on stabilisation and Markov moves

The values of the inclusion `B_n → B_{n+1}` on generators and its effect on the exponent sum,
the three kinds of Markov moves as introduction rules, the fact that Markov equivalence is an
equivalence relation, and the principle by which a quantity that the moves do not change is
constant on Markov classes (`Braid.MarkovEquiv.eq_of_invariant`).
-/

namespace Braid

namespace BraidGroup

/-- The inclusion `B_n → B_{n+1}` sends a generator to the generator with the same index. -/
@[simp]
theorem inclSucc_σ (n : ℕ) (i : Fin (n - 1)) :
    inclSucc n (σ i) = σ (n := n + 1) ⟨i.val, by omega⟩ :=
  lift_σ _ _ _ i

/-- The inclusion `B_{m+1} → B_{m+2}` on generators, with indices in `Fin m` and `Fin (m + 1)`. -/
theorem inclSucc_σ_castSucc (m : ℕ) (i : Fin m) :
    inclSucc (m + 1) (σ (n := m + 1) i) = σ (n := m + 2) i.castSucc :=
  inclSucc_σ (m + 1) i

/-- The inclusion `B_n → B_{n+1}` does not change the exponent sum. -/
@[simp]
theorem exponentSum_inclSucc (n : ℕ) (β : BraidGroup n) :
    exponentSum (n + 1) (inclSucc n β) = exponentSum n β := by
  have h : (exponentSum (n + 1)).comp (inclSucc n) = exponentSum n := by
    ext i
    simp
  exact DFunLike.congr_fun h β

/-- A positive stabilisation `γ ↦ γ σ_{n+1}` raises the exponent sum by one. -/
theorem toAdd_exponentSum_inclSucc_mul_σ (n : ℕ) (γ : BraidGroup (n + 1)) :
    Multiplicative.toAdd
        (exponentSum (n + 2) (inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n))) =
      Multiplicative.toAdd (exponentSum (n + 1) γ) + 1 := by
  rw [map_mul, exponentSum_inclSucc, exponentSum_σ, toAdd_mul, toAdd_ofAdd]

/-- A negative stabilisation `γ ↦ γ σ_{n+1}⁻¹` lowers the exponent sum by one. -/
theorem toAdd_exponentSum_inclSucc_mul_σ_inv (n : ℕ) (γ : BraidGroup (n + 1)) :
    Multiplicative.toAdd
        (exponentSum (n + 2) (inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹)) =
      Multiplicative.toAdd (exponentSum (n + 1) γ) - 1 := by
  rw [map_mul, exponentSum_inclSucc, map_inv, exponentSum_σ, toAdd_mul, toAdd_inv, toAdd_ofAdd,
    sub_eq_add_neg]

end BraidGroup

open BraidGroup

/-- A stabilisation raises the number of strands by one. -/
theorem IsStabilisation.fst_eq {x y : Σ n, BraidGroup n} (h : IsStabilisation x y) :
    y.1 = x.1 + 1 := by
  obtain ⟨i, -, rfl | rfl⟩ := h <;> rfl

/-- Only a braid on at least one strand has a stabilisation. -/
theorem IsStabilisation.fst_pos {x y : Σ n, BraidGroup n} (h : IsStabilisation x y) :
    0 < x.1 := by
  obtain ⟨i, hi, -⟩ := h
  omega

/-- The positive stabilisation `γ ↦ γ σ_{n+1}` of a braid on `n + 1` strands. -/
theorem IsStabilisation.pos {n : ℕ} (γ : BraidGroup (n + 1)) :
    IsStabilisation ⟨n + 1, γ⟩ ⟨n + 2, inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)⟩ :=
  ⟨Fin.last n, rfl, Or.inl rfl⟩

/-- The negative stabilisation `γ ↦ γ σ_{n+1}⁻¹` of a braid on `n + 1` strands. -/
theorem IsStabilisation.neg {n : ℕ} (γ : BraidGroup (n + 1)) :
    IsStabilisation ⟨n + 1, γ⟩ ⟨n + 2, inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹⟩ :=
  ⟨Fin.last n, rfl, Or.inr rfl⟩

/-- A stabilisation of a braid `γ` on `n + 1` strands is `γ σ_{n+1}` or `γ σ_{n+1}⁻¹`. -/
theorem isStabilisation_succ_iff {n : ℕ} (γ : BraidGroup (n + 1)) (y : Σ n, BraidGroup n) :
    IsStabilisation ⟨n + 1, γ⟩ y ↔
      y = ⟨n + 2, inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)⟩ ∨
        y = ⟨n + 2, inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹⟩ := by
  constructor
  · rintro ⟨i, hi, h⟩
    have hi' : i = Fin.last n := Fin.ext (by simpa using hi)
    subst hi'
    exact h
  · rintro (rfl | rfl)
    · exact IsStabilisation.pos γ
    · exact IsStabilisation.neg γ

/-- Conjugation `γ ↦ α⁻¹ γ α` is a Markov move. -/
theorem MarkovMove.conj {n : ℕ} (α γ : BraidGroup n) : MarkovMove ⟨n, γ⟩ ⟨n, α⁻¹ * γ * α⟩ :=
  Or.inl ⟨α, rfl⟩

/-- Conjugation in the form `b ↦ a b a⁻¹` is a Markov move. -/
theorem MarkovMove.conj' {n : ℕ} (a b : BraidGroup n) : MarkovMove ⟨n, b⟩ ⟨n, a * b * a⁻¹⟩ := by
  simpa using MarkovMove.conj a⁻¹ b

/-- Exchanging the two factors of a product is a Markov move. -/
theorem MarkovMove.mul_comm {n : ℕ} (α β : BraidGroup n) : MarkovMove ⟨n, α * β⟩ ⟨n, β * α⟩ := by
  simpa [mul_assoc] using MarkovMove.conj α (α * β)

/-- A stabilisation is a Markov move. -/
theorem MarkovMove.of_isStabilisation {x y : Σ n, BraidGroup n} (h : IsStabilisation x y) :
    MarkovMove x y :=
  Or.inr (Or.inl h)

/-- The reverse of a stabilisation is a Markov move. -/
theorem MarkovMove.of_isStabilisation_rev {x y : Σ n, BraidGroup n} (h : IsStabilisation y x) :
    MarkovMove x y :=
  Or.inr (Or.inr h)

/-- The positive stabilisation is a Markov move. -/
theorem MarkovMove.stab {n : ℕ} (γ : BraidGroup (n + 1)) :
    MarkovMove ⟨n + 1, γ⟩ ⟨n + 2, inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)⟩ :=
  .of_isStabilisation (.pos γ)

/-- The negative stabilisation is a Markov move. -/
theorem MarkovMove.stab_inv {n : ℕ} (γ : BraidGroup (n + 1)) :
    MarkovMove ⟨n + 1, γ⟩ ⟨n + 2, inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹⟩ :=
  .of_isStabilisation (.neg γ)

/-- The positive destabilisation is a Markov move. -/
theorem MarkovMove.destab {n : ℕ} (γ : BraidGroup (n + 1)) :
    MarkovMove ⟨n + 2, inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)⟩ ⟨n + 1, γ⟩ :=
  .of_isStabilisation_rev (.pos γ)

/-- The reverse of a Markov move is a Markov move. -/
theorem MarkovMove.symm {x y : Σ n, BraidGroup n} (h : MarkovMove x y) : MarkovMove y x := by
  rcases h with ⟨α, rfl⟩ | h | h
  · obtain ⟨n, γ⟩ := x
    exact Or.inl ⟨α⁻¹, by simp [mul_assoc]⟩
  · exact .of_isStabilisation_rev h
  · exact .of_isStabilisation h

/-- A Markov move changes the number of strands by at most one. -/
theorem MarkovMove.fst_le {x y : Σ n, BraidGroup n} (h : MarkovMove x y) : y.1 ≤ x.1 + 1 := by
  rcases h with ⟨α, rfl⟩ | h | h
  · exact Nat.le_succ _
  · exact h.fst_eq.le
  · have := h.fst_eq
    omega

/-- A Markov move is a Markov equivalence. -/
theorem MarkovEquiv.of_move {x y : Σ n, BraidGroup n} (h : MarkovMove x y) : MarkovEquiv x y :=
  Relation.EqvGen.rel _ _ h

/-- Markov equivalence is reflexive. -/
@[refl]
theorem MarkovEquiv.refl (x : Σ n, BraidGroup n) : MarkovEquiv x x :=
  Relation.EqvGen.refl x

/-- Markov equivalence is symmetric. -/
@[symm]
theorem MarkovEquiv.symm {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) : MarkovEquiv y x :=
  Relation.EqvGen.symm _ _ h

/-- Markov equivalence is transitive. -/
@[trans]
theorem MarkovEquiv.trans {x y z : Σ n, BraidGroup n} (h₁ : MarkovEquiv x y)
    (h₂ : MarkovEquiv y z) : MarkovEquiv x z :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Markov equivalence is an equivalence relation on braids with any number of strands. -/
theorem markovEquiv_equivalence : Equivalence MarkovEquiv :=
  ⟨MarkovEquiv.refl, MarkovEquiv.symm, MarkovEquiv.trans⟩

/-- Conjugate braids are Markov equivalent. -/
theorem MarkovEquiv.conj {n : ℕ} (α γ : BraidGroup n) : MarkovEquiv ⟨n, γ⟩ ⟨n, α⁻¹ * γ * α⟩ :=
  .of_move (.conj α γ)

/-- A braid is Markov equivalent to its positive stabilisation. -/
theorem MarkovEquiv.stab {n : ℕ} (γ : BraidGroup (n + 1)) :
    MarkovEquiv ⟨n + 1, γ⟩ ⟨n + 2, inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)⟩ :=
  .of_move (.stab γ)

/-- A braid is Markov equivalent to its negative stabilisation. -/
theorem MarkovEquiv.stab_inv {n : ℕ} (γ : BraidGroup (n + 1)) :
    MarkovEquiv ⟨n + 1, γ⟩ ⟨n + 2, inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹⟩ :=
  .of_move (.stab_inv γ)

/-- A quantity attached to braids that is unchanged by conjugation and by the two stabilisations
takes the same value on Markov equivalent braids. -/
theorem MarkovEquiv.eq_of_invariant {X : Sort*} (f : ∀ n, BraidGroup n → X)
    (hconj : ∀ (n : ℕ) (α γ : BraidGroup n), f n (α⁻¹ * γ * α) = f n γ)
    (hpos : ∀ (n : ℕ) (γ : BraidGroup (n + 1)),
      f (n + 2) (inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)) = f (n + 1) γ)
    (hneg : ∀ (n : ℕ) (γ : BraidGroup (n + 1)),
      f (n + 2) (inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹) = f (n + 1) γ)
    {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) : f x.1 x.2 = f y.1 y.2 := by
  have hstab : ∀ x y : Σ n, BraidGroup n, IsStabilisation x y → f x.1 x.2 = f y.1 y.2 := by
    rintro ⟨n, γ⟩ y h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.fst_pos; simp at this; omega⟩
    rcases (isStabilisation_succ_iff γ y).1 h with rfl | rfl
    · exact (hpos m γ).symm
    · exact (hneg m γ).symm
  induction h with
  | rel x y h =>
    rcases h with ⟨α, rfl⟩ | h | h
    · exact (hconj _ α _).symm
    · exact hstab _ _ h
    · exact (hstab _ _ h).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The parity of the exponent sum plus the number of strands is the same for Markov equivalent
braids. -/
theorem MarkovEquiv.exponentSum_add_fst_emod_two {x y : Σ n, BraidGroup n}
    (h : MarkovEquiv x y) :
    (Multiplicative.toAdd (exponentSum x.1 x.2) + x.1) % 2 =
      (Multiplicative.toAdd (exponentSum y.1 y.2) + y.1) % 2 := by
  refine MarkovEquiv.eq_of_invariant
    (fun n β => (Multiplicative.toAdd (exponentSum n β) + n) % 2) ?_ ?_ ?_ h
  · intro n α γ
    have h1 := exponentSum_conj α⁻¹ γ
    rw [inv_inv] at h1
    rw [h1]
  · intro n γ
    rw [toAdd_exponentSum_inclSucc_mul_σ]
    push_cast
    omega
  · intro n γ
    rw [toAdd_exponentSum_inclSucc_mul_σ_inv]
    push_cast
    omega

end Braid
