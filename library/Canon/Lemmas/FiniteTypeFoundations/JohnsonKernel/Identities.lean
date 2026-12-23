/-
The identities of genus two and three behind the kernel of the Johnson homomorphism.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.InnerWords
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.WordCheck
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BlockTwist

/-!
# Identities in genus two and three

The relations between the twists, exchanges and pushes of two or three handles that the kernel of
the Johnson homomorphism is computed with, each a computation on reduced words.  The windows carry
them to any place of any genus.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.handlePushA`,
  `FiniteTypeFoundations.JohnsonKernel.handlePushB`:
  the elements `u`.
* `FiniteTypeFoundations.JohnsonKernel.handlePushA_commutator`: their commutator is a push.
-/

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (blockTwist)

variable (n : ℕ)

/-- The factors of the first push of the handle one along the handle zero. -/
def factorsA : List (wordStabilizer (n + 2)) := [gamma (0 : Fin (n + 1)), alpha 1]

/-- The factors of the second one: the first conjugated by a rotation of the handle one and then
by itself. -/
def factorsB : List (wordStabilizer (n + 2)) :=
  [gamma (0 : Fin (n + 1)), alpha 1, beta 1, (alpha 1)⁻¹, beta 1, gamma (0 : Fin (n + 1)), alpha 1,
    (beta 1)⁻¹, alpha 1, (beta 1)⁻¹, (alpha 1)⁻¹, (gamma (0 : Fin (n + 1)))⁻¹]

/-- **The push of the handle one along the handle zero of class `a 1`.** -/
def handlePushA : wordStabilizer (n + 2) := (factorsA n).prod

/-- **The push of the handle one along the handle zero of class `b 1`.** -/
def handlePushB : wordStabilizer (n + 2) := (factorsB n).prod

/-- The first push as a product of twists. -/
theorem handlePushA_eq : handlePushA n = gamma (0 : Fin (n + 1)) * alpha 1 := by
  simp [handlePushA, factorsA]

/-- The second push as a conjugate of the first. -/
theorem handlePushB_eq : handlePushB n = handlePushA n *
    (beta 1 * (alpha 1)⁻¹ * beta 1 * handlePushA n * (beta 1 * (alpha 1)⁻¹ * beta 1)⁻¹) *
      (handlePushA n)⁻¹ := by
  simp [handlePushB, factorsB, handlePushA, factorsA, mul_assoc]

/-- The inverses of some factors, in the reverse order. -/
def invFactors {g : ℕ} (l : List (wordStabilizer g)) : List (wordStabilizer g) :=
  (l.map (·⁻¹)).reverse

/-- Their product is the inverse. -/
theorem prod_invFactors {g : ℕ} (l : List (wordStabilizer g)) :
    (invFactors l).prod = l.prod⁻¹ :=
  (List.prod_inv_reverse l).symm

/-- The twists of the handle one fix the first push or multiply by it. -/
theorem alpha_conj_handlePush :
    alpha (1 : Fin 2) * handlePushA 0 * (alpha (1 : Fin 2))⁻¹ = handlePushA 0 ∧
      alpha (1 : Fin 2) * handlePushB 0 * (alpha (1 : Fin 2))⁻¹ =
        handlePushA 0 * handlePushB 0 := by
  constructor
  · have h := prod_eq_prod (l := [alpha (1 : Fin 2)] ++ factorsA 0 ++ [(alpha (1 : Fin 2))⁻¹])
        (r := factorsA 0) (by
        decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
    simpa [handlePushA, mul_assoc] using h
  · have h := prod_eq_prod (l := [alpha (1 : Fin 2)] ++ factorsB 0 ++ [(alpha (1 : Fin 2))⁻¹])
        (r := factorsA 0 ++ factorsB 0)
        (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
    simpa [handlePushA, handlePushB, mul_assoc] using h

/-- The other twist of the handle one. -/
theorem beta_conj_handlePush :
    beta (1 : Fin 2) * handlePushA 0 * (beta (1 : Fin 2))⁻¹ = handlePushB 0 * handlePushA 0 ∧
      beta (1 : Fin 2) * handlePushB 0 * (beta (1 : Fin 2))⁻¹ = handlePushB 0 := by
  constructor
  · have h := prod_eq_prod (l := [beta (1 : Fin 2)] ++ factorsA 0 ++ [(beta (1 : Fin 2))⁻¹])
        (r := factorsB 0 ++ factorsA 0)
        (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
    simpa [handlePushA, handlePushB, mul_assoc] using h
  · have h := prod_eq_prod (l := [beta (1 : Fin 2)] ++ factorsB 0 ++ [(beta (1 : Fin 2))⁻¹])
        (r := factorsB 0) (by
        decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
    simpa [handlePushB, mul_assoc] using h

/-- The twist of the handle zero commutes with the first push. -/
theorem alpha_zero_mul_handlePush : alpha 0 * handlePushA 0 = handlePushA 0 * alpha 0 := by
  have h := prod_eq_prod (l := [alpha (0 : Fin 2)] ++ factorsA 0) (r := factorsA 0 ++ [alpha 0])
    (by decide +kernel)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
  exact h

/-- The factors of the first push moved to the handle two. -/
def factorsA₂ : List (wordStabilizer 3) :=
  [exchange (1 : Fin 2)] ++ factorsA 1 ++ [(exchange (1 : Fin 2))⁻¹]

/-- The factors of the second push moved to the handle two. -/
def factorsB₂ : List (wordStabilizer 3) :=
  [exchange (1 : Fin 2)] ++ factorsB 1 ++ [(exchange (1 : Fin 2))⁻¹]

/-- The first push of the handle two. -/
def handlePushA₂ : wordStabilizer 3 :=
  exchange (1 : Fin 2) * handlePushA 1 * (exchange (1 : Fin 2))⁻¹

/-- The second push of the handle two. -/
def handlePushB₂ : wordStabilizer 3 :=
  exchange (1 : Fin 2) * handlePushB 1 * (exchange (1 : Fin 2))⁻¹

/-- The twist joining the handles one and two on the pushes. -/
theorem gamma_conj_handlePush :
    gamma (1 : Fin 2) * handlePushA 1 * (gamma (1 : Fin 2))⁻¹ = handlePushA 1 ∧
      gamma (1 : Fin 2) * handlePushB 1 * (gamma (1 : Fin 2))⁻¹ =
        alpha 0 * (handlePushA 1)⁻¹ * handlePushB 1 * handlePushA 1 * handlePushA₂ *
          (handlePushA 1)⁻¹ := by
  constructor
  · have h := prod_eq_prod (l := [gamma (1 : Fin 2)] ++ factorsA 1 ++ [(gamma (1 : Fin 2))⁻¹]) (r
        := factorsA 1)
        (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
    simpa [handlePushA, mul_assoc] using h
  · have h := prod_eq_prod (l := [gamma (1 : Fin 2)] ++ factorsB 1 ++ [(gamma (1 : Fin 2))⁻¹])
        (r := [alpha 0] ++ invFactors (factorsA 1) ++ factorsB 1 ++ factorsA 1 ++ factorsA₂ ++
        invFactors (factorsA 1))
        (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
    simpa [handlePushA, handlePushB, handlePushA₂, factorsA₂, mul_assoc] using h

/-- The twist joining the handles one and two on the push of the handle two. -/
theorem gamma_conj_handlePushA₂ :
    gamma (1 : Fin 2) * handlePushA₂ * (gamma (1 : Fin 2))⁻¹ =
      handlePushA₂⁻¹ * ((handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 * handlePushA 1)⁻¹ *
        handlePushA 1 * handlePushA₂ * (handlePushA 1)⁻¹ *
        ((handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 * handlePushA 1) * handlePushA₂ := by
  have h := prod_eq_prod (l := [gamma (1 : Fin 2)] ++ factorsA₂ ++ [(gamma (1 : Fin 2))⁻¹])
      (r := invFactors factorsA₂ ++ invFactors (factorsA 1) ++ invFactors (factorsB 1) ++
      factorsA 1 ++ factorsB 1 ++ factorsA 1 ++ factorsA₂ ++ invFactors (factorsA 1) ++
      invFactors (factorsB 1) ++ invFactors (factorsA 1) ++ factorsB 1 ++ factorsA 1 ++ factorsA₂)
      (by decide +kernel)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
  simpa [handlePushA, handlePushB, handlePushA₂, factorsA₂, mul_assoc] using h

/-- The factors of the word by which the twist joining the handles one and two moves the second
push of the handle two. -/
def gammaFactors : List (wordStabilizer 3) :=
  invFactors factorsA₂ ++ invFactors (factorsA 1) ++ invFactors (factorsB 1) ++ factorsA 1 ++
    factorsB 1 ++ factorsA 1

/-- The twist joining the handles one and two on the second push of the handle two. -/
theorem gamma_conj_handlePushB₂ :
    let G := handlePushA₂⁻¹ * ((handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 *
      handlePushA 1)⁻¹ * handlePushA 1
    gamma (1 : Fin 2) * handlePushB₂ * (gamma (1 : Fin 2))⁻¹ =
      (alpha 0)⁻¹ * G * handlePushB₂ * handlePushA₂ * G * handlePushA₂⁻¹ * G⁻¹ := by
  intro G
  have h := prod_eq_prod (l := [gamma (1 : Fin 2)] ++ factorsB₂ ++ [(gamma (1 : Fin 2))⁻¹])
      (r := [(alpha 0)⁻¹] ++ gammaFactors ++ factorsB₂ ++ factorsA₂ ++ gammaFactors ++
      invFactors factorsA₂ ++ invFactors gammaFactors) (by decide +kernel)
  simp only [gammaFactors, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    prod_invFactors] at h
  simpa [G, handlePushA, handlePushB, handlePushA₂, handlePushB₂, factorsA₂, factorsB₂,
    mul_assoc] using h

/-- The exchange of the handles one and two on the pushes of the handle two. -/
theorem exchange_conj_handlePush₂ :
    exchange (1 : Fin 2) * handlePushA₂ * (exchange (1 : Fin 2))⁻¹ =
        ((handlePushB₂)⁻¹ * handlePushA₂⁻¹ * handlePushB₂ * handlePushA₂)⁻¹ * handlePushA 1 *
          (handlePushB₂⁻¹ * handlePushA₂⁻¹ * handlePushB₂ * handlePushA₂) ∧
      exchange (1 : Fin 2) * handlePushB₂ * (exchange (1 : Fin 2))⁻¹ =
        ((handlePushB₂)⁻¹ * handlePushA₂⁻¹ * handlePushB₂ * handlePushA₂)⁻¹ * handlePushB 1 *
          (handlePushB₂⁻¹ * handlePushA₂⁻¹ * handlePushB₂ * handlePushA₂) := by
  constructor
  · have h := prod_eq_prod (l := [exchange (1 : Fin 2)] ++ factorsA₂ ++ [(exchange (1 : Fin 2))⁻¹])
        (r := invFactors factorsA₂ ++ invFactors factorsB₂ ++ factorsA₂ ++ factorsB₂ ++
        factorsA 1 ++ invFactors factorsB₂ ++ invFactors factorsA₂ ++ factorsB₂ ++ factorsA₂)
        (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
    simpa [handlePushA, handlePushB, handlePushA₂, handlePushB₂, factorsA₂, factorsB₂, mul_assoc]
        using h
  · have h := prod_eq_prod (l := [exchange (1 : Fin 2)] ++ factorsB₂ ++ [(exchange (1 : Fin 2))⁻¹])
        (r := invFactors factorsA₂ ++ invFactors factorsB₂ ++ factorsA₂ ++ factorsB₂ ++
        factorsB 1 ++ invFactors factorsB₂ ++ invFactors factorsA₂ ++ factorsB₂ ++ factorsA₂)
        (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
    simpa [handlePushA, handlePushB, handlePushA₂, handlePushB₂, factorsA₂, factorsB₂, mul_assoc]
        using h

/-- **The commutator of the two pushes.** -/
theorem handlePushA_commutator :
    (handlePushB 0)⁻¹ * (handlePushA 0)⁻¹ * handlePushB 0 * handlePushA 0 =
      (blockTwist 1 1 le_rfl)⁻¹ * (alpha 0)⁻¹ * handlePush 1 := by
  have h := prod_eq_prod (l := invFactors (factorsB 0) ++ invFactors (factorsA 0) ++ factorsB 0
      ++ factorsA 0)
      (r := [(blockTwist 1 1 le_rfl)⁻¹, (alpha 0)⁻¹, handlePush 1]) (by decide +kernel)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
  simpa [handlePushA, handlePushB, mul_assoc] using h

/-- **The product of the commutators of the pushes of the handles one and two.** -/
theorem handlePush_commutator_mul :
    (handlePushB 1)⁻¹ * (handlePushA 1)⁻¹ * handlePushB 1 * handlePushA 1 *
        (handlePushB₂⁻¹ * handlePushA₂⁻¹ * handlePushB₂ * handlePushA₂) =
      (blockTwist 1 2 le_rfl)⁻¹ * ((alpha 0)⁻¹ * (alpha 0)⁻¹ * (alpha 0)⁻¹) * handlePush 2 := by
  have h := prod_eq_prod (l := invFactors (factorsB 1) ++ invFactors (factorsA 1) ++ factorsB 1
      ++ factorsA 1 ++
      invFactors factorsB₂ ++ invFactors factorsA₂ ++ factorsB₂ ++ factorsA₂)
      (r := [(blockTwist 1 2 le_rfl)⁻¹, (alpha 0)⁻¹, (alpha 0)⁻¹, (alpha 0)⁻¹, handlePush 2])
      (by decide +kernel)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
  simpa [handlePushA, handlePushB, handlePushA₂, handlePushB₂, factorsA₂, factorsB₂, mul_assoc]
      using h

/-- The square of an exchange. -/
theorem exchange_sq :
    exchange (0 : Fin 1) * exchange (0 : Fin 1) = blockTwist 0 2 le_rfl *
      (blockTwist 1 1 le_rfl)⁻¹ * (blockTwist 0 1 (Nat.le_succ 1))⁻¹ := by
  have h := prod_eq_prod (l := [exchange (0 : Fin 1), exchange (0 : Fin 1)])
      (r := [blockTwist 0 2 le_rfl, (blockTwist 1 1 le_rfl)⁻¹,
      (blockTwist 0 1 (Nat.le_succ 1))⁻¹]) (by decide +kernel)
  simp only [List.prod_cons, List.prod_nil, mul_one] at h
  simpa [mul_assoc] using h

/-- The braid relation of the exchanges. -/
theorem exchange_braid :
    exchange (0 : Fin 2) * exchange 1 * exchange 0 = exchange 1 * exchange 0 * exchange 1 := by
  have h := prod_eq_prod (l := [exchange (0 : Fin 2), exchange 1, exchange 0])
      (r := [exchange (1 : Fin 2), exchange 0, exchange 1]) (by decide +kernel)
  simp only [List.prod_cons, List.prod_nil, mul_one] at h
  simpa [mul_assoc] using h

/-- An exchange exchanges the twists of the two handles. -/
theorem exchange_mul_alpha_beta :
    exchange (0 : Fin 1) * alpha 0 = alpha 1 * exchange (0 : Fin 1) ∧
    exchange (0 : Fin 1) * alpha 1 = alpha 0 * exchange (0 : Fin 1) ∧
    exchange (0 : Fin 1) * beta 0 = beta 1 * exchange (0 : Fin 1) ∧
    exchange (0 : Fin 1) * beta 1 = beta 0 * exchange (0 : Fin 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := prod_eq_prod (l := [exchange (0 : Fin 1), alpha 0])
        (r := [alpha 1, exchange (0 : Fin 1)]) (by decide +kernel)
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    exact h
  · have h := prod_eq_prod (l := [exchange (0 : Fin 1), alpha 1])
        (r := [alpha 0, exchange (0 : Fin 1)]) (by decide +kernel)
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    exact h
  · have h := prod_eq_prod (l := [exchange (0 : Fin 1), beta 0])
        (r := [beta 1, exchange (0 : Fin 1)]) (by decide +kernel)
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    exact h
  · have h := prod_eq_prod (l := [exchange (0 : Fin 1), beta 1])
        (r := [beta 0, exchange (0 : Fin 1)]) (by decide +kernel)
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    exact h

/-- Two exchanges move the twist along the join to the next pair. -/
theorem exchange_conj_gamma :
    exchange (0 : Fin 2) * exchange 1 * gamma 0 * (exchange (0 : Fin 2) * exchange 1)⁻¹ =
      gamma 1 := by
  have h := prod_eq_prod (l := [exchange (0 : Fin 2), exchange 1, gamma 0, (exchange (1 : Fin 2))⁻¹,
      (exchange (0 : Fin 2))⁻¹]) (r := [gamma (1 : Fin 2)]) (by decide +kernel)
  simp only [List.prod_cons, List.prod_nil, mul_one] at h
  simpa [mul_assoc] using h

/-- Two exchanges move the twist along the join to the pair before. -/
theorem exchange_conj_gamma_one :
    exchange (1 : Fin 2) * exchange 0 * gamma 1 =
      gamma 0 * (exchange (1 : Fin 2) * exchange 0) := by
  have h := prod_eq_prod (l := [exchange (1 : Fin 2), exchange 0, gamma 1])
      (r := [gamma (0 : Fin 2), exchange (1 : Fin 2), exchange 0]) (by decide +kernel)
  simp only [List.prod_cons, List.prod_nil, mul_one] at h
  simpa [mul_assoc] using h

/-- The extension in front of the pushes. -/
theorem tail_handlePush :
    tail 2 (handlePushA 0) =
        exchange (0 : Fin 2) * exchange 1 * handlePushA 1 *
          (exchange (0 : Fin 2) * exchange 1)⁻¹ ∧
      tail 2 (handlePushB 0) =
        exchange (0 : Fin 2) * exchange 1 * handlePushB 1 *
          (exchange (0 : Fin 2) * exchange 1)⁻¹ := by
  constructor
  · have h := prod_eq_prod (l := (factorsA 0).map (tail 2))
        (r := [exchange (0 : Fin 2), exchange 1] ++ factorsA 1 ++
        [(exchange (1 : Fin 2))⁻¹, (exchange (0 : Fin 2))⁻¹]) (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
    simpa [handlePushA, map_list_prod, mul_assoc] using h
  · have h := prod_eq_prod (l := (factorsB 0).map (tail 2))
        (r := [exchange (0 : Fin 2), exchange 1] ++ factorsB 1 ++
        [(exchange (1 : Fin 2))⁻¹, (exchange (0 : Fin 2))⁻¹]) (by decide +kernel)
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
    simpa [handlePushB, map_list_prod, mul_assoc] using h

/-- The pushes of the handle two from those behind the exchange. -/
theorem exchange_inv_conj_tail :
    (exchange (0 : Fin 2))⁻¹ * tail 2 (handlePushA 0) * exchange 0 = handlePushA₂ ∧
      (exchange (0 : Fin 2))⁻¹ * tail 2 (handlePushB 0) * exchange 0 = handlePushB₂ := by
  constructor <;>
    simp [tail_handlePush.1, tail_handlePush.2, handlePushA₂, handlePushB₂, mul_assoc]

end FiniteTypeFoundations.JohnsonKernel
