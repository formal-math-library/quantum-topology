/-
The general solution of the hexagon equations for the Ising F-symbols.
-/
import Canon.Lemmas.Anyon.Congr
import Canon.Lemmas.Anyon.Ising.Hexagon

/-!
# The general solution of the hexagon equations for the Ising F-symbols

For the Ising F-symbols `kitaevF κ` with a sign `κ`, every solution `R` of the hexagon equations
with trivial exchange with the vacuum agrees on the admissible triples with `kitaevR θ α κ` for a
sign `α` and a number `θ` with `θ² = κ (1 + iα)/√2`: this is Kitaev's general solution
(91)–(92) of his relations (89), (90).
-/

namespace Anyon.Ising

open Complex

/-- A number that squares to `1` is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_sq_eq {α : ℂ} (h : α ^ 2 = 1) : α = 1 ∨ α = -1 := by
  have e : (α - 1) * (α + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with e | e
  · exact Or.inl (by linear_combination e)
  · exact Or.inr (by linear_combination e)

/-- Kitaev's general solution of the hexagon equations: R-symbols with trivial exchange with the
vacuum that satisfy the hexagon equations for the Ising F-symbols with a sign `κ` agree on all
admissible triples with `kitaevR θ α κ` for a sign `α` and `θ² = κ (1 + iα)/√2`. -/
theorem exists_eq_kitaevR_of_hexagon {κ : ℂ} (hκ : κ ^ 2 = 1) {R : Ising → Ising → Ising → ℂ}
    (hR1 : ∀ b, R one b b = 1) (hR2 : ∀ a, R a one a = 1)
    (h : Hexagon fusion (kitaevF κ) R) :
    ∃ θ α : ℂ, α ^ 2 = 1 ∧ θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ) ∧
      ∀ a b c, fusion a b c → R a b c = kitaevR θ α κ a b c := by
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4, b5, b6⟩, ⟨c1, -⟩, -⟩ :=
    (hexagon_kitaevF_iff hκ hR1 hR2).1 h
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := I_mul_I
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    norm_num at hκ
  have hα : (I * R σ ε σ) ^ 2 = 1 := by linear_combination R σ ε σ ^ 2 * hI + b6
  have hσ : R σ ε σ = -(I * (I * R σ ε σ)) := by linear_combination R σ ε σ * hI
  have h1 : R σ σ one ≠ 0 := by
    intro e
    rw [e] at a1
    grind
  have h2 : R ε σ σ ≠ 0 := by
    intro e
    rw [e] at b2
    rw [b5] at b2
    norm_num at b2
  refine ⟨κ * (R σ σ one)⁻¹, I * R σ ε σ, hα, ?_, ?_⟩
  · field_simp
    grind
  · intro a b c hc
    cases a <;> cases b <;> cases c <;> simp [fusion] at hc <;>
      simp only [kitaevR, hR1, hR2, if_true]
    · exact b5
    · simp only [] at c1
      field_simp at c1
      grind
    · exact hσ
    · field_simp
    · field_simp
      grind

/-- For the Ising F-symbols with a sign `κ`, R-symbols with trivial exchange with the vacuum
satisfy the hexagon equations if and only if they agree on all admissible triples with
`kitaevR θ α κ` for a sign `α` and `θ² = κ (1 + iα)/√2`. -/
theorem hexagon_kitaevF_iff_exists {κ : ℂ} (hκ : κ ^ 2 = 1) {R : Ising → Ising → Ising → ℂ}
    (hR1 : ∀ b, R one b b = 1) (hR2 : ∀ a, R a one a = 1) :
    Hexagon fusion (kitaevF κ) R ↔
      ∃ θ α : ℂ, α ^ 2 = 1 ∧ θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ) ∧
        ∀ a b c, fusion a b c → R a b c = kitaevR θ α κ a b c := by
  refine ⟨exists_eq_kitaevR_of_hexagon hκ hR1 hR2, ?_⟩
  rintro ⟨θ, α, hα, hθ, hR⟩
  exact (hexagon_congr (fun _ _ _ _ _ _ _ _ _ _ => rfl) hR).2 ((hexagon_kitaevR_iff hα hκ).2 hθ)

/-- In a solution of the hexagon equations for the Ising F-symbols the exchanges with the vacuum
are trivial: for a label and two vacuum lines each equation says that such an exchange is equal
to its square. -/
theorem vacuum_eq_one_of_hexagon {κ : ℂ} {R : Ising → Ising → Ising → ℂ}
    (h : Hexagon fusion (kitaevF κ) R) (a : Ising) : R one a a = 1 ∧ R a one a = 1 := by
  have ha : fusion a one a ∧ fusion one a a := by cases a <;> decide
  have n1 : R one a a ≠ 0 := (h.1 _ _ _ ha.2).2
  have n2 : R a one a ≠ 0 := (h.1 _ _ _ ha.1).2
  have e1 := h.2.1 a one one a a a ha.1 ha.1 ha.2 ha.2
  have e2 := h.2.2 a one one a a a ha.1 ha.1 ha.2 ha.2
  cases a <;> simp [sum_univ, kitaevF, fusion] at e1 e2 <;> constructor <;> grind

end Anyon.Ising
