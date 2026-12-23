/-
The hexagon equations for the Ising F-symbols.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.Anyon.Congr
import Canon.Lemmas.Anyon.Ising.Pentagon

/-!
# The hexagon equations for the Ising F-symbols

For the F-symbols `kitaevF κ` of the Ising sectors and arbitrary R-symbols with trivial exchange
with the vacuum, the first hexagon equation is equivalent to Kitaev's list of relations
(89), (90) between the five numbers `R^{εε}_1`, `R^{σε}_σ`, `R^{εσ}_σ`, `R^{σσ}_1`, `R^{σσ}_ε`.
For the R-symbols `kitaevR θ α κ` these relations, and hence both hexagon equations, hold if and
only if `θ² = κ (1 + iα)/√2`.
-/

namespace Anyon.Ising

open Complex

/-- Kitaev's relations (89), (90) between the R-symbols of the Ising sectors, for a sign `κ`:
the equations that the first hexagon equation imposes on the exchanges `R^{εε}_1`, `R^{σε}_σ`,
`R^{εσ}_σ`, `R^{σσ}_1` and `R^{σσ}_ε`. -/
def BraidingRelations (κ : ℂ) (R : Ising → Ising → Ising → ℂ) : Prop :=
  (1 + R σ ε σ = κ * √2 * R σ σ one ^ 2 ∧
    1 - R σ ε σ = κ * √2 * (R σ σ one * R σ σ ε) ∧
    1 + R σ ε σ = -(κ * √2 * R σ σ ε ^ 2) ∧
    R ε ε one ^ 2 = 1) ∧
  (R σ ε σ * R σ σ ε = R σ σ one ∧
    R ε σ σ ^ 2 = R ε ε one ∧
    R σ ε σ * R σ σ one = -R σ σ ε ∧
    -(R ε σ σ ^ 2) = 1 ∧
    R ε ε one = -1 ∧
    -(R σ ε σ ^ 2) = 1)

set_option maxHeartbeats 1600000 in
/-- For the Ising F-symbols with `κ² = 1` and R-symbols with trivial exchange with the vacuum,
Kitaev's relations (89), (90) imply the first hexagon equation. -/
theorem hexagon_fst_of_braidingRelations {κ : ℂ} (hκ : κ ^ 2 = 1)
    {R : Ising → Ising → Ising → ℂ} (hR1 : ∀ b, R one b b = 1) (hR2 : ∀ a, R a one a = 1)
    (h : BraidingRelations κ R) (x y z u p q : Ising) (h1 : fusion x y p) (h2 : fusion p z u)
    (h3 : fusion z x q) (h4 : fusion y q u) :
    (if fusion y x p ∧ fusion x z q then R x z q * kitaevF κ y x z u p q * R x y p else 0) =
      ∑ r : Ising, if fusion y z r ∧ fusion x r u ∧ fusion r x u then
        kitaevF κ y z x u r q * R x r u * kitaevF κ x y z u p r else 0 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4, b5, b6⟩ := h
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  cases x <;> cases y <;> cases p <;> simp [fusion] at h1 <;>
  cases z <;> cases u <;> simp [fusion] at h2 <;>
  cases q <;> simp [fusion] at h3 h4 <;>
  simp [sum_univ, kitaevF, fusion, hR1, hR2] <;>
  grind

/-- For the Ising F-symbols with `κ² = 1` and R-symbols with trivial exchange with the vacuum,
the first hexagon equation implies Kitaev's relations (89), (90). -/
theorem braidingRelations_of_hexagon_fst {κ : ℂ} (hκ : κ ^ 2 = 1)
    {R : Ising → Ising → Ising → ℂ} (hR2 : ∀ a, R a one a = 1)
    (h : ∀ x y z u p q : Ising, fusion x y p → fusion p z u → fusion z x q → fusion y q u →
      (if fusion y x p ∧ fusion x z q then R x z q * kitaevF κ y x z u p q * R x y p else 0) =
        ∑ r : Ising, if fusion y z r ∧ fusion x r u ∧ fusion r x u then
          kitaevF κ y z x u r q * R x r u * kitaevF κ x y z u p r else 0) :
    BraidingRelations κ R := by
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have e1 := h σ σ σ σ one one (by decide) (by decide) (by decide) (by decide)
  have e2 := h σ σ σ σ one ε (by decide) (by decide) (by decide) (by decide)
  have e3 := h σ σ σ σ ε ε (by decide) (by decide) (by decide) (by decide)
  have e4 := h ε ε ε ε one one (by decide) (by decide) (by decide) (by decide)
  have e5 := h σ ε σ one σ ε (by decide) (by decide) (by decide) (by decide)
  have e6 := h ε σ σ one σ σ (by decide) (by decide) (by decide) (by decide)
  have e7 := h σ ε σ ε σ one (by decide) (by decide) (by decide) (by decide)
  have e8 := h ε σ σ ε σ σ (by decide) (by decide) (by decide) (by decide)
  have e9 := h ε ε σ σ one σ (by decide) (by decide) (by decide) (by decide)
  have e10 := h σ ε ε σ σ σ (by decide) (by decide) (by decide) (by decide)
  simp [sum_univ, kitaevF, fusion, hR2] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- R-symbols with trivial exchange with the vacuum that satisfy Kitaev's relations (89), (90)
do not vanish on the triples allowed by the fusion rules. -/
theorem ne_zero_of_braidingRelations {κ : ℂ} {R : Ising → Ising → Ising → ℂ}
    (hR1 : ∀ b, R one b b = 1) (hR2 : ∀ a, R a one a = 1) (h : BraidingRelations κ R)
    {a b c : Ising} (hN : fusion a b c) : R a b c ≠ 0 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4, b5, b6⟩ := h
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have v1 := hR1
  have v2 := hR2
  intro e
  cases a <;> cases b <;> cases c <;> simp [fusion] at hN <;> grind

/-- For the Ising F-symbols with `κ² = 1` and R-symbols with trivial exchange with the vacuum,
the hexagon equations, with invertible exchanges, are equivalent to Kitaev's relations (89),
(90) for the counterclockwise exchanges `R^{ab}_c` and for the clockwise exchanges
`(R^{ba}_c)⁻¹`. -/
theorem hexagon_kitaevF_iff {κ : ℂ} (hκ : κ ^ 2 = 1) {R : Ising → Ising → Ising → ℂ}
    (hR1 : ∀ b, R one b b = 1) (hR2 : ∀ a, R a one a = 1) :
    Hexagon fusion (kitaevF κ) R ↔
      BraidingRelations κ R ∧ BraidingRelations κ fun a b c => (R b a c)⁻¹ := by
  rw [hexagon_iff_ite]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨braidingRelations_of_hexagon_fst hκ hR2 h1,
      braidingRelations_of_hexagon_fst hκ (R := fun a b c => (R b a c)⁻¹) (by simp [hR1]) h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b c hN => ⟨?_, ne_zero_of_braidingRelations hR1 hR2 h1 hN⟩,
      hexagon_fst_of_braidingRelations hκ hR1 hR2 h1,
      hexagon_fst_of_braidingRelations hκ (R := fun a b c => (R b a c)⁻¹) (by simp [hR2])
        (by simp [hR1]) h2⟩
    revert hN
    cases a <;> cases b <;> cases c <;> decide

/-- A phase `θ` with `θ² = κ (1 + iα)/√2` for signs `α`, `κ` is not zero. -/
theorem ne_zero_of_sq_eq {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hθ : θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ)) : θ ≠ 0 := by
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := I_mul_I
  rintro rfl
  grind

/-- The R-symbols `kitaevR θ α κ` with signs `α`, `κ` satisfy Kitaev's relations (89), (90)
if and only if `θ² = κ (1 + iα)/√2`. -/
theorem braidingRelations_kitaevR_iff {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1) :
    BraidingRelations κ (kitaevR θ α κ) ↔ θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ) := by
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := I_mul_I
  constructor
  · rintro ⟨⟨a1, -⟩, -⟩
    simp only [kitaevR] at a1
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      grind
    grind
  · intro hθ
    have hθ0 := ne_zero_of_sq_eq hα hκ hθ
    simp only [BraidingRelations, kitaevR]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The clockwise exchanges `(R^{ba}_c)⁻¹` of the R-symbols `kitaevR θ α κ` with signs `α`, `κ`
satisfy Kitaev's relations (89), (90) if and only if `θ² = κ (1 + iα)/√2`. -/
theorem braidingRelations_inv_kitaevR_iff {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1) :
    BraidingRelations κ (fun a b c => (kitaevR θ α κ b a c)⁻¹) ↔
      θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ) := by
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := I_mul_I
  have hκi : κ⁻¹ = κ := inv_eq_of_mul_eq_one_right (by rw [← hκ, pow_two])
  have e1 : (-(I * α))⁻¹ = -(I * -α) :=
    inv_eq_of_mul_eq_one_right (by linear_combination hα - α ^ 2 * hI)
  have e2 : (κ * θ⁻¹)⁻¹ = κ * θ⁻¹⁻¹ := by rw [mul_inv, hκi]
  have e3 : (κ * θ ^ 3)⁻¹ = κ * θ⁻¹ ^ 3 := by rw [mul_inv, hκi, inv_pow]
  have e4 : (-1 : ℂ)⁻¹ = -1 := by norm_num
  have key : BraidingRelations κ (fun a b c => (kitaevR θ α κ b a c)⁻¹) ↔
      BraidingRelations κ (kitaevR θ⁻¹ (-α) κ) := by
    simp only [BraidingRelations, kitaevR, e1, e2, e3, e4]
  rw [key, braidingRelations_kitaevR_iff (by simpa using hα) hκ]
  constructor <;> intro h
  · have hθ0 : θ ≠ 0 := by
      rintro rfl
      simp only [inv_zero] at h
      grind
    grind
  · have hθ0 := ne_zero_of_sq_eq hα hκ h
    grind

/-- The Ising F-symbols `kitaevF κ` and R-symbols `kitaevR θ α κ` with signs `α`, `κ` satisfy
the two hexagon equations if and only if `θ² = κ (1 + iα)/√2`. -/
theorem hexagon_kitaevR_iff {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1) :
    Hexagon fusion (kitaevF κ) (kitaevR θ α κ) ↔
      θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ) := by
  rw [hexagon_kitaevF_iff hκ (fun b => by simp [kitaevR])
    (fun a => by cases a <;> simp [kitaevR]), braidingRelations_kitaevR_iff hα hκ,
    braidingRelations_inv_kitaevR_iff hα hκ, and_self]

end Anyon.Ising
