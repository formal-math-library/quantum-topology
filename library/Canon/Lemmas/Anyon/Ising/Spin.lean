/-
Quantum dimensions, Frobenius–Schur indicators and topological spins of the Ising sectors.
-/
import Canon.Lemmas.Anyon.Invariants
import Canon.Lemmas.Anyon.Ising.Hexagon
import Canon.Lemmas.Anyon.Ising.Pentagon
import Canon.Lemmas.Anyon.MultiplicityFree
import Canon.Lemmas.Anyon.UnitaryExchange

/-!
# Quantum dimensions, Frobenius–Schur indicators and topological spins of the Ising sectors

For the F-symbols `kitaevF κ` with a sign `κ` the quantum dimensions are `d_1 = d_ε = 1`,
`d_σ = √2` and the Frobenius–Schur indicators are `κ_1 = κ_ε = 1`, `κ_σ = κ`. For R-symbols
`kitaevR θ α κ` satisfying the hexagon equations, which are then unitary, the topological spins
are `θ_1 = 1`, `θ_ε = -1` and `θ_σ = κ (θ⁻¹ + θ³)/√2`, which is `θ` when `θ² = κ (1 + iα)/√2`.
-/

namespace Anyon.Ising

open Complex

/-- The norm of `κ/√2` is `1/√2` for a phase `κ`. -/
theorem norm_div_sqrt_two {κ : ℂ} (hκ : ‖κ‖ = 1) : ‖κ / ((√2 : ℝ) : ℂ)‖ = (√2)⁻¹ := by
  rw [norm_div, hκ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]

/-- A sign has absolute value `1`. -/
theorem norm_eq_one_of_sq_eq_one {κ : ℂ} (hκ : κ ^ 2 = 1) : ‖κ‖ = 1 := by
  have h : ‖κ‖ ^ 2 = 1 := by rw [← norm_pow, hκ, norm_one]
  nlinarith [norm_nonneg κ]

/-- The quantum dimension of an Ising sector is the inverse absolute value of its amplitude,
for a sign `κ`. -/
theorem quantumDim_kitaevF {κ : ℂ} (hκ : κ ^ 2 = 1) (a : Ising) :
    quantumDim fusion (kitaevF κ) one id a = ‖kitaevF κ a a a a one one‖⁻¹ :=
  quantumDim_eq (pentagon_kitaevF hκ) (unitary_kitaevF hκ)
    (kitaevF_duality (by rintro rfl; norm_num at hκ)) a

/-- The quantum dimension of the vacuum is `1`. -/
theorem quantumDim_one {κ : ℂ} (hκ : κ ^ 2 = 1) : quantumDim fusion (kitaevF κ) one id one = 1 := by
  simp [quantumDim_kitaevF hκ, kitaevF, fusion]

/-- The quantum dimension of the fermion `ε` is `1`. -/
theorem quantumDim_ε {κ : ℂ} (hκ : κ ^ 2 = 1) : quantumDim fusion (kitaevF κ) one id ε = 1 := by
  simp [quantumDim_kitaevF hκ, kitaevF, fusion]

/-- The quantum dimension of the vortex `σ` is `√2`. -/
theorem quantumDim_σ {κ : ℂ} (hκ : κ ^ 2 = 1) : quantumDim fusion (kitaevF κ) one id σ = √2 := by
  have h : kitaevF κ σ σ σ σ one one = κ / ((√2 : ℝ) : ℂ) := by simp [kitaevF, fusion]
  rw [quantumDim_kitaevF hκ, h, norm_div_sqrt_two (norm_eq_one_of_sq_eq_one hκ), inv_inv]

/-- The Frobenius–Schur indicator of an Ising sector is the phase of its amplitude, for a sign
`κ`. -/
theorem frobeniusSchur_kitaevF {κ : ℂ} (hκ : κ ^ 2 = 1) (a : Ising) :
    frobeniusSchur fusion (kitaevF κ) one id a =
      kitaevF κ a a a a one one / ‖kitaevF κ a a a a one one‖ :=
  frobeniusSchur_eq (pentagon_kitaevF hκ) (unitary_kitaevF hκ) (kitaevF_triangle κ)
    (kitaevF_duality (by rintro rfl; norm_num at hκ)) (id_eq a)

/-- The Frobenius–Schur indicator of the vacuum is `1`. -/
theorem frobeniusSchur_one {κ : ℂ} (hκ : κ ^ 2 = 1) :
    frobeniusSchur fusion (kitaevF κ) one id one = 1 := by
  simp [frobeniusSchur_kitaevF hκ, kitaevF, fusion]

/-- The Frobenius–Schur indicator of the fermion `ε` is `1`. -/
theorem frobeniusSchur_ε {κ : ℂ} (hκ : κ ^ 2 = 1) :
    frobeniusSchur fusion (kitaevF κ) one id ε = 1 := by
  simp [frobeniusSchur_kitaevF hκ, kitaevF, fusion]

/-- The Frobenius–Schur indicator of the vortex `σ` is `κ`. -/
theorem frobeniusSchur_σ {κ : ℂ} (hκ : κ ^ 2 = 1) :
    frobeniusSchur fusion (kitaevF κ) one id σ = κ := by
  have h : kitaevF κ σ σ σ σ one one = κ / ((√2 : ℝ) : ℂ) := by simp [kitaevF, fusion]
  have h0 := sqrt_two_ne_zero
  rw [frobeniusSchur_kitaevF hκ, h, norm_div_sqrt_two (norm_eq_one_of_sq_eq_one hκ),
    Complex.ofReal_inv]
  field_simp

/-- The topological spin of an Ising sector for unitary R-symbols satisfying the hexagon
equations, in terms of the quantum dimensions. -/
theorem topologicalSpin_kitaevF {κ : ℂ} (hκ : κ ^ 2 = 1) {R : Ising → Ising → Ising → ℂ}
    (hRu : ∀ a b c, fusion a b c → fusion b a c ∧ ‖R a b c‖ = 1)
    (hR : Hexagon fusion (kitaevF κ) R) (a : Ising) :
    topologicalSpin fusion (kitaevF κ) one id R a =
      (quantumDim fusion (kitaevF κ) one id a : ℂ)⁻¹ *
        ∑ c : Ising, if fusion a a c then
          (quantumDim fusion (kitaevF κ) one id c : ℂ) * R a a c else 0 := by
  have hD : Duality fusion (kitaevF κ) one id :=
    kitaevF_duality (by rintro rfl; norm_num at hκ)
  rw [topologicalSpin, if_pos ⟨pentagon_kitaevF hκ, unitary_kitaevF hκ, kitaevF_triangle κ, hD,
    right_unit_of_exchange hD hRu, hRu, hR⟩]

/-- Ising R-symbols that satisfy the hexagon equations, for signs `α`, `κ`, are unitary. -/
theorem kitaevR_unitary_of_hexagon {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hR : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) (a b c : Ising) (h : fusion a b c) :
    fusion b a c ∧ ‖kitaevR θ α κ a b c‖ = 1 :=
  kitaevR_unitary (norm_eq_one_of_sq_eq_mul hα hκ ((hexagon_kitaevR_iff hα hκ).1 hR))
    (norm_eq_one_of_sq_eq_one hα) (norm_eq_one_of_sq_eq_one hκ) a b c h

/-- The topological spin of the vacuum is `1`. -/
theorem topologicalSpin_one {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hR : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) :
    topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) one = 1 := by
  simp [topologicalSpin_kitaevF hκ (kitaevR_unitary_of_hexagon hα hκ hR) hR, fusion, kitaevR,
    quantumDim_one hκ]

/-- The topological spin of the fermion `ε` is `-1`. -/
theorem topologicalSpin_ε {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hR : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) :
    topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) ε = -1 := by
  simp [topologicalSpin_kitaevF hκ (kitaevR_unitary_of_hexagon hα hκ hR) hR, fusion, kitaevR,
    quantumDim_one hκ, quantumDim_ε hκ]

/-- The topological spin of the vortex `σ` is `(R^{σσ}_1 + R^{σσ}_ε)/√2 = κ (θ⁻¹ + θ³)/√2`. -/
theorem topologicalSpin_σ_eq {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hR : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) :
    topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ =
      (κ * θ⁻¹ + κ * θ ^ 3) / ((√2 : ℝ) : ℂ) := by
  simp [topologicalSpin_kitaevF hκ (kitaevR_unitary_of_hexagon hα hκ hR) hR, sum_univ, fusion,
    kitaevR, quantumDim_one hκ, quantumDim_ε hκ, quantumDim_σ hκ]
  ring

/-- If `θ² = κ (1 + iα)/√2` for signs `α`, `κ`, then the topological spin of the vortex `σ`
is `θ`. -/
theorem topologicalSpin_σ {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hθ : θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ)) :
    topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ = θ := by
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := I_mul_I
  have hθ0 := ne_zero_of_sq_eq hα hκ hθ
  rw [topologicalSpin_σ_eq hα hκ ((hexagon_kitaevR_iff hα hκ).2 hθ)]
  grind

end Anyon.Ising
