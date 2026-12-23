/-
The eight solutions of the pentagon and hexagon equations for the Ising data.
-/
import Canon.Lemmas.Anyon.Ising.Solution
import Canon.Lemmas.Anyon.Ising.Spin
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.ModEq

/-!
# The eight solutions of the pentagon and hexagon equations for the Ising data

The Ising F-symbols `kitaevF κ` and R-symbols `kitaevR θ α κ` with signs `α`, `κ` satisfy the
pentagon and hexagon equations if and only if `θ² = κ e^{iαπ/4}`. The solutions are the eight
triples of Kitaev's table (93); they are the triples
`(e^{iπν/8}, (-1)^((ν-1)/2), (-1)^((ν²-1)/8))` for odd integers `ν`, which depend only on `ν`
modulo 16.
-/

namespace Anyon.Ising

open Complex Real

/-! ### Exponentials -/

/-- `-e^x = e^{x + πi}`. -/
theorem neg_cexp_eq_add (x : ℂ) : -cexp x = cexp (x + π * I) := by
  rw [Complex.exp_add, exp_pi_mul_I, mul_neg_one]

/-- `-e^x = e^{x - πi}`. -/
theorem neg_cexp_eq_sub (x : ℂ) : -cexp x = cexp (x - π * I) := by
  rw [Complex.exp_sub, exp_pi_mul_I, div_neg, div_one]

/-- Two phases `e^{iπν/8}`, `e^{iπν'/8}` with integers `ν`, `ν'` are equal if and only if
`ν ≡ ν'` modulo 16. -/
theorem cexp_eq_cexp_iff (ν ν' : ℤ) :
    cexp (I * π * ν / 8) = cexp (I * π * ν' / 8) ↔ ν ≡ ν' [ZMOD 16] := by
  rw [Complex.exp_eq_exp_iff_exists_int, Int.modEq_iff_add_fac]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have h1 : I * π / 8 * ((ν : ℂ) - (ν' + 16 * n)) = 0 := by linear_combination hn
    have h2 : (ν : ℂ) = ((ν' + 16 * n : ℤ) : ℂ) := by
      rcases mul_eq_zero.1 h1 with h | h
      · simp [I_ne_zero, hπ] at h
      · push_cast
        linear_combination h
    have h3 : ν = ν' + 16 * n := by exact_mod_cast h2
    omega
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    push_cast
    ring

/-! ### The signs attached to an odd integer -/

/-- The sign `(-1)^((ν-1)/2)` depends only on `ν` modulo 16. -/
theorem neg_one_zpow_half_congr {ν ν' : ℤ} (h : ν ≡ ν' [ZMOD 16]) :
    (-1 : ℂ) ^ ((ν - 1) / 2) = (-1) ^ ((ν' - 1) / 2) := by
  obtain ⟨t, rfl⟩ := Int.modEq_iff_add_fac.1 h
  have e : (ν + 16 * t - 1) / 2 = (ν - 1) / 2 + 8 * t := by omega
  rw [e, zpow_add₀ (by norm_num), Even.neg_one_zpow (n := 8 * t) ⟨4 * t, by ring⟩, mul_one]

/-- The sign `(-1)^((ν²-1)/8)` depends only on `ν` modulo 16. -/
theorem neg_one_zpow_eighth_congr {ν ν' : ℤ} (h : ν ≡ ν' [ZMOD 16]) :
    (-1 : ℂ) ^ ((ν ^ 2 - 1) / 8) = (-1) ^ ((ν' ^ 2 - 1) / 8) := by
  obtain ⟨t, rfl⟩ := Int.modEq_iff_add_fac.1 h
  have e : ((ν + 16 * t) ^ 2 - 1) / 8 = (ν ^ 2 - 1) / 8 + 2 * (2 * t * ν + 16 * t ^ 2) := by
    rw [show (ν + 16 * t) ^ 2 - 1 = (ν ^ 2 - 1) + 8 * (2 * (2 * t * ν + 16 * t ^ 2)) by ring,
      Int.add_mul_ediv_left _ _ (by norm_num)]
  rw [e, zpow_add₀ (by norm_num),
    Even.neg_one_zpow (n := 2 * (2 * t * ν + 16 * t ^ 2)) ⟨2 * t * ν + 16 * t ^ 2, by ring⟩,
    mul_one]

/-- An odd integer is congruent modulo 16 to one of `-7, -5, -3, -1, 1, 3, 5, 7`. -/
theorem exists_modEq_of_odd {ν : ℤ} (hν : Odd ν) :
    ∃ r : ℤ, (r = -7 ∨ r = -5 ∨ r = -3 ∨ r = -1 ∨ r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) ∧
      ν ≡ r [ZMOD 16] := by
  obtain ⟨k, rfl⟩ := hν
  have h : (2 * k + 1) % 16 = 1 ∨ (2 * k + 1) % 16 = 3 ∨ (2 * k + 1) % 16 = 5 ∨
      (2 * k + 1) % 16 = 7 ∨ (2 * k + 1) % 16 = 9 ∨ (2 * k + 1) % 16 = 11 ∨
      (2 * k + 1) % 16 = 13 ∨ (2 * k + 1) % 16 = 15 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨1, by simp, by unfold Int.ModEq; omega⟩
  · exact ⟨3, by simp, by unfold Int.ModEq; omega⟩
  · exact ⟨5, by simp, by unfold Int.ModEq; omega⟩
  · exact ⟨7, by simp, by unfold Int.ModEq; omega⟩
  · exact ⟨-7, by simp, by unfold Int.ModEq; omega⟩
  · exact ⟨-5, by simp, by unfold Int.ModEq; omega⟩
  · exact ⟨-3, by simp, by unfold Int.ModEq; omega⟩
  · exact ⟨-1, by simp, by unfold Int.ModEq; omega⟩

/-! ### The solutions -/

/-- The Ising F-symbols `kitaevF κ` and R-symbols `kitaevR θ α κ` with signs `α`, `κ` satisfy
the pentagon and hexagon equations if and only if `θ² = κ e^{iαπ/4}`. -/
theorem pentagon_hexagon_iff {θ α κ : ℂ} (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1) :
    (Pentagon fusion (kitaevF κ) ∧ Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) ↔
      θ ^ 2 = κ * cexp (I * α * π / 4) := by
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  rw [cexp_quarter hα, ← mul_div_assoc, ← hexagon_kitaevR_iff hα2 hκ2]
  exact and_iff_right (pentagon_kitaevF hκ2)

/-- A complex number `θ` with `θ² = κ e^{iαπ/4}` for signs `α`, `κ` has modulus one. -/
theorem norm_eq_one_of_sq_eq {θ α κ : ℂ} (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (hθ : θ ^ 2 = κ * cexp (I * α * π / 4)) : ‖θ‖ = 1 := by
  have h1 : ‖κ‖ = 1 := by rcases hκ with rfl | rfl <;> simp
  have h2 : ‖cexp (I * α * π / 4)‖ = 1 := by
    rcases hα with rfl | rfl
    · rw [show I * 1 * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_exp_ofReal_mul_I _
    · rw [show I * (-1) * (π : ℂ) / 4 = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_exp_ofReal_mul_I _
  have h3 : ‖θ‖ ^ 2 = 1 := by rw [← norm_pow, hθ, norm_mul, h1, h2, mul_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg θ) two_ne_zero).1 h3

/-- The set of solutions: the triples `(θ, α, κ)` of a phase `θ` and signs `α`, `κ` for which
the Ising F-symbols `kitaevF κ` and R-symbols `kitaevR θ α κ` satisfy the pentagon and hexagon
equations. -/
def solutions : Set (ℂ × ℂ × ℂ) :=
  {(θ, α, κ) : ℂ × ℂ × ℂ | ‖θ‖ = 1 ∧ (α = 1 ∨ α = -1) ∧ (κ = 1 ∨ κ = -1) ∧
    Pentagon fusion (kitaevF κ) ∧ Hexagon fusion (kitaevF κ) (kitaevR θ α κ)}

/-- A triple `(θ, α, κ)` is a solution if and only if `α`, `κ` are signs and
`θ² = κ e^{iαπ/4}`. -/
theorem mem_solutions_iff {θ α κ : ℂ} :
    (θ, α, κ) ∈ solutions ↔
      (α = 1 ∨ α = -1) ∧ (κ = 1 ∨ κ = -1) ∧ θ ^ 2 = κ * cexp (I * α * π / 4) := by
  constructor
  · rintro ⟨-, hα, hκ, h⟩
    exact ⟨hα, hκ, (pentagon_hexagon_iff hα hκ).1 h⟩
  · rintro ⟨hα, hκ, h⟩
    exact ⟨norm_eq_one_of_sq_eq hα hκ h, hα, hκ, (pentagon_hexagon_iff hα hκ).2 h⟩

/-- Every solution of the hexagon equations for the Ising F-symbols with a sign `κ` has Kitaev's
form (92): on the admissible triples it is `kitaevR θ α κ` for a solution `(θ, α, κ)`. -/
theorem exists_mem_solutions_of_hexagon {κ : ℂ} (hκ : κ = 1 ∨ κ = -1)
    {R : Ising → Ising → Ising → ℂ} (h : Hexagon fusion (kitaevF κ) R) :
    ∃ θ α : ℂ, (θ, α, κ) ∈ solutions ∧
      ∀ a b c, fusion a b c → R a b c = kitaevR θ α κ a b c := by
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  obtain ⟨θ, α, hα, hθ, hR⟩ := exists_eq_kitaevR_of_hexagon hκ2
    (fun b => (vacuum_eq_one_of_hexagon h b).1) (fun a => (vacuum_eq_one_of_hexagon h a).2) h
  have hα' := eq_one_or_eq_neg_one_of_sq_eq hα
  exact ⟨θ, α, mem_solutions_iff.2 ⟨hα', hκ, by rw [cexp_quarter hα', hθ]; ring⟩, hR⟩

/-- The solutions are the eight triples of Kitaev's table (93). -/
theorem solutions_eq :
    solutions =
      {(cexp (I * π * (-7) / 8), 1, 1), (cexp (I * π * (-5) / 8), -1, -1),
       (cexp (I * π * (-3) / 8), 1, -1), (cexp (I * π * (-1) / 8), -1, 1),
       (cexp (I * π * 1 / 8), 1, 1), (cexp (I * π * 3 / 8), -1, -1),
       (cexp (I * π * 5 / 8), 1, -1), (cexp (I * π * 7 / 8), -1, 1)} := by
  have q1 : (1 : ℂ) * cexp (I * 1 * π / 4) = cexp (I * π * 1 / 8) ^ 2 := by
    rw [← Complex.exp_nat_mul, one_mul]
    congr 1
    push_cast
    ring
  have q3 : (-1 : ℂ) * cexp (I * (-1) * π / 4) = cexp (I * π * 3 / 8) ^ 2 := by
    rw [← Complex.exp_nat_mul, neg_one_mul, neg_cexp_eq_add]
    congr 1
    push_cast
    ring
  have q5 : (-1 : ℂ) * cexp (I * 1 * π / 4) = cexp (I * π * 5 / 8) ^ 2 := by
    rw [← Complex.exp_nat_mul, neg_one_mul, neg_cexp_eq_add]
    congr 1
    push_cast
    ring
  have q7 : (1 : ℂ) * cexp (I * (-1) * π / 4) = cexp (I * π * (-1) / 8) ^ 2 := by
    rw [← Complex.exp_nat_mul, one_mul]
    congr 1
    push_cast
    ring
  have n1 : cexp (I * π * (-7) / 8) = -cexp (I * π * 1 / 8) := by
    rw [neg_cexp_eq_sub]
    congr 1
    ring
  have n3 : cexp (I * π * (-5) / 8) = -cexp (I * π * 3 / 8) := by
    rw [neg_cexp_eq_sub]
    congr 1
    ring
  have n5 : cexp (I * π * (-3) / 8) = -cexp (I * π * 5 / 8) := by
    rw [neg_cexp_eq_sub]
    congr 1
    ring
  have n7 : cexp (I * π * 7 / 8) = -cexp (I * π * (-1) / 8) := by
    rw [neg_cexp_eq_add]
    congr 1
    ring
  ext ⟨θ, α, κ⟩
  rw [mem_solutions_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, h⟩
    · rw [q1, sq_eq_sq_iff_eq_or_eq_neg, ← n1] at h
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [q5, sq_eq_sq_iff_eq_or_eq_neg, ← n5] at h
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · rw [q7, sq_eq_sq_iff_eq_or_eq_neg, ← n7] at h
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))
    · rw [q3, sq_eq_sq_iff_eq_or_eq_neg, ← n3] at h
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl, by rw [q1, n1, neg_sq]⟩
    · exact ⟨Or.inr rfl, Or.inr rfl, by rw [q3, n3, neg_sq]⟩
    · exact ⟨Or.inl rfl, Or.inr rfl, by rw [q5, n5, neg_sq]⟩
    · exact ⟨Or.inr rfl, Or.inl rfl, q7.symm⟩
    · exact ⟨Or.inl rfl, Or.inl rfl, q1.symm⟩
    · exact ⟨Or.inr rfl, Or.inr rfl, q3.symm⟩
    · exact ⟨Or.inl rfl, Or.inr rfl, q5.symm⟩
    · exact ⟨Or.inr rfl, Or.inl rfl, by rw [q7, n7, neg_sq]⟩

/-- A nonzero complex number is not its own negative. -/
theorem cexp_ne_neg (x : ℂ) : cexp x ≠ -cexp x := by
  intro h
  have h2 : cexp x = 0 := by linear_combination (1 / 2 : ℂ) * h
  exact Complex.exp_ne_zero x h2

/-- There are exactly eight solutions. -/
theorem ncard_solutions : solutions.ncard = 8 := by
  have d1 : cexp (I * π * (-7) / 8) ≠ cexp (I * π * 1 / 8) := by
    rw [show I * π * (-7) / 8 = I * π * 1 / 8 - π * I by ring, ← neg_cexp_eq_sub]
    exact (cexp_ne_neg _).symm
  have d3 : cexp (I * π * (-5) / 8) ≠ cexp (I * π * 3 / 8) := by
    rw [show I * π * (-5) / 8 = I * π * 3 / 8 - π * I by ring, ← neg_cexp_eq_sub]
    exact (cexp_ne_neg _).symm
  have d5 : cexp (I * π * (-3) / 8) ≠ cexp (I * π * 5 / 8) := by
    rw [show I * π * (-3) / 8 = I * π * 5 / 8 - π * I by ring, ← neg_cexp_eq_sub]
    exact (cexp_ne_neg _).symm
  have d7 : cexp (I * π * (-1) / 8) ≠ cexp (I * π * 7 / 8) := by
    rw [show I * π * 7 / 8 = I * π * (-1) / 8 + π * I by ring, ← neg_cexp_eq_add]
    exact cexp_ne_neg _
  have e : (1 : ℂ) ≠ -1 := by norm_num
  rw [solutions_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
    repeat' constructor
    all_goals
      rintro ⟨h1, h2, h3⟩
      first
        | exact e h2 | exact e.symm h2 | exact e h3 | exact e.symm h3
        | exact d1 h1 | exact d3 h1 | exact d5 h1 | exact d7 h1

/-- The solutions are the triples `(e^{iπν/8}, (-1)^((ν-1)/2), (-1)^((ν²-1)/8))` for odd
integers `ν`. -/
theorem mem_solutions_iff_exists {θ α κ : ℂ} :
    (θ, α, κ) ∈ solutions ↔
      ∃ ν : ℤ, Odd ν ∧ θ = cexp (I * π * ν / 8) ∧ α = (-1) ^ ((ν - 1) / 2) ∧
        κ = (-1) ^ ((ν ^ 2 - 1) / 8) := by
  constructor
  · rw [solutions_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨-7, by decide, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨-5, by decide, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨-3, by decide, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨-1, by decide, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by decide, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by decide, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by decide, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by decide, by norm_num, by norm_num, by norm_num⟩
  · rintro ⟨ν, hν, rfl, rfl, rfl⟩
    obtain ⟨r, hr, hmod⟩ := exists_modEq_of_odd hν
    rw [(cexp_eq_cexp_iff ν r).2 hmod, neg_one_zpow_half_congr hmod,
      neg_one_zpow_eighth_congr hmod, solutions_eq]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- For a solution `(θ, α, κ)`: `θ⁸ = -1`, the exchanges of two vortices are
`R^{σσ}_1 = θ e^{-iαπ/4}` and `R^{σσ}_ε = θ e^{iαπ/4}`, and the topological spin of the vortex
is `θ`. -/
theorem of_mem_solutions {θ α κ : ℂ} (h : (θ, α, κ) ∈ solutions) :
    θ ^ 8 = -1 ∧
      kitaevR θ α κ σ σ one = θ * cexp (-(I * α * π / 4)) ∧
      kitaevR θ α κ σ σ ε = θ * cexp (I * α * π / 4) ∧
      topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ = θ := by
  obtain ⟨hα, hκ, hθ⟩ := mem_solutions_iff.1 h
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hκn : ‖κ‖ = 1 := by rcases hκ with rfl | rfl <;> simp
  have hθ' : θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ) := by
    rw [hθ, cexp_quarter hα, mul_div_assoc]
  have hθ0 := ne_zero_of_sq_eq hα2 hκ2 hθ'
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := I_mul_I
  have hc0 := Complex.exp_ne_zero (I * α * π / 4)
  refine ⟨by grind, ?_, ?_, topologicalSpin_σ hα2 hκ2 hθ'⟩
  · rw [Complex.exp_neg]
    simp only [kitaevR]
    grind
  · simp only [kitaevR]
    grind

end Anyon.Ising
