/-
Kitaev's sixteen-fold way for the Ising anyons: the proof.
-/
import Canon.Anyon.Ising.Statements
import Canon.Lemmas.Anyon.Ising.Sixteen

/-!
# Kitaev's sixteen-fold way: proof

The statement of `Canon.Anyon.Ising.Statements` is assembled from the lemmas of
`Canon.Lemmas.Anyon.Ising`: the pentagon and hexagon equations for the Ising data are solved
there, and the solutions are matched with the odd integers modulo 16.
-/

namespace Anyon.Ising

open Complex Real

set_option linter.auxLemma false in
/-- Kitaev's sixteen-fold way, proved.

Route: as in Kitaev, §8.5–8.6. The pentagon equations (82)–(85) with their solution (86) are
`Anyon.Ising.pentagon_kitaevF`, checked on all admissible labellings. The reduction of the first
hexagon equation to the relations (89), (90) is `Anyon.Ising.hexagon_kitaevF_iff`, and their
solution (91)–(93) is `Anyon.Ising.exists_mem_solutions_of_hexagon`, that every solution has
the form (92), and `Anyon.Ising.braidingRelations_kitaevR_iff` with `Anyon.Ising.solutions_eq`
and `Anyon.Ising.ncard_solutions`. Equation (94) is
`Anyon.Ising.quantumDim_σ` and `Anyon.Ising.frobeniusSchur_σ`, and (95) is
`Anyon.Ising.topologicalSpin_σ`, both computed from the definitions (186), (187), (211); the
parametrisation (96) is `Anyon.Ising.mem_solutions_iff_exists` with
`Anyon.Ising.cexp_eq_cexp_iff`. Departures: the second hexagon equation is not solved separately
but reduced to the first one by inverting the R-symbols
(`Anyon.Ising.braidingRelations_inv_kitaevR_iff`); the value `θ_σ = e^{iπν/8}`, which Kitaev
obtains from the Chern number through his Eq. (62), enters only as the parameter `ν`, and (215)
is not used.

The set of solutions is written with the case analysis on triples that the statement itself
generates, so that the two statements are the same term. -/
theorem kitaev_sixteenfold_way_proved :
    let S : Set (ℂ × ℂ × ℂ) := {x : ℂ × ℂ × ℂ |
      kitaev_sixteenfold_way.match_1 (fun _ => Prop) x fun θ α κ =>
        ‖θ‖ = 1 ∧ (α = 1 ∨ α = -1) ∧ (κ = 1 ∨ κ = -1) ∧
          Pentagon fusion (kitaevF κ) ∧ Hexagon fusion (kitaevF κ) (kitaevR θ α κ)}
    (∀ θ α κ : ℂ, ‖θ‖ = 1 → (α = 1 ∨ α = -1) → (κ = 1 ∨ κ = -1) →
      ((Pentagon fusion (kitaevF κ) ∧ Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) ↔
        θ ^ 2 = κ * cexp (I * α * π / 4))) ∧
    (∀ κ : ℂ, (κ = 1 ∨ κ = -1) → ∀ R : Ising → Ising → Ising → ℂ,
      Hexagon fusion (kitaevF κ) R →
        ∃ θ α : ℂ, (θ, α, κ) ∈ S ∧
          ∀ a b c, fusion a b c → R a b c = kitaevR θ α κ a b c) ∧
    S = {(cexp (I * π * (-7) / 8), 1, 1), (cexp (I * π * (-5) / 8), -1, -1),
         (cexp (I * π * (-3) / 8), 1, -1), (cexp (I * π * (-1) / 8), -1, 1),
         (cexp (I * π * 1 / 8), 1, 1), (cexp (I * π * 3 / 8), -1, -1),
         (cexp (I * π * 5 / 8), 1, -1), (cexp (I * π * 7 / 8), -1, 1)} ∧
    S.ncard = 8 ∧
    (∀ θ α κ : ℂ, (θ, α, κ) ∈ S →
      θ ^ 8 = -1 ∧
      kitaevR θ α κ σ σ one = θ * cexp (-(I * α * π / 4)) ∧
      kitaevR θ α κ σ σ ε = θ * cexp (I * α * π / 4) ∧
      topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ = θ) ∧
    (∀ κ : ℂ, (κ = 1 ∨ κ = -1) →
      quantumDim fusion (kitaevF κ) one id σ = √2 ∧
        frobeniusSchur fusion (kitaevF κ) one id σ = κ) ∧
    (∀ ν : ℤ, Odd ν → ∀ θ α κ : ℂ,
      ((θ, α, κ) ∈ S ∧
          topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ =
            cexp (I * π * ν / 8)) ↔
        (θ = cexp (I * π * ν / 8) ∧ α = (-1) ^ ((ν - 1) / 2) ∧ κ = (-1) ^ ((ν ^ 2 - 1) / 8))) ∧
    (∀ θ α κ : ℂ, (θ, α, κ) ∈ S →
      ∃ ν : ℤ, Odd ν ∧
        θ = cexp (I * π * ν / 8) ∧ α = (-1) ^ ((ν - 1) / 2) ∧ κ = (-1) ^ ((ν ^ 2 - 1) / 8)) ∧
    (∀ ν ν' : ℤ, Odd ν → Odd ν' →
      ((cexp (I * π * ν / 8) = cexp (I * π * ν' / 8) ∧
          ((-1 : ℂ) ^ ((ν - 1) / 2) = (-1) ^ ((ν' - 1) / 2)) ∧
          ((-1 : ℂ) ^ ((ν ^ 2 - 1) / 8) = (-1) ^ ((ν' ^ 2 - 1) / 8))) ↔
        ν ≡ ν' [ZMOD 16])) := by
  intro S
  refine ⟨?_, fun _ hκ _ hR => exists_mem_solutions_of_hexagon hκ hR, solutions_eq,
    ncard_solutions, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ α κ _ hα hκ
    exact pentagon_hexagon_iff hα hκ
  · intro θ α κ h
    exact of_mem_solutions h
  · intro κ hκ
    have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
    exact ⟨quantumDim_σ hκ2, frobeniusSchur_σ hκ2⟩
  · intro ν hν θ α κ
    constructor
    · rintro ⟨hmem, hspin⟩
      obtain ⟨ν₀, -, rfl, rfl, rfl⟩ := mem_solutions_iff_exists.1 hmem
      rw [(of_mem_solutions hmem).2.2.2] at hspin
      have hmod := (cexp_eq_cexp_iff ν₀ ν).1 hspin
      exact ⟨hspin, neg_one_zpow_half_congr hmod, neg_one_zpow_eighth_congr hmod⟩
    · rintro ⟨rfl, rfl, rfl⟩
      have hmem : (cexp (I * π * ν / 8), (-1 : ℂ) ^ ((ν - 1) / 2),
          (-1 : ℂ) ^ ((ν ^ 2 - 1) / 8)) ∈ solutions :=
        mem_solutions_iff_exists.2 ⟨ν, hν, rfl, rfl, rfl⟩
      exact ⟨hmem, (of_mem_solutions hmem).2.2.2⟩
  · intro θ α κ h
    exact mem_solutions_iff_exists.1 h
  · intro ν ν' _ _
    constructor
    · rintro ⟨h, -, -⟩
      exact (cexp_eq_cexp_iff ν ν').1 h
    · intro h
      exact ⟨(cexp_eq_cexp_iff ν ν').2 h, neg_one_zpow_half_congr h,
        neg_one_zpow_eighth_congr h⟩

end Anyon.Ising
