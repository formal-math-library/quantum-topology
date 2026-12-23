import Canon.GroupCohomology.Cocycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Normalised cocycles

Cocycles of a group with constant coefficients which are trivial at every tuple with an entry `1`.

## Main definitions

* `HigherFusion.IsNormalizedCocycle`: normalised cocycles for the trivial action.
-/

namespace HigherFusion

/-- A cochain `ω` of a group `G` of degree `n`, with values in a commutative group `M` on which `G`
acts trivially, is a *normalised cocycle* when it is a cocycle and is `1` as soon as one of its
arguments is `1`.

Original citation: Milne (2020), Class Field Theory, p.73.
See more: Lischka, Generalised 6j symbols over the category of G-graded vector spaces, arXiv:2409.09055,
§2.1; Takeuchi, A Short Course on Quantum Matrices, Definition 12.1
See more: johnson-freyd-classification-topological-orders p.29
Convention: constant coefficients written multiplicatively; normalised means trivial on every tuple with an entry equal to the identity of `G`. -/
structure IsNormalizedCocycle {G M : Type*} [Group G] [CommGroup M] {n : ℕ}
    (ω : (Fin n → G) → M) : Prop where
  /-- `ω` is a cocycle for the trivial action. -/
  isMulCocycleOf : groupCohomology.IsMulCocycleOf (1 : G →* MulAut M) ω
  /-- `ω` is trivial on a tuple with an entry `1`. -/
  apply_eq_one : ∀ g : Fin n → G, (∃ i, g i = 1) → ω g = 1

/-- The equation of a cocycle of degree `4` for the trivial action. -/
theorem IsNormalizedCocycle.cocycle_eq {G M : Type*} [Group G] [CommGroup M]
    {ω : (Fin 4 → G) → M} (hω : IsNormalizedCocycle ω) (a b c d e : G) :
    ω ![a, b, c, d] * ω ![a, b, c * d, e] * ω ![a * b, c, d, e] =
      ω ![b, c, d, e] * ω ![a, b * c, d, e] * ω ![a, b, c, d * e] := by
  have h := hω.isMulCocycleOf ![a, b, c, d, e]
  have h₀ : (fun i : Fin 4 => (![a, b, c, d, e] : Fin 5 → G) i.succ) = ![b, c, d, e] := by
    funext i; fin_cases i <;> rfl
  have c₀ : Fin.contractNth (0 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a * b, c, d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c₁ : Fin.contractNth (1 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a, b * c, d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c₂ : Fin.contractNth (2 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a, b, c * d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c₃ : Fin.contractNth (3 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a, b, c, d * e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c₄ : Fin.contractNth (4 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a, b, c, d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  change ω (fun i : Fin 4 => (![a, b, c, d, e] : Fin 5 → G) i.succ) *
    ∏ j : Fin 5, ω (Fin.contractNth j (· * ·) ![a, b, c, d, e]) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1)) = 1
    at h
  rw [Fin.prod_univ_five, h₀, c₀, c₁, c₂, c₃, c₄] at h
  norm_num at h
  rw [eq_comm, ← div_eq_one, ← h]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end HigherFusion
