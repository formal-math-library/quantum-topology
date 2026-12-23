/-
The Pontryagin-Whitehead function on cocycles, for a trivial action.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Extension.Obstruction
import Canon.GroupCohomology.AbelianCohomology
import Canon.Lemmas.ComplementaryLemmas.PontryaginWhitehead.Cocycle
import Mathlib.Tactic.FinCases

/-!
# The Pontryagin-Whitehead function on cocycles

For an abelian 3-cocycle `(ω, c)` on an abelian group `A` with values in `M`, on which a group `G`
acts trivially, the Pontryagin-Whitehead function takes the cochains `L` of degree 2 of `G` with
values in `A` to cochains of degree 4 with values in `M`.  With cochains as functions of tuples it
takes cocycles to cocycles.

## Main results

* `ComplementaryLemmas.PontryaginWhitehead.coboundary_eq_one`: the value at a 2-cocycle is a 4-cocycle.
-/

namespace ComplementaryLemmas.PontryaginWhitehead

open groupCohomology

section Coboundary

variable {G M : Type*} [Group G] [CommGroup M]

/-- The coboundary of a cochain of degree 1, for the trivial action. -/
theorem coboundary_one_apply (f : (Fin 1 → G) → M) (a b : G) :
    mulAutCoboundary (1 : G →* MulAut M) 1 f ![a, b] = f ![b] / f ![a * b] * f ![a] := by
  have e0 : Fin.contractNth 0 (· * ·) ![a, b] = ![a * b] := by
    funext i; fin_cases i; simp [Fin.contractNth]
  have e1 : Fin.contractNth 1 (· * ·) ![a, b] = ![a] := by
    funext i; fin_cases i; simp [Fin.contractNth]
  have e2 : (fun _ => b) = ![b] := by
    funext i; fin_cases i; rfl
  simp [mulAutCoboundary, Fin.prod_univ_two, e0, e1, e2, div_eq_mul_inv, mul_assoc]

/-- The coboundary of a cochain of degree 2, for the trivial action. -/
theorem coboundary_two_apply (f : (Fin 2 → G) → M) (a b c : G) :
    mulAutCoboundary (1 : G →* MulAut M) 2 f ![a, b, c] =
      f ![b, c] * f ![a, b * c] / (f ![a * b, c] * f ![a, b]) := by
  have e0 : Fin.contractNth 0 (· * ·) ![a, b, c] = ![a * b, c] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e1 : Fin.contractNth 1 (· * ·) ![a, b, c] = ![a, b * c] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e2 : Fin.contractNth 2 (· * ·) ![a, b, c] = ![a, b] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  apply Additive.ofMul.injective
  simp [mulAutCoboundary, Fin.prod_univ_three, e0, e1, e2]
  abel

/-- The coboundary of a cochain of degree 3, for the trivial action. -/
theorem coboundary_three_apply (f : (Fin 3 → G) → M) (a b c d : G) :
    mulAutCoboundary (1 : G →* MulAut M) 3 f ![a, b, c, d] =
      f ![b, c, d] * f ![a, b * c, d] * f ![a, b, c] / (f ![a * b, c, d] * f ![a, b, c * d]) := by
  have e0 : Fin.contractNth 0 (· * ·) ![a, b, c, d] = ![a * b, c, d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e1 : Fin.contractNth 1 (· * ·) ![a, b, c, d] = ![a, b * c, d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e2 : Fin.contractNth 2 (· * ·) ![a, b, c, d] = ![a, b, c * d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e3 : Fin.contractNth 3 (· * ·) ![a, b, c, d] = ![a, b, c] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  apply Additive.ofMul.injective
  simp [mulAutCoboundary, Fin.prod_univ_four, e0, e1, e2, e3]
  abel

/-- The coboundary of a cochain of degree 4, for the trivial action. -/
theorem coboundary_four_apply (f : (Fin 4 → G) → M) (a b c d e : G) :
    mulAutCoboundary (1 : G →* MulAut M) 4 f ![a, b, c, d, e] =
      f ![b, c, d, e] * f ![a, b * c, d, e] * f ![a, b, c, d * e] /
        (f ![a * b, c, d, e] * f ![a, b, c * d, e] * f ![a, b, c, d]) := by
  have e0 : Fin.contractNth 0 (· * ·) ![a, b, c, d, e] = ![a * b, c, d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e1 : Fin.contractNth 1 (· * ·) ![a, b, c, d, e] = ![a, b * c, d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e2 : Fin.contractNth 2 (· * ·) ![a, b, c, d, e] = ![a, b, c * d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e3 : Fin.contractNth 3 (· * ·) ![a, b, c, d, e] = ![a, b, c, d * e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e4 : Fin.contractNth 4 (· * ·) ![a, b, c, d, e] = ![a, b, c, d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  apply Additive.ofMul.injective
  simp [mulAutCoboundary, Fin.prod_univ_five, e0, e1, e2, e3, e4]
  abel

end Coboundary

variable {G A M : Type*} [Group G] [CommGroup A] [CommGroup M]

/-- A cochain of degree 2 is a cocycle, for the trivial action, when it satisfies the cocycle
equation of functions of two elements. -/
theorem coboundary_two_eq_one_iff {L : (Fin 2 → G) → A} :
    mulAutCoboundary (1 : G →* MulAut A) 2 L = 1 ↔
      ∀ f g h, L ![f, g] * L ![f * g, h] = L ![g, h] * L ![f, g * h] := by
  refine ⟨fun h a b c => ?_, fun h => funext fun x => ?_⟩
  · have := congrFun h ![a, b, c]
    rw [coboundary_two_apply, Pi.one_apply, div_eq_one] at this
    rw [this, mul_comm]
  · have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hx, coboundary_two_apply, Pi.one_apply, div_eq_one, ← h, mul_comm]

variable {ν : (A → A → A → M) → (A → A → M) → ((Fin 2 → G) → A) → (Fin 4 → G) → M}
  (hν : ∀ ω c L f g h k, ν ω c L ![f, g, h, k] = c (L ![f, g]) (L ![h, k]) *
    (ω (L ![f, g * h * k]) (L ![g * h, k]) (L ![g, h]) /
      ω (L ![f * g * h, k]) (L ![f, g * h]) (L ![g, h])) *
    (ω (L ![f * g, h * k]) (L ![f, g]) (L ![h, k]) /
      ω (L ![f, g * h * k]) (L ![g, h * k]) (L ![h, k])) *
    (ω (L ![f * g * h, k]) (L ![f * g, h]) (L ![f, g]) /
      ω (L ![f * g, h * k]) (L ![h, k]) (L ![f, g])))
  {ω : A → A → A → M} {c : A → A → M} {L : (Fin 2 → G) → A}

include hν

/-- **The Pontryagin-Whitehead function takes cocycles to cocycles.**  Let `(ω, c)` be an abelian
3-cocycle on `A` with values in `M`, and let `ν ω c L` be the cochain of degree 4 with the values
`hν`.  If `L` is a 2-cocycle of `G` with values in `A`, then `ν ω c L` is a 4-cocycle. -/
theorem coboundary_eq_one (hωc : IsAbelianMulCocycle₃ ω c)
    (hL : mulAutCoboundary (1 : G →* MulAut A) 2 L = 1) :
    mulAutCoboundary (1 : G →* MulAut M) 4 (ν ω c L) = 1 := by
  rw [coboundary_two_eq_one_iff] at hL
  funext x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
  rw [hx, coboundary_four_apply, Pi.one_apply, div_eq_one]
  have h := cocycle (σ := (1 : G →* MulAut A)) (γ := 1) (η := 1) hωc (by simp) (by simp)
    (by simp) (by simp) (ν := fun L f g h k => ν ω c (fun x => L (x 0) (x 1)) ![f, g, h, k])
    (fun L f g h k => by simp [hν]) hL (x 0) (x 1) (x 2) (x 3) (x 4)
  have hL' : (fun x => L ![x 0, x 1]) = L := by
    funext x; congr 1; funext i; fin_cases i <;> rfl
  simpa only [hL'] using h

end ComplementaryLemmas.PontryaginWhitehead
