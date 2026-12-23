/-
Definitions and first lemmas: the orientation of complex framings.
-/
import Canon.Lemmas.InstantonFloer.RelSignCocycle

/-!
# The orientation of complex framings: definitions and first lemmas
-/

open SingularInstanton Matrix

noncomputable section

namespace FarFloer.Taubes

universe u v

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
abbrev part {k : ℕ} (a : Fin k) (x : Fin 2) : Fin (k * 2) :=
  finProdFinEquiv (a, x)

theorem part_divNat_modNat {k : ℕ} (i : Fin (k * 2)) : part i.divNat i.modNat = i :=
  finProdFinEquiv.apply_symm_apply i

theorem divNat_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, x))

theorem val_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x : ℕ) = x + 2 * a := rfl

theorem sum_part {β : Type*} [AddCommMonoid β] {k : ℕ} (f : Fin (k * 2) → β) :
    ∑ i, f i = ∑ a, (f (part a 0) + f (part a 1)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

end FarFloer.Taubes

end
