import Canon.Lemmas.Cuntz.Izumi

/-!
# The substitutions `α_g` of Izumi's system

The substitution `Haagerup.alphaFam g` (`s ↦ s`, `t_h ↦ t_{h-g}`) sends Cuntz families to Cuntz
families, and it is intertwined with Izumi's substitution `Haagerup.rhoFam` by the inversion of
`ZMod 3`: `α_g ρ = ρ α_{-g}` on the generators.
-/

namespace Haagerup

open Cuntz

variable {B : Type*} [Ring B] [StarRing B]

/-- The substitution `α_g` sends Cuntz families to Cuntz families. -/
theorem isCuntzFamily_alphaFam (g : ZMod 3) {v : Letter → B} (hv : IsCuntzFamily v) :
    IsCuntzFamily (alphaFam g v) where
  star_mul i j := by
    cases i <;> cases j <;> simp [hv.star_mul]
  sum_mul_star := by
    rw [Fintype.sum_option, ← hv.sum_mul_star, Fintype.sum_option]
    simp only [alphaFam_none, alphaFam_some]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight g) _ _ fun h => rfl

/-- `α_g ρ = ρ α_{-g}` on the generators. -/
theorem alphaFam_rhoFam [Algebra ℂ B] (g : ZMod 3) (v : Letter → B) :
    alphaFam g (rhoFam v) = rhoFam (alphaFam (-g) v) := by
  funext i
  cases i with
  | none =>
    simp only [alphaFam_none, rhoFam, alphaFam_some, sub_neg_eq_add]
    congr 2
    exact (Fintype.sum_equiv (Equiv.addRight g) _ _ fun h => rfl).symm
  | some h =>
    have e1 : -(h - g) = -h + g := by abel
    have e2 : ∀ a : ZMod 3, a - (h - g) = a - h + g := fun a => by abel
    simp only [alphaFam_some, rhoFam, alphaFam_none, sub_neg_eq_add, e1, e2]

end Haagerup
