/-
Integrals of products of Hodge classes when a marked point is forgotten.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Rational
import Canon.Lemmas.FurtherTheory.DeligneMumford.StringDilaton

/-!
# Forgetting a marked point

The Chern classes of the Hodge bundle are pulled back along the map that forgets a marked point.  So
the string and the dilaton equation hold with any of them inserted.

## Main results

* `GromovWitten.integral_mul_psi_snoc_zero`: the string equation.
* `GromovWitten.integral_mul_psi_snoc_one`: the dilaton equation.
* `GromovWitten.integral_prod_mul_psi_eq_zero`: zero off the dimension.
-/

open Finset FurtherTheory FurtherTheory.DeligneMumford Function ModuliIntersectionData
  StableMappingClass.Moduli StableMappingClass.Recon StableNodalCurve

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The product of the powers of the classes `ψ_i`, by the intersection data. -/
theorem psiProduct_data (k : Fin n → ℕ) :
    psiProduct data (g := g) k = (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod := by
  simp only [psiProduct, psiClass_data]
  rfl

variable (h : 2 < 2 * g + n) {z : evenRing (Moduli g n)} {w : evenRing (Moduli g (n + 1))}
  (hw : evenPullback (data.forget h) z = w)

include hw

/-- The integral over the space with one point more of a class that is pulled back. -/
theorem integral_mul_of_isPushforward {α : ComplexCohomology (Moduli g (n + 1))}
    {β : ComplexCohomology (Moduli g n)}
    (hβ : IsPushforward (data.forget h) (data.integral g (n + 1)) (data.integral g n) α β) :
    integral g (n + 1) (w.1 * α) = integral g n (z.1 * β) :=
  (congrArg _ ((w.2.commute α).trans (congrArg _ (congrArg Subtype.val hw.symm)))).trans
    ((hβ z.1).symm.trans (congrArg _ (z.2.commute β).symm))

/-- **The string equation** with a class of even degree inserted that is pulled back. -/
theorem integral_mul_psi_snoc_zero (k : Fin n → ℕ) :
    integral g (n + 1)
        (w.1 * (List.ofFn fun i => DeligneMumford.psi i ^ (Fin.snoc k 0 : Fin (n + 1) → ℕ) i).prod) =
      ∑ j, if k j = 0 then 0 else integral g n
        (z.1 * (List.ofFn fun i => DeligneMumford.psi i ^ update k j (k j - 1) i).prod) := by
  have hp := isPushforward_psiProduct_snoc_zero isDeligneMumford_data h k
  simp only [psiProduct_data] at hp
  refine (integral_mul_of_isPushforward h hw (β := ∑ j, if k j = 0 then 0 else
    (List.ofFn fun i => DeligneMumford.psi i ^ update k j (k j - 1) i).prod) hp).trans ?_
  rw [mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_zero, map_zero]
  · rfl

/-- **The dilaton equation** with a class of even degree inserted that is pulled back. -/
theorem integral_mul_psi_snoc_one (k : Fin n → ℕ) :
    integral g (n + 1)
        (w.1 * (List.ofFn fun i => DeligneMumford.psi i ^ (Fin.snoc k 1 : Fin (n + 1) → ℕ) i).prod) =
      (2 * g - 2 + n) * integral g n
        (z.1 * (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) := by
  have hp := isPushforward_psiProduct_snoc_succ isDeligneMumford_data h k 0
  rw [kappaClass_zero_eq isDeligneMumford_data
    (psiGluingFacts_of_isDeligneMumford isDeligneMumford_data)
    (forgetFacts_of_isDeligneMumford isDeligneMumford_data)
    (gluingBaseChange_of_isDeligneMumford isDeligneMumford_data) h, smul_one_mul] at hp
  simp only [psiProduct_data] at hp
  refine (integral_mul_of_isPushforward h hw (β := (2 * g - 2 + n : ℂ) •
    (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) hp).trans ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]

omit h hw in
/-- **The dimension**: the integral of a product of classes `λ_j` and `ψ_i` of another degree than
that of `M̄_{g,n}` is zero. -/
theorem integral_prod_mul_psi_eq_zero {c : ℕ → ComplexCohomology (Moduli g n)}
    (hc : IsHodgeClasses c) (l : List ℕ) (k : Fin n → ℕ) (h : l.sum + ∑ i, k i + 3 ≠ 3 * g + n) :
    integral g n ((l.map c).prod * (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) = 0 := by
  by_cases hg : 2 < 2 * g + n
  · have hl : ∀ l : List ℕ, IsPureDegree (2 * l.sum) (l.map c).prod := fun l => by
      induction l with
      | nil => exact isPureDegree_one
      | cons j l ih =>
        rw [List.map_cons, List.prod_cons, List.sum_cons, mul_add]
        exact (eq_hodgeClass_of_isHodgeClasses hc j ▸
          isHodgeFamily_hodgeClass.isPureDegree g n hg j).mul ih
    have hk := isPureDegree_psiProduct data (g := g) k
    rw [psiProduct_data, ← sum_mul] at hk
    obtain ⟨a, ha⟩ := (hl l).mul hk
    exact (congrArg _ ha).trans ((existsUnique_integral g n).choose_spec.1.1 _ a (by omega))
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hg)
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

end GromovWitten
