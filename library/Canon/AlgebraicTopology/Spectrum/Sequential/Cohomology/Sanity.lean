import Canon.AlgebraicTopology.Spectrum.Sequential.Cohomology
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.TensorProduct.Maps

section

universe u v

open CategoryTheory Limits Opposite PointedTopCat TensorProduct DualNumber

namespace SequentialPrespectrum

end SequentialPrespectrum

namespace SteenrodAlgebra

open FreeAlgebra

/-- `Sq⁰ = 1` in `A`.
See more: May, A concise course in algebraic topology, §4, prose (p. 226).
Catalogue: ht-con-coproduct-on-the-steenrod-algebra. -/
theorem power_two_zero : power 2 0 = 1 :=
  (RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.power_zero).trans (map_one _)

/-- Helper test algebra map on generators: `Sq⁰ ↦ 1`, `β, Sq¹ ↦ ε`, `Sqⁱ ↦ 0` for `i ≥ 2`.
See more: May, A concise course in algebraic topology, §4, prose (p. 226).
Catalogue: ht-con-coproduct-on-the-steenrod-algebra. -/
noncomputable def detectGen : Generator → DualNumber (ZMod 2)
  | .bockstein => ε
  | .power i => if i = 0 then 1 else if i = 1 then ε else 0

/-- The algebra map `A → 𝔽₂[ε]/ε²` detecting `Sq¹` (it respects the Adem relations).
See more: May, A concise course in algebraic topology, §4, prose (p. 226).
Catalogue: ht-con-coproduct-on-the-steenrod-algebra. -/
noncomputable def detect : SteenrodAlgebra 2 →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) detectGen, fun x y h => by
    cases h with
    | power_zero => simp [detectGen]
    | bockstein_two _ => simp [detectGen]
    | adem_two a b _ ha hab =>
      have hz : ∀ m, 2 ≤ m → detectGen (.power m) = 0 := fun m hm => by
        simp only [detectGen]; rw [if_neg (by omega), if_neg (by omega)]
      simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
      rw [Finset.sum_eq_zero fun j hj => by
        rw [hz _ (by simp only [Finset.mem_range] at hj; omega), zero_mul, smul_zero]]
      rcases Nat.lt_or_ge a 2 with h2 | h2
      · obtain rfl : a = 1 := by omega
        rcases Nat.lt_or_ge b 2 with h3 | h3
        · obtain rfl : b = 1 := by omega
          simp [detectGen, eps_mul_eps]
        · rw [hz b h3, mul_zero]
      · rw [hz a h2, zero_mul]
    | bockstein_sq h => exact absurd rfl h
    | adem_odd _ _ h => exact absurd rfl h
    | adem_odd_bockstein _ _ h => exact absurd rfl h⟩

/-- `ψ(Sq¹) = Sq¹ ⊗ 1 + 1 ⊗ Sq¹` on the free algebra: `Sq¹` is primitive.
See more: May, A concise course in algebraic topology, §4, prose (p. 226).
Catalogue: ht-con-coproduct-on-the-steenrod-algebra. -/
theorem comulFree_power_one :
    comulFree (ι (ZMod 2) (.power 1)) = power 2 1 ⊗ₜ 1 + 1 ⊗ₜ power 2 1 := by
  simp only [comulFree, FreeAlgebra.lift_ι_apply, comulSq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.sub_zero, Nat.sub_self, power_two_zero]
  abel

/-- `ψ(Sq²) = Sq² ⊗ 1 + Sq¹ ⊗ Sq¹ + 1 ⊗ Sq²`: the Cartan middle term is present.
See more: May, A concise course in algebraic topology, §4, prose (p. 226).
Catalogue: ht-con-coproduct-on-the-steenrod-algebra. -/
theorem comulFree_power_two :
    comulFree (ι (ZMod 2) (.power 2)) =
      power 2 2 ⊗ₜ 1 + power 2 1 ⊗ₜ power 2 1 + 1 ⊗ₜ power 2 2 := by
  simp only [comulFree, FreeAlgebra.lift_ι_apply, comulSq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.sub_zero, Nat.sub_self, power_two_zero]
  abel

/-- Non-instance: `ψ(Sq¹) ≠ Sq¹ ⊗ 1` (the coproduct is not the left inclusion `a ↦ a ⊗ 1`).
See more: May, A concise course in algebraic topology, §4, prose (p. 226).
Catalogue: ht-con-coproduct-on-the-steenrod-algebra. -/
theorem comulFree_power_one_ne : comulFree (ι (ZMod 2) (.power 1)) ≠ power 2 1 ⊗ₜ 1 := by
  intro h
  have h' := congrArg (Algebra.TensorProduct.productMap detect detect) h
  have hd : detect (power 2 1) = ε := by
    simp [detect, power, RingQuot.liftAlgHom_mkAlgHom_apply, detectGen]
  simp only [comulFree, FreeAlgebra.lift_ι_apply, comulSq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.sub_zero, Nat.sub_self, power_two_zero, map_add,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, hd, one_mul, mul_one] at h'
  have h'' := congrArg TrivSqZeroExt.snd h'
  simp at h''

/-- On `A`, `ψ(Sqᵏ) = Σ_{i+j=k} Sqⁱ ⊗ Sqʲ` for every `k`.
See more: May, A concise course in algebraic topology, §4, prose (p. 226).
Catalogue: ht-con-coproduct-on-the-steenrod-algebra. -/
theorem comul_power (h : ∀ ⦃x y⦄, AdemRel 2 x y → comulFree x = comulFree y) (k : ℕ) :
    comul h (power 2 k) = ∑ x ∈ Finset.antidiagonal k, power 2 x.1 ⊗ₜ power 2 x.2 := by
  simp only [comul, power, RingQuot.liftAlgHom_mkAlgHom_apply, comulFree,
    FreeAlgebra.lift_ι_apply, comulSq]

end SteenrodAlgebra

end
