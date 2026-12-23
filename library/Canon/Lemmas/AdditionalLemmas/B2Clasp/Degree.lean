import Canon.Lemmas.QuantumGroup.HighestWeight.TopWeight
import Canon.FurtherNotions.B2Clasp

/-!
# The degree of the irreducible modules of `U_q(sp_4)`

Kuperberg gives the module `V(aλ₁ + bλ₂)` an odd degree if `a` is odd.  The module determines its
degree: it is the parity of the powers of `q` by which `K₁` acts.

## Main results

* `AdditionalLemmas.B2Clasp.even_exponent_iff`
-/

open FurtherNotions.B2Clasp QuantumGroup

namespace AdditionalLemmas.B2Clasp

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- `K₁` acts on the weight vectors of `V(aλ₁ + bλ₂)` by even powers of `q` if `a` is even and by
odd ones if `a` is odd. -/
theorem even_exponent_iff {x : Fin 2 → ℕ} {y : Fin 2 → ℤ} {v : (simpleRep q x).V} (hv : v ≠ 0)
    (h0 : (simpleRep q x).ρ (Uq.K K q _ (Finsupp.single 0 1)) v = ((q ^ y 0 : Kˣ) : K) • v)
    (h1 : (simpleRep q x).ρ (Uq.K K q _ (Finsupp.single 1 1)) v = ((q ^ (2 * y 1) : Kˣ) : K) • v) :
    Even (y 0) ↔ Even (x 0) := by
  have hf : FiniteDimensional K (SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2)
      (CartanDatum.typeB2.weight fun i => x i)) := (simpleRep q x).finite
  have hm : v ∈ weightSpace q (RootDatum.rootLattice CartanDatum.typeB2)
      (SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2)
        (CartanDatum.typeB2.weight fun i => x i)) (CartanDatum.typeB2.weight y) := by
    refine mem_weightSpace_of_single (V := SimpleModule q _ _) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      rw [CartanDatum.weight_single, one_mul]
    · rw [show (CartanDatum.typeB2.d 0 : ℤ) * y 0 = y 0 from one_mul _]
      exact h0
    · exact h1
  obtain ⟨ν, -, h⟩ := exists_of_finrank_weightSpace_simpleModule_ne_zero hq.out fun h =>
    hv ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 h) v hm)
  have h : y 0 = x 0 - (ν 0 * 2 + ν 1 * -2) := (congrFun h 0).trans (by
    rw [Pi.sub_apply, CartanDatum.toWeight_apply, Fin.sum_univ_two]
    rfl)
  simp [h, Int.even_sub, Int.even_add]

end AdditionalLemmas.B2Clasp
