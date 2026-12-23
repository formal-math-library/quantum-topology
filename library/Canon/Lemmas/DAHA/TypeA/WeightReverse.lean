/-
The anti-involution φ on the algebra of the weight lattice.
-/
import Canon.Lemmas.DAHA.TypeA.WeightFaithful
import Canon.Lemmas.DAHA.TypeA.WeightWord

/-!
# The anti-involution on the weight lattice

The anti-involution with `X_1 ↦ Y_1⁻¹` and `T_i ↦ T_i` sends `X_1 ⋯ X_N` and `π^N` to each
other's inverses, so it descends to the weight lattice.  There it keeps the evaluation and
exchanges the letters of the words in `τ₊`, `τ₋`.

## Main definitions and results

* `DAHA.TypeA.weightReverseHom`: the descended anti-involution.
* `DAHA.TypeA.weightEvaluation_weightReverseHom`: it keeps the evaluation.
* `DAHA.TypeA.weightReverseHom_weightTauWord`: it exchanges `τ₊` and `τ₋`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}

/-- The anti-involution `φ` of the algebra on the weight lattice, as a map to the opposite
algebra. -/
def weightReverseHom (n : ℕ) (u v : Kˣ) : WeightAlgebra n u v →ₐ[K] (WeightAlgebra n u v)ᵐᵒᵖ :=
  RingQuot.liftAlgHom K ⟨(AlgHom.op (toWeight n u v)).comp reverseHom, fun a b hab => by
    have h := toWeight_one n u v
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    refine MulOpposite.unop_injective ?_
    show toWeight n u v (reverseHom a).unop = toWeight n u v (reverseHom b).unop
    cases hab with
    | prod_x =>
      rw [map_one, MulOpposite.unop_one, map_one]
      refine (congrArg (fun z : Aᵐᵒᵖˣ => toWeight n u v z.val.unop) reverseHom_liftProd).trans ?_
      exact congrArg Units.val ((map_inv (Units.map (toWeight n u v : A →* WeightAlgebra n u v))
        (piUnit ^ (n + 1))).trans (by rw [h.2, inv_one]))
    | pi_pow =>
      have hp : Units.map ((reverseHom : A →ₐ[K] Aᵐᵒᵖ) : A →* Aᵐᵒᵖ) (piUnit ^ (n + 1)) =
          opUnit (MulOpposite.op (Words.liftProd tUnit xUnit (n + 1))⁻¹) := by
        rw [map_pow, reverseHom_apply.2.1, ← map_pow, ← MulOpposite.op_pow, ← mul_inv_rev,
          inv_pow, rels.pow_x_up le_rfl]
      rw [map_one, MulOpposite.unop_one, map_one]
      refine (congrArg (fun z : Aᵐᵒᵖˣ => toWeight n u v z.val.unop) hp).trans ?_
      exact congrArg Units.val ((map_inv (Units.map (toWeight n u v : A →* WeightAlgebra n u v))
        (Words.liftProd tUnit xUnit (n + 1))).trans (by rw [h.1, inv_one]))⟩

/-- It is induced by the anti-involution of the algebra with `e^N = q`. -/
theorem weightReverseHom_toWeight (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    (weightReverseHom n u v (toWeight n u v a)).unop = toWeight n u v (reverseHom a).unop :=
  congrArg MulOpposite.unop (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ a)

/-- The evaluation on the weight lattice does not see the anti-involution. -/
theorem weightEvaluation_weightReverseHom (hv : (v : K) ^ 2 ≠ 1) (a : WeightAlgebra n u v) :
    weightEvaluation n u v (weightReverseHom n u v a).unop = weightEvaluation n u v a := by
  obtain ⟨a, rfl⟩ : ∃ b, toWeight n u v b = a :=
    RingQuot.mkAlgHom_surjective K (WeightRelation n u v) a
  rw [weightReverseHom_toWeight, weightEvaluation_toWeight, weightEvaluation_toWeight,
    evaluation_reverseHom hv]

/-- The anti-involution exchanges the two letters of a word. -/
theorem weightReverseHom_weightTauWord (g : FreeGroup (Fin 2)) (a : WeightAlgebra n u v) :
    (weightReverseHom n u v (weightTauWord n u v g a)).unop =
      weightTauWord n u v (swapLetters g) (weightReverseHom n u v a).unop := by
  obtain ⟨a, rfl⟩ : ∃ b, toWeight n u v b = a :=
    RingQuot.mkAlgHom_surjective K (WeightRelation n u v) a
  rw [weightTauWord_toWeight, weightReverseHom_toWeight, weightReverseHom_toWeight,
    weightTauWord_toWeight, reverseHom_scalarTauWord]

end DAHA.TypeA
