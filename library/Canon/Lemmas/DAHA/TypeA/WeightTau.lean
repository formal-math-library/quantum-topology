/-
Cherednik's automorphisms on the weight lattice.
-/
import Canon.Lemmas.DAHA.TypeA.Symmetries

/-!
# The automorphisms `τ₊` and `τ₋` of the algebra on the weight lattice

They are induced by `τ₊` and `τ₋` of the algebra of `GL_N` type, so `τ₊` fixes every `X_b` and
`T_i`, `τ₋` fixes every `T_i`, and the two satisfy the braid relation.

## Main results

* `DAHA.TypeA.weightTauPlus_fixes`: `τ₊` fixes the `X_(i+1)` and the `T_i`.
* `DAHA.TypeA.weightTau_braid`: the relation `τ₊ τ₋⁻¹ τ₊ = τ₋⁻¹ τ₊ τ₋⁻¹`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}

/-- On the image of the algebra of `GL_N` type the map `τ₊` of the weight lattice is `τ₊`. -/
theorem weightTauPlus_toWeight (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    weightTauPlus n u v (toWeight n u v a) = toWeight n u v (plusEquiv (u ^ n)⁻¹ a) :=
  descend_toWeight _ _ a

/-- On the image of the algebra of `GL_N` type the map `τ₋` of the weight lattice is `τ₋`. -/
theorem weightTauMinus_toWeight (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    weightTauMinus n u v (toWeight n u v a) = toWeight n u v (minusEquiv (u ^ n) a) :=
  descend_toWeight _ _ a

/-- The inverse of `τ₋` of the weight lattice is induced by the inverse of `τ₋`. -/
theorem weightTauMinus_symm_toWeight (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    (weightTauMinus n u v).symm (toWeight n u v a) =
      toWeight n u v ((minusEquiv (u ^ n)).symm a) :=
  descend_toWeight _ _ a

/-- `τ₊` of the weight lattice fixes every `X_(i+1)` and every `T_i`. -/
theorem weightTauPlus_fixes (i : ℕ) :
    weightTauPlus n u v (toWeight n u v (x i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
        toWeight n u v (x i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) ∧
      weightTauPlus n u v (toWeight n u v (tUnit i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
        toWeight n u v (tUnit i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) := by
  obtain ⟨hx, -, ht⟩ := piHom_apply (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
    (u ^ n)⁻¹
  refine ⟨?_, ?_⟩ <;> rw [weightTauPlus_toWeight] <;> refine congrArg (toWeight n u v) ?_
  · refine congrArg Units.val (a₁ := Units.map (piHom (n := n) (q := u ^ (2 * (n + 1)))
      (e := u ^ 2) (v := v) (u ^ n)⁻¹).toRingHom.toMonoidHom (x i)) ?_
    rw [x, Words.map_lift]
    exact congrArg₂ (fun a b => Words.lift a b i) (funext ht) hx
  · exact congrArg Units.val (ht i)

/-- `τ₋` of the weight lattice fixes every `T_i`. -/
theorem weightTauMinus_fixes (i : ℕ) :
    weightTauMinus n u v (toWeight n u v (tUnit i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
      toWeight n u v (tUnit i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) := by
  rw [weightTauMinus_toWeight]
  exact congrArg (toWeight n u v) (congrArg Units.val ((xHom_apply _).2.2 i))

/-- **The braid relation** `τ₊ τ₋⁻¹ τ₊ = τ₋⁻¹ τ₊ τ₋⁻¹` on the weight lattice. -/
theorem weightTau_braid (n : ℕ) (u v : Kˣ) :
    weightTauPlus n u v * (weightTauMinus n u v)⁻¹ * weightTauPlus n u v =
      (weightTauMinus n u v)⁻¹ * weightTauPlus n u v * (weightTauMinus n u v)⁻¹ := by
  refine AlgEquiv.ext fun z => ?_
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (WeightRelation n u v) z
  change weightTauPlus n u v ((weightTauMinus n u v).symm
      (weightTauPlus n u v (toWeight n u v a))) =
    (weightTauMinus n u v).symm (weightTauPlus n u v
      ((weightTauMinus n u v).symm (toWeight n u v a)))
  simp only [weightTauPlus_toWeight, weightTauMinus_symm_toWeight]
  exact congrArg (toWeight n u v)
    (DFunLike.congr_fun (scalarTauWord_braid n (u ^ (2 * (n + 1))) (u ^ 2) v (u ^ n)) a)

end DAHA.TypeA
