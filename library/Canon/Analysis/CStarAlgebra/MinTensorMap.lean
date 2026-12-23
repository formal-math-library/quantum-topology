import Canon.Analysis.CStarAlgebra.MinTensor

/-!
# Functoriality of the minimal tensor product in its second factor

A unital `*`-homomorphism `φ : B → B'` gives `id ⊗ φ : A ⊗ B → A ⊗ B'` on minimal tensor products:
a pair of representations of `A` and `B'` pulls back to one of `A` and `B`, so `id ⊗ φ` does not
increase the spatial norm.

## Main definitions

* `CStarMinTensor.mapRight A φ`: the `*`-homomorphism `id ⊗ φ`, with `mapRight_tmul`.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace CStarMinTensor

variable (A : Type u) {B B' : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra B']

/-- `id ⊗ φ` on algebraic tensor products, with values in the minimal tensor product. -/
def algMapRight (φ : B →⋆ₐ[ℂ] B') : A ⊗[ℂ] B →⋆ₐ[ℂ] CStarMinTensor A B' where
  __ := (ofAlgTensor A B').toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ A) φ.toAlgHom)
  map_star' x := by
    change ofAlgTensor A B' (Algebra.TensorProduct.map (AlgHom.id ℂ A) φ.toAlgHom (star x)) =
      star (ofAlgTensor A B' (Algebra.TensorProduct.map (AlgHom.id ℂ A) φ.toAlgHom x))
    rw [← map_star]
    refine congrArg _ ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [TensorProduct.star_tmul, map_star]
    | add y z hy hz => simp [star_add, hy, hz]

/-- `id ⊗ φ` on an elementary tensor. -/
theorem algMapRight_tmul (φ : B →⋆ₐ[ℂ] B') (a : A) (b : B) :
    algMapRight A φ (a ⊗ₜ b) = tmul a (φ b) := rfl

/-- `id ⊗ φ` does not increase the spatial norm. -/
theorem norm_algMapRight_le (φ : B →⋆ₐ[ℂ] B') (x : A ⊗[ℂ] B) :
    ‖algMapRight A φ x‖ ≤ CStarSeminorm.spatial A B x := by
  refine (norm_ofAlgTensor _).le.trans (ciSup_le fun P => ?_)
  let Q : CStarRepPair A B :=
    { H := P.H, K := P.K, left := P.left, right := P.right.comp φ }
  have h : P.tensorHom (Algebra.TensorProduct.map (AlgHom.id ℂ A) φ.toAlgHom x) =
      Q.tensorHom x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  exact (congrArg norm h).le.trans (Q.norm_le_iSup x)

/-- The `*`-homomorphism `id ⊗ φ : A ⊗ B → A ⊗ B'`. -/
def mapRight (φ : B →⋆ₐ[ℂ] B') : CStarMinTensor A B →⋆ₐ[ℂ] CStarMinTensor A B' :=
  (CStarSeminorm.spatial A B).extend (algMapRight A φ) (norm_algMapRight_le A φ)

/-- `(id ⊗ φ) (a ⊗ b) = a ⊗ φ b`. -/
theorem mapRight_tmul (φ : B →⋆ₐ[ℂ] B') (a : A) (b : B) :
    mapRight A φ (tmul a b) = tmul a (φ b) :=
  (CStarSeminorm.spatial A B).extend_toCompletion _ _ _

/-- `id ⊗ φ` is continuous. -/
theorem continuous_mapRight (φ : B →⋆ₐ[ℂ] B') : Continuous (mapRight A φ) :=
  UniformSpace.Completion.continuous_extension

end CStarMinTensor
