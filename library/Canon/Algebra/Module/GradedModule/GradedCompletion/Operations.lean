import Canon.Algebra.Module.GradedModule.GradedCompletion
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Product and coproduct of a graded completion

Let `A = ⨁ᵢ Aᵢ` be a graded vector space over a field `K` and `Â = ∏ᵢ Aᵢ` its graded completion.

* If `A` is a graded algebra, so that `A_p A_q ⊆ A_{p+q}`, then `Â` has the product defined degree
  by degree, `(ab)ₙ = ∑_{p+q=n} a_p b_q`; each of these sums is finite.
* If `A` is a graded coalgebra, so that `δ(Aₙ) ⊆ ⨁_{p+q=n} A_p ⊗ A_q`, then `Â` has the coproduct
  `(δ̂ a)ₙ = δ(aₙ)`, with values in the completed tensor product
  `Â ⊗̂ Â = ∏ₙ ⨁_{p+q=n} A_p ⊗ A_q`, the graded completion of `A ⊗ A`.

## Main definitions

* `DirectSum.GradedCompletion.mul`: the product of the completion of a graded algebra, a bilinear
  map.
* `DirectSum.tensorGrading`: the pieces `⨁_{p+q=n} A_p ⊗ A_q` of `A ⊗ A`.
* `DirectSum.GradedCompletion.comul`: the coproduct of the completion of a graded coalgebra.
-/

universe u v

open TensorProduct

namespace DirectSum

variable {K : Type u} [Field K]

section Mul

variable {B : Type v} [Ring B] [Algebra K B] (ℬ : ℕ → Submodule K B) [SetLike.GradedMul ℬ]

/-- The product of the graded completion of a graded algebra `B = ⨁ᵢ Bᵢ`, where
`B_p B_q ⊆ B_{p+q}`: it is defined degree by degree, `(ab)ₙ = ∑_{p+q=n} a_p b_q`, a finite sum in
`Bₙ`, and it is bilinear. -/
def GradedCompletion.mul :
    GradedCompletion ℬ →ₗ[K] GradedCompletion ℬ →ₗ[K] GradedCompletion ℬ :=
  LinearMap.mk₂ K
    (fun a b n => ⟨∑ ij ∈ Finset.antidiagonal n, (a ij.1 : B) * (b ij.2 : B),
      Submodule.sum_mem _ fun ij hij =>
        Finset.mem_antidiagonal.1 hij ▸ SetLike.mul_mem_graded (a ij.1).2 (b ij.2).2⟩)
    (fun a a' b => funext fun n => Subtype.ext <| by
      simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib])
    (fun c a b => funext fun n => Subtype.ext <| by
      simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, Finset.smul_sum])
    (fun a b b' => funext fun n => Subtype.ext <| by
      simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib])
    (fun c a b => funext fun n => Subtype.ext <| by
      simp only [Pi.smul_apply, Submodule.coe_smul, mul_smul_comm, Finset.smul_sum])

@[simp]
theorem GradedCompletion.coe_mul_apply (a b : GradedCompletion ℬ) (n : ℕ) :
    (GradedCompletion.mul ℬ a b n : B) =
      ∑ ij ∈ Finset.antidiagonal n, (a ij.1 : B) * (b ij.2 : B) :=
  rfl

end Mul

section Comul

variable {A : Type v} [AddCommGroup A] [Module K A] (𝒜 : ℕ → Submodule K A)

/-- The piece of degree `n` of `A ⊗ A` for a graded vector space `A = ⨁ᵢ Aᵢ`: the sum
`⨁_{p+q=n} A_p ⊗ A_q` of the subspaces `A_p ⊗ A_q` of `A ⊗ A`. The graded completion of this
family of pieces is the completed tensor product `Â ⊗̂ Â = ∏ₙ ⨁_{p+q=n} A_p ⊗ A_q`. -/
def tensorGrading (n : ℕ) : Submodule K (A ⊗[K] A) :=
  ⨆ ij ∈ Finset.antidiagonal n,
    LinearMap.range (TensorProduct.map (𝒜 ij.1).subtype (𝒜 ij.2).subtype)

variable [Coalgebra K A]

/-- The coproduct of the graded completion of a graded coalgebra `A = ⨁ᵢ Aᵢ`, where
`δ(Aₙ) ⊆ ⨁_{p+q=n} A_p ⊗ A_q`: the map `δ̂ : Â → Â ⊗̂ Â` with `(δ̂ a)ₙ = δ(aₙ)`, valued in the
completed tensor product `Â ⊗̂ Â = ∏ₙ ⨁_{p+q=n} A_p ⊗ A_q`, the graded completion of `A ⊗ A`. -/
def GradedCompletion.comul
    (h : ∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := K) a ∈ tensorGrading 𝒜 n) :
    GradedCompletion 𝒜 →ₗ[K] GradedCompletion (tensorGrading 𝒜) where
  toFun a n := ⟨Coalgebra.comul (R := K) (a n : A), h n _ (a n).2⟩
  map_add' _ _ := funext fun _ => Subtype.ext <| map_add _ _ _
  map_smul' _ _ := funext fun _ => Subtype.ext <| map_smul _ _ _

@[simp]
theorem GradedCompletion.coe_comul_apply
    (h : ∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := K) a ∈ tensorGrading 𝒜 n)
    (a : GradedCompletion 𝒜) (n : ℕ) :
    (GradedCompletion.comul 𝒜 h a n : A ⊗[K] A) = Coalgebra.comul (R := K) (a n : A) :=
  rfl

end Comul

end DirectSum
