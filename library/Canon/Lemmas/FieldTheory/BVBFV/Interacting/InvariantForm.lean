/-
The interactions of BF theory and of Chern-Simons theory without a basis.
-/
import Canon.FieldTheory.BVBFV.Interaction
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Two interactions without a basis

The interactions of BF theory and of split Chern–Simons theory are written in a basis of the Lie
algebra.  Fields with values in a real algebra `R` are elements of `R ⊗ 𝔤` and `R ⊗ 𝔤*`, and the
values there are `½ ⟨B, [A, A]⟩` and `⅙ (A, [A, A])`, with bracket and pairing extended to them.

## Main results

* `BVBFV.Interaction.sum_bf`, `BVBFV.Interaction.sum_splitChernSimons`
-/

open scoped Manifold TensorProduct

namespace BVBFV.Interaction

open TensorProduct

variable {n : ℕ} {ι : Type} [Fintype ι] {𝔤 R : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Ring R]
  [Algebra ℝ R]

/-- **The interaction of BF theory is `½ ⟨B, [A, A]⟩`** for all fields `A` and `B` with components
in a real algebra. -/
theorem sum_bf {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    (b : Module.Basis ι ℝ 𝔤) (α β : ι → R) (x : M) (v : Fin 0 → TangentSpace (𝓡∂ (n + 1)) x) :
    ∑ t, (bf n M b).coeff t x v • (List.ofFn fun p => Sum.elim α β ((bf n M b).field t p)).prod =
      (2⁻¹ : ℝ) • TensorProduct.rid ℝ R (map₂ (LinearMap.mul ℝ R) LinearMap.id
        (∑ i, β i ⊗ₜ[ℝ] b.coord i) (map₂ (LinearMap.mul ℝ R)
          (LinearMap.mk₂ ℝ (fun y z : 𝔤 => ⁅y, z⁆) add_lie smul_lie lie_add lie_smul)
          (∑ i, α i ⊗ₜ[ℝ] b i) (∑ i, α i ⊗ₜ[ℝ] b i))) := by
  simp only [map_sum, LinearMap.sum_apply, map₂_apply_tmul, Finset.smul_sum]
  refine (Fintype.sum_prod_type_right _).trans ((Fintype.sum_prod_type_right _).trans
    (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
      fun i _ => ?_))
  simp [bf, List.ofFn_succ, smul_smul]
  rfl

/-- **The interaction of split Chern–Simons theory is `⅙ (A, [A, A])`** for all fields `A` with
components in a real algebra. -/
theorem sum_splitChernSimons {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (β : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (α : ι ⊕ ι → R) (x : M)
    (v : Fin 0 → TangentSpace (𝓡∂ (2 + 1)) x) :
    ∑ t, (splitChernSimons M β e).coeff t x v •
        (List.ofFn fun p => α ((splitChernSimons M β e).field t p)).prod =
      (6⁻¹ : ℝ) • TensorProduct.rid ℝ R (map₂ (LinearMap.mul ℝ R) β
        (∑ i, α i ⊗ₜ[ℝ] e i) (map₂ (LinearMap.mul ℝ R)
          (LinearMap.mk₂ ℝ (fun y z : 𝔤 => ⁅y, z⁆) add_lie smul_lie lie_add lie_smul)
          (∑ i, α i ⊗ₜ[ℝ] e i) (∑ i, α i ⊗ₜ[ℝ] e i))) := by
  simp only [map_sum, LinearMap.sum_apply, map₂_apply_tmul, Finset.smul_sum]
  refine (Fintype.sum_prod_type_right _).trans ((Fintype.sum_prod_type_right _).trans
    (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
      fun i _ => ?_))
  simp [splitChernSimons, List.ofFn_succ, smul_smul]
  rfl

end BVBFV.Interaction
