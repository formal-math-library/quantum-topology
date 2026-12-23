import Canon.Lemmas.ComplementaryLemmas.Automorphic.NormGrowth
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A linear representation plus its dual

For a homomorphism `σ : G → GL_n(ℂ)` the sum `σ ⊕ σ*` of `σ` and its dual `g ↦ (σ(g)⁻¹)ᵀ` has image
closed among all `2n × 2n` matrices as soon as the image of `σ` is closed in `GL_n(ℂ)`. So a linear
group with closed image has a norm that tends to infinity, `‖g‖² = Σ |g_{ij}|² + Σ |(g⁻¹)_{ij}|²`.

## Main results

* `ComplementaryLemmas.doubledRep`: the representation `σ ⊕ σ*`.
* `ComplementaryLemmas.isClosed_range_doubledRep`: its image is closed among all matrices.
* `ComplementaryLemmas.re_trace_doubledRep`: the square of its norm.
* `ComplementaryLemmas.doubledRep_mem_unitaryGroup`: it is unitary where `σ` is.
-/

open Function Set Topology
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ}

/-- The homomorphism `u ↦ diag(u, (u⁻¹)ᵀ)` from `GL_n(ℂ)` to `GL_{2n}(ℂ)`. -/
def dualSum (n : ℕ) : GL (Fin n) ℂ →* GL (Fin (n + n)) ℂ :=
  (Units.map (Matrix.reindexRingEquiv ℂ (finSumFinEquiv (m := n) (n := n))).toMonoidHom).comp
    { toFun := fun u =>
        { val := Matrix.fromBlocks u 0 0 ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ
          inv := Matrix.fromBlocks (u⁻¹ : GL (Fin n) ℂ) 0 0 (u : Matrix (Fin n) (Fin n) ℂ)ᵀ
          val_inv := by
            simp only [Matrix.fromBlocks_multiply, ← Matrix.transpose_mul, Units.mul_inv,
              Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
              Matrix.fromBlocks_one]
          inv_val := by
            simp only [Matrix.fromBlocks_multiply, ← Matrix.transpose_mul, Units.inv_mul,
              Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
              Matrix.fromBlocks_one] }
      map_one' := Units.ext (by simp)
      map_mul' := fun u v => Units.ext (by
        simp only [Units.val_mul, mul_inv_rev, Matrix.transpose_mul, Matrix.fromBlocks_multiply,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]) }

/-- The map `(A, B) ↦ diag(A, Bᵀ)` on pairs of matrices. -/
def blockPair (n : ℕ) (p : Matrix (Fin n) (Fin n) ℂ × (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2.unopᵀ)

/-- The map `(A, B) ↦ diag(A, Bᵀ)` is a closed embedding. -/
theorem isClosedEmbedding_blockPair : IsClosedEmbedding (blockPair n) := by
  have hc : Continuous (blockPair n) := by
    refine (Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const
      (MulOpposite.continuous_unop.comp continuous_snd).matrix_transpose).matrix_reindex _ _
  let r : Matrix (Fin (n + n)) (Fin (n + n)) ℂ →
      Matrix (Fin n) (Fin n) ℂ × (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ := fun M =>
    ((M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁,
      MulOpposite.op (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ᵀ)
  have hr : Continuous r := by
    refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
    · exact continuous_matrix fun i j => by
        simp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply]
        fun_prop
    · exact continuous_matrix fun i j => by
        simp only [Matrix.toBlocks₂₂, Matrix.transpose_apply, Matrix.submatrix_apply,
          Matrix.of_apply]
        fun_prop
  have hrl : LeftInverse r (blockPair n) := fun p => by
    refine Prod.ext ?_ (MulOpposite.unop_injective ?_) <;> ext i j <;>
      simp only [r, blockPair, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, MulOpposite.unop_op]
  exact hrl.isClosedEmbedding hr hc

variable {G : Type*} [Group G]

/-- The sum `σ ⊕ σ*` of a homomorphism `σ : G → GL_n(ℂ)` and its dual `g ↦ (σ(g)⁻¹)ᵀ`. -/
def doubledRep (σ : G →* GL (Fin n) ℂ) : G →* GL (Fin (n + n)) ℂ := (dualSum n).comp σ

/-- The matrix of `(σ ⊕ σ*)(g)` is the block matrix of the pair `(σ(g), σ(g)⁻¹)`. -/
theorem coe_doubledRep (σ : G →* GL (Fin n) ℂ) (g : G) :
    (doubledRep σ g : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) =
      blockPair n (Units.embedProduct _ (σ g)) := rfl

/-- `σ ⊕ σ*` has the kernel of `σ`. -/
theorem ker_doubledRep (σ : G →* GL (Fin n) ℂ) : (doubledRep σ).ker = σ.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Units.val_inj, ← Units.val_inj, coe_doubledRep,
    ← map_one (doubledRep σ), coe_doubledRep, map_one]
  rw [isClosedEmbedding_blockPair.injective.eq_iff, Units.embedProduct_injective _ |>.eq_iff,
    Units.val_inj]

variable [TopologicalSpace G]

/-- `σ ⊕ σ*` is continuous when `σ` is. -/
theorem continuous_doubledRep {σ : G →* GL (Fin n) ℂ} (hσ : Continuous σ) :
    Continuous (doubledRep σ) := by
  have h := isClosedEmbedding_blockPair (n := n).continuous.comp Units.continuous_embedProduct
  refine Units.continuous_iff.2 ⟨h.comp hσ, (h.comp (continuous_inv.comp hσ)).congr fun g => ?_⟩
  exact congrArg Units.val (map_inv (dualSum n) (σ g))

omit [TopologicalSpace G] in
/-- If the image of `σ` is closed in `GL_n(ℂ)`, then the image of `σ ⊕ σ*` is closed among all
matrices. -/
theorem isClosed_range_doubledRep {σ : G →* GL (Fin n) ℂ} (hσ : IsClosed (range σ)) :
    IsClosed (range fun g => (doubledRep σ g : Matrix (Fin (n + n)) (Fin (n + n)) ℂ)) := by
  have h : (range fun g => (doubledRep σ g : Matrix (Fin (n + n)) (Fin (n + n)) ℂ)) =
      (fun u => blockPair n (Units.embedProduct _ u)) '' range σ := by
    rw [← range_comp]; rfl
  rw [h]
  exact (isClosedEmbedding_blockPair.comp Units.isClosedEmbedding_embedProduct).isClosedMap _ hσ

omit [TopologicalSpace G] in
/-- The square of the norm of `σ ⊕ σ*` is `Σ |σ(g)_{ij}|² + Σ |σ(g⁻¹)_{ij}|²`. -/
theorem re_trace_doubledRep (σ : G →* GL (Fin n) ℂ) (g : G) :
    (Matrix.trace ((doubledRep σ g : Matrix (Fin (n + n)) (Fin (n + n)) ℂ)ᴴ *
        (doubledRep σ g : Matrix (Fin (n + n)) (Fin (n + n)) ℂ))).re =
      ∑ j, ∑ i, ‖(σ g : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 +
        ∑ j, ∑ i, ‖(σ g⁻¹ : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 := by
  rw [re_trace_conjTranspose_mul_self, coe_doubledRep]
  simp only [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, blockPair, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, norm_zero, Matrix.transpose_apply, Units.embedProduct_apply,
    MulOpposite.unop_op]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    add_zero, zero_add, map_inv]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => ‖((σ g)⁻¹ : GL (Fin n) ℂ).val i j‖ ^ 2)]

omit [TopologicalSpace G] in
/-- `σ ⊕ σ*` is unitary where `σ` is. -/
theorem doubledRep_mem_unitaryGroup (σ : G →* GL (Fin n) ℂ) {g : G}
    (hg : (σ g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (doubledRep σ g : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) ∈
      Matrix.unitaryGroup (Fin (n + n)) ℂ := by
  have h1 : (σ g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (σ g : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 hg
  have h2 : ((σ g)⁻¹ : GL (Fin n) ℂ).val = (σ g : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
    Units.inv_eq_of_mul_eq_one_left h1
  have h3 : ((σ g : Matrix (Fin n) (Fin n) ℂ)ᴴᵀ)ᴴ = (σ g : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
    ext i j
    simp
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, coe_doubledRep, blockPair,
    Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Units.embedProduct_apply, MulOpposite.unop_op, h2, h3, ← Matrix.transpose_mul, h1,
    Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.transpose_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

end ComplementaryLemmas
