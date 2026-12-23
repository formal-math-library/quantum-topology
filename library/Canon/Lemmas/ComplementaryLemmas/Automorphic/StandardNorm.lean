import Canon.Lemmas.ComplementaryLemmas.Automorphic.BlockSum
import Canon.Lemmas.ComplementaryLemmas.Automorphic.DoubledRepresentation
import Canon.Lemmas.PolynomialRep.CompleteReducibility

/-!
# The standard representation of a linear group and its dual

Let `σ : G → GL_n(ℂ)` be a homomorphism whose image is closed in `GL_n(ℂ)` and stable under the
conjugate transpose, for instance the inclusion of `GL_n(ℝ)`. Then `σ ⊕ σ*` is semisimple, and its
image is closed among all matrices. So `G` has a norm that tends to infinity.

## Main results

* `ComplementaryLemmas.isSemisimpleRepresentation_of_conjTranspose`: a representation by a set of matrices
  stable under the conjugate transpose is semisimple.
* `ComplementaryLemmas.isSemisimpleRepresentation_doubledRep`: the same for `σ ⊕ σ*`.
* `ComplementaryLemmas.isClosedEmbedding_map_ofRealHom`: `GL_n(ℝ)` is closed in `GL_n(ℂ)`.
* `ComplementaryLemmas.map_ofRealHom_star`: and stable under the conjugate transpose.
* `ComplementaryLemmas.map_ofRealHom_mem_unitaryGroup`: an orthogonal matrix is unitary.
-/

open Function Set Topology
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ} {G : Type*} [Group G]

/-- A representation by matrices is semisimple if the set of these matrices is stable under the
conjugate transpose. -/
theorem isSemisimpleRepresentation_of_conjTranspose (σ : G →* GL (Fin n) ℂ) (s : G → G)
    (h : ∀ g, (σ (s g) : Matrix (Fin n) (Fin n) ℂ) = (σ g : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    (matrixRep σ).IsSemisimpleRepresentation := by
  have h1 : ∀ g, LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
      (matrixRep σ g) = σ g := fun g => by
    rw [← LinearMap.toMatrix'_toLin' (σ g : Matrix (Fin n) (Fin n) ℂ)]
    rfl
  refine Representation.isSemisimpleRepresentation_of_toMatrix_conjTranspose _
    (Pi.basisFun ℂ (Fin n)) s fun g => ?_
  rw [h1, h1, h]

/-- If the image of `σ` is stable under the conjugate transpose, then `σ ⊕ σ*` is semisimple. -/
theorem isSemisimpleRepresentation_doubledRep (σ : G →* GL (Fin n) ℂ) (s : G → G)
    (h : ∀ g, σ (s g) = star (σ g)) : (matrixRep (doubledRep σ)).IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_conjTranspose _ s fun g => ?_
  rw [coe_doubledRep, coe_doubledRep, h, blockPair, blockPair, Matrix.conjTranspose_reindex,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Units.embedProduct_apply,
    Units.embedProduct_apply, MulOpposite.unop_op, MulOpposite.unop_op, ← star_inv, Units.coe_star,
    Units.coe_star]
  rfl

/-- The inclusion of `GL_n(ℝ)` in `GL_n(ℂ)` is a closed embedding. -/
theorem isClosedEmbedding_map_ofRealHom :
    IsClosedEmbedding (Matrix.GeneralLinearGroup.map (n := Fin n) Complex.ofRealHom) := by
  refine Topology.IsClosedEmbedding.units_map ?_
  have h1 : Continuous fun A : Matrix (Fin n) (Fin n) ℂ => A.map Complex.re :=
    continuous_id.matrix_map Complex.continuous_re
  have h2 : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => A.map Complex.ofReal :=
    continuous_id.matrix_map Complex.continuous_ofReal
  exact Function.LeftInverse.isClosedEmbedding (fun A => by ext i j; simp) h1 h2

/-- The inclusion of `GL_n(ℝ)` in `GL_n(ℂ)` turns the transpose into the conjugate transpose. -/
theorem map_ofRealHom_star (g : GL (Fin n) ℝ) :
    Matrix.GeneralLinearGroup.map Complex.ofRealHom (star g) =
      star (Matrix.GeneralLinearGroup.map Complex.ofRealHom g) := by
  ext i j
  exact (Complex.conj_ofReal _).symm

/-- An orthogonal matrix is a unitary matrix. -/
theorem map_ofRealHom_mem_unitaryGroup {g : GL (Fin n) ℝ}
    (hg : (g : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Matrix.GeneralLinearGroup.map Complex.ofRealHom g : Matrix (Fin n) (Fin n) ℂ) ∈
      Matrix.unitaryGroup (Fin n) ℂ := by
  have h : g * star g = 1 := Units.ext ((Matrix.mem_orthogonalGroup_iff _ _).1 hg)
  rw [Matrix.mem_unitaryGroup_iff, ← Units.coe_star, ← map_ofRealHom_star, ← Units.val_mul,
    ← map_mul, h, map_one, Units.val_one]

end ComplementaryLemmas
