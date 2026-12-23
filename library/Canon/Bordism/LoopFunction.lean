/-
Loop functions of a unitary topological quantum field theory in two dimensions.
-/
import Canon.Bordism.CircleHilbertSpace
import Canon.Lemmas.Bordism.LoopCoeffReal

/-!
# Loop functions

Let `T` be a unitary topological quantum field theory in two dimensions, with Hilbert space
`H = T.H circle`.  A connected oriented surface of genus `g` with `n` boundary circles has a
partition function in the space of `n` circles, which is `H^{⊗n}`; it depends only on `g` and
`n`, and is the loop function `Z_{g,n}` of Durhuus and Jonsson.  The coefficients of the loop
functions of genus zero with one, two and three boundary circles in an orthonormal basis of `H`
whose vectors are fixed by the involution `x ↦ x*` are their numbers `d_i`, `q_{ij}` and
`C_{ijk}`.

## Main definition

* `BordismB.UnitarySurfaceTheory.loopFunctions`: the loop functions `Z_{g,n}` and the
  coefficients `d_i`, `q_{ij}`, `C_{ijk}`, with the expansions that define the coefficients,
  their reality and their symmetry.
-/

open scoped TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

/-- The **loop functions `Z_{g,n}` and the coefficients `d_i`, `q_{ij}`, `C_{ijk}`** of a unitary
topological quantum field theory `T` in two dimensions.

The loop function `Z_{g,n}` is the partition function of a connected oriented surface of genus
`g` with `n` boundary circles.  The boundary circles are identified with the standard circle, so
the surface has boundary `(S¹)^{⊗n}` and its partition function lies in the space of `n` circles,
which the theory identifies with `H^{⊗n}` for the Hilbert space `H = T.H circle` (see
`pureTensor`).  All connected surfaces of genus `g` with this boundary belong to one class of
surfaces, `loopSurface g n`, so the partition function does not depend on the surface chosen.
For `n = 0` the loop function is the number `Z_g = Z_{g,0}`, a vector of the space `ℂ` of the
empty manifold.

The coefficients are taken in an orthonormal basis `x` of `H` whose vectors satisfy `x_i* = x_i`
for the involution of `H`, that is, an orthonormal basis of the real subspace `H_R`.  They are
the coefficients of the loop functions of the disc, the cylinder and the sphere with three holes
in the tensor products of the basis vectors, which form orthonormal bases of the spaces of one,
two and three circles.

The value is the family `Z`, the three families `d`, `q`, `C`, the three expansions
`Z_{0,1} = ∑ i, d_i x_i`, `Z_{0,2} = ∑ i j, q_{ij} x_i ⊗ x_j` and
`Z_{0,3} = ∑ i j k, C_{ijk} x_i ⊗ x_j ⊗ x_k`, and the facts that `q_{ij}` and `C_{ijk}` are
real and are unchanged under every permutation of their indices.

See more: durhuus-jonsson-unitary-2d-tft p.6
See more: durhuus-jonsson-unitary-2d-tft p.6
Convention: `Z_{g,n}` is a vector of `T.H ((S¹)^{⊗n})`, the space of `n` standard circles bracketed as `S¹ ⊔ (S¹ ⊔ (⋯ ⊔ ∅))`, which `T.tensor` and `T.unit` identify with `H^{⊗n}`: `x₁ ⊗ ⋯ ⊗ xₙ` is `x₁ ⊗ (x₂ ⊗ (⋯ ⊗ 1))`; for `n = 0`, `T.unit` makes it the number `Z_g`. -/
def loopFunctions (T : UnitarySurfaceTheory) {ι : Type*} [Fintype ι]
    (b : {b : OrthonormalBasis ι ℂ (T.H circle) // ∀ i, T.circleSpace.1.2.2 (b i) = b i}) :
    {p : ((g n : ℕ) → T.H (BraidRep.tensorPow circle n)) × (ι → ℂ) × (ι → ι → ℂ) ×
        (ι → ι → ι → ℂ) //
      p.1 0 1 = ∑ i, p.2.1 i • T.pureTensor ![b.1 i] ∧
      p.1 0 2 = ∑ i, ∑ j, p.2.2.1 i j • T.pureTensor ![b.1 i, b.1 j] ∧
      p.1 0 3 = ∑ i, ∑ j, ∑ k, p.2.2.2 i j k • T.pureTensor ![b.1 i, b.1 j, b.1 k] ∧
      (∀ i j, (p.2.2.1 i j).im = 0) ∧ (∀ i j k, (p.2.2.2 i j k).im = 0) ∧
      (∀ (x : Fin 2 → ι) (σ : Equiv.Perm (Fin 2)),
        p.2.2.1 (x (σ 0)) (x (σ 1)) = p.2.2.1 (x 0) (x 1)) ∧
      ∀ (x : Fin 3 → ι) (σ : Equiv.Perm (Fin 3)),
        p.2.2.2 (x (σ 0)) (x (σ 1)) (x (σ 2)) = p.2.2.2 (x 0) (x 1) (x 2)} :=
  ⟨(T.loopFunction, T.discCoeff b.1, T.cylinderCoeff b.1, T.pantsCoeff b.1),
    (T.sum_discCoeff_smul b.1).symm, (T.sum_cylinderCoeff_smul b.1).symm,
    (T.sum_pantsCoeff_smul b.1).symm, T.cylinderCoeff_im b.1 b.2,
    T.pantsCoeff_im b.1 b.2, apply_perm_two _ (T.cylinderCoeff_symm b.1),
    apply_perm_three _ (T.pantsCoeff_swap_left b.1) (T.pantsCoeff_swap_right b.1)⟩

end UnitarySurfaceTheory

end BordismB
