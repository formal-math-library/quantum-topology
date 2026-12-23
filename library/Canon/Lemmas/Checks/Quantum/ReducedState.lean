import Canon.Lemmas.Quantum.ReducedState
import Canon.Lemmas.Quantum.SchmidtSum
import Canon.Quantum.SiteOperator
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The reduced states of a pure state

The reduced state of a vector on a region is the only matrix that gives the expectation values of
all operators on the region.  For a unit vector it is a density matrix, and the reduced states of a
region and of its complement have the same nonzero eigenvalues, hence the same entropy.

* `Checks.ReducedState.eq_reducedState_iff`: the expectation values.
* `Checks.ReducedState.posSemidef_reducedState`: positivity.
* `Checks.ReducedState.vonNeumannEntropy_compl`: the entropy of the complement.
-/

open Quantum Matrix
open scoped ComplexConjugate ComplexOrder

namespace Checks.ReducedState

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] {A B : Finset X} (ψ : EuclideanSpace ℂ (∀ x, L x))

/-- The amplitudes of `ψ` as a matrix: rows are the configurations on `A`, columns those outside. -/
def amplitudes (A : Finset X) : Matrix (∀ i : A, L i) (∀ i : {x // x ∉ A}, L i) ℂ :=
  Matrix.of fun a z => ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z))

/-- The reduced state is the Gram matrix of the rows of the amplitudes. -/
theorem reducedState_eq_mul (A : Finset X) :
    reducedState A ψ = amplitudes ψ A * (amplitudes ψ A)ᴴ := Matrix.ext fun a b => by
  simp [reducedState_eq_sum, amplitudes, Matrix.mul_apply]

/-- The reduced state is positive. -/
theorem posSemidef_reducedState (A : Finset X) : (reducedState A ψ).PosSemidef := by
  rw [reducedState_eq_mul]
  exact posSemidef_self_mul_conjTranspose _

/-- **The reduced state gives the expectation values of the operators on the region,** and it is the
only matrix that does. -/
theorem eq_reducedState_iff {ρ : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ} :
    ρ = reducedState A ψ ↔ ∀ M, (M * ρ).trace = inner ℂ ψ (localOpOn A M ψ) := by
  have h : ∀ M, (M * reducedState A ψ).trace = inner ℂ ψ (localOpOn A M ψ) := fun M => by
    let e := Equiv.piEquivPiSubtypeProd (· ∈ A) L
    have hin : ∀ (a : ∀ i : A, L i) z, (fun i : A => e.symm (a, z) i) = a := fun a z =>
      congrArg Prod.fst (e.apply_symm_apply (a, z))
    have hout : ∀ (a b : ∀ i : A, L i) z w,
        (∀ i, i ∉ A → e.symm (a, z) i = e.symm (b, w) i) ↔ z = w := fun a b z w => by
      simp only [e, funext_iff, Subtype.forall]
      exact forall₂_congr fun i hi => by simp [Equiv.piEquivPiSubtypeProd, hi]
    rw [PiLp.inner_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [localOpOn, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply,
      RCLike.inner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reducedState_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hout, hin, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring_nf
    rfl
  refine ⟨fun hρ M => hρ ▸ h M, fun hρ => (Matrix.ext_iff_trace_mul_left).mpr fun M => ?_⟩
  rw [hρ, h]

/-- **The reduced states of a region and of its complement have the same nonzero eigenvalues,** with
the same multiplicities. -/
theorem charpoly_compl (hB : ∀ x, x ∈ B ↔ x ∉ A) :
    Polynomial.X ^ Fintype.card (∀ i : B, L i) * (reducedState A ψ).charpoly =
      Polynomial.X ^ Fintype.card (∀ i : A, L i) * (reducedState B ψ).charpoly := by
  let e : (∀ i : {x // x ∉ A}, L i) ≃ ∀ i : B, L i :=
    ⟨fun f i => f ⟨i, (hB i).1 i.2⟩, fun f i => f ⟨i, (hB i).2 i.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e' : (∀ i : A, L i) ≃ ∀ i : {x // x ∉ B}, L i :=
    ⟨fun f i => f ⟨i, of_not_not ((hB i).not.1 i.2)⟩, fun f i => f ⟨i, fun h => (hB i).1 h i.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h : amplitudes ψ B = (amplitudes ψ A)ᵀ.reindex e e' := by
    ext b z
    refine congrArg ψ.ofLp (funext fun x => ?_)
    by_cases hx : x ∈ A
    · have hx' : x ∉ B := fun h => (hB x).1 h hx
      simp [Equiv.piEquivPiSubtypeProd, hx, hx', e']
    · have hx' : x ∈ B := (hB x).2 hx
      simp [Equiv.piEquivPiSubtypeProd, hx, hx', e]
  rw [reducedState_eq_mul, reducedState_eq_mul, h, ← Fintype.card_congr e,
    Matrix.charpoly_mul_comm', reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    ← reindex_apply, charpoly_reindex, ← charpoly_transpose ((amplitudes ψ A)ᴴ * _), transpose_mul]
  rfl

/-- **A region and its complement have the same entropy.** -/
theorem vonNeumannEntropy_compl (hB : ∀ x, x ∈ B ↔ x ∉ A) :
    vonNeumannEntropy (reducedState A ψ) = vonNeumannEntropy (reducedState B ψ) := by
  rw [vonNeumannEntropy_reducedState_eq_sum, vonNeumannEntropy_reducedState_eq_sum]
  exact sum_eigenvalues_eq_of_charpoly _ _ (charpoly_compl ψ hB) (by simp)

end Checks.ReducedState
