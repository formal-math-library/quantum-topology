/-
The upper bound of a quantum seed of Berenstein and Zelevinsky.
-/
import Canon.Cluster.ToricSeedMutation
import Canon.Lemmas.Cluster.ToricSeedMutation

/-!
# The upper bound of a quantum seed

Berenstein and Zelevinsky attach to a quantum seed in a skew field the subalgebra of the elements
that are Laurent polynomials in the variables of the seed and also in the variables of each of
the seeds next to it, those obtained by one mutation.  They call it the upper bound of the seed,
or its upper cluster algebra, and prove that it does not change under mutation.

## Main definitions

* `Cluster.ToricSeed.frameTorus M`: the based quantum torus of a toric frame `M`.
* `Cluster.ToricSeed.Labelling.upperBound S`: the upper bound of a pair of a toric frame and an
  exchange matrix.
* `Cluster.ToricSeed.upperBound s`: the upper bound of the quantum seed `s`.
-/

namespace Cluster

open Skein

namespace ToricSeed

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The based quantum torus of a toric frame `M` in the skew field `F`: the subalgebra of `F`
generated over `ℤ[q ^ (± 1 / 2)]` by the values `M(c)` of the frame at all integer vectors `c`. -/
noncomputable def frameTorus
    (M : (ι → ℤ) → QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) :
    Subalgebra (LaurentPolynomial ℤ)
      (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) :=
  Algebra.adjoin (LaurentPolynomial ℤ) (Set.range M)

/-- The upper bound of a pair `(M, B̃)` of a toric frame and an exchange matrix: the intersection
of the based quantum torus of `M` with the based quantum tori of the new toric frames of the
mutations of the pair, in the direction of each exchangeable index. -/
noncomputable def Labelling.upperBound (S : Labelling ω ι) :
    Subalgebra (LaurentPolynomial ℤ) (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) :=
  frameTorus S.M ⊓ ⨅ k : S.ex, frameTorus (S.mutation k).1

/-- Relabelled pairs have the same based quantum torus. -/
theorem Labelling.IsRelabelling.frameTorus_eq {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : S.IsRelabelling σ S') : frameTorus S'.M = frameTorus S.M := by
  unfold frameTorus
  congr 1
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => c (σ i), (h.1 c).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => c (σ.symm i), ?_⟩
    rw [h.1]
    congr 1
    funext i
    rw [Equiv.symm_apply_apply]

/-- The mutations of relabelled pairs in the directions of an index and of its new label have
the same based quantum torus. -/
theorem Labelling.IsRelabelling.frameTorus_mutation_eq {σ : Equiv.Perm ι}
    {S S' : Labelling ω ι} (h : S.IsRelabelling σ S') (k : S.ex) (k' : S'.ex)
    (hk : (k' : ι) = σ k) : frameTorus (S'.mutation k').1 = frameTorus (S.mutation k).1 := by
  unfold frameTorus
  congr 1
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => c (σ i), (h.mutationFrame k k' hk 1 c).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => c (σ.symm i), ?_⟩
    change S'.mutationFrame k' 1 (fun i => c (σ.symm i)) = S.mutationFrame k 1 c
    rw [h.mutationFrame k k' hk 1]
    congr 1
    funext i
    rw [Equiv.symm_apply_apply]

/-- Relabelled pairs have the same upper bound. -/
theorem Labelling.IsRelabelling.upperBound_eq {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : S.IsRelabelling σ S') : S.upperBound = S'.upperBound := by
  unfold Labelling.upperBound
  rw [h.frameTorus_eq]
  congr 1
  apply le_antisymm
  · refine le_iInf fun k' => ?_
    have hk : σ.symm k' ∈ S.ex := (h.2.1 _).1 (by rw [Equiv.apply_symm_apply]; exact k'.2)
    exact iInf_le_of_le ⟨σ.symm k', hk⟩ (le_of_eq
      (h.frameTorus_mutation_eq ⟨_, hk⟩ k' (Equiv.apply_symm_apply σ _).symm).symm)
  · refine le_iInf fun k => ?_
    exact iInf_le_of_le ⟨σ k, (h.2.1 k).2 k.2⟩ (le_of_eq
      (h.frameTorus_mutation_eq k ⟨σ k, (h.2.1 k).2 k.2⟩ rfl))

/-- The upper cluster algebra `U(M, B̃)` of a quantum seed of Berenstein and Zelevinsky, also
called its upper bound: the intersection `ZP[X^{±1}] ∩ ZP[X₁^{±1}] ∩ ⋯ ∩ ZP[Xₙ^{±1}]` of the
based quantum torus of the seed with the based quantum tori of the seeds obtained from it by one
mutation, in the direction of each exchangeable index `k`.  The based quantum torus of a seed
with toric frame `M` is the subalgebra of the ambient skew field generated over
`ℤ[q ^ (± 1 / 2)]` by the values `M(c)`; its elements are the Laurent polynomials in the
elements of the cluster of the seed whose coefficients are Laurent polynomials in the
coefficients of the seed.  So an element lies in the upper bound exactly when it is such a
Laurent polynomial for each of the clusters `X, X₁, …, Xₙ`, where `Xₖ` comes from `X` by
replacing the element `Xₖ` by the new element `Xₖ'` of the mutation in the direction `k`.

Convention: quantum seeds are those of `Cluster.ToricSeed`, pairs `(M, B̃)` up to relabelling of the indices, on which the upper bound does not depend; the mutation is `Cluster.ToricSeed.Labelling.mutation`; the ground ring is the ring of Laurent polynomials in `q ^ (1 / 2)` over the integers.

See more: berenstein-zelevinsky-quantum-cluster p.13
See more: berenstein-zelevinsky-quantum-cluster p.13 -/
noncomputable def upperBound (s : ToricSeed ω ι) :
    Subalgebra (LaurentPolynomial ℤ) (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) :=
  Quot.lift Labelling.upperBound (fun _ _ ⟨_, h⟩ => h.upperBound_eq) s

end ToricSeed

end Cluster
