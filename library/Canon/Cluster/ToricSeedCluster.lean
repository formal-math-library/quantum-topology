/-
The cluster and the coefficients of a quantum seed of Berenstein and Zelevinsky.
-/
import Canon.Cluster.ToricSeed

/-!
# The cluster and the coefficients of a quantum seed

Berenstein and Zelevinsky attach to a quantum seed with toric frame `M` the elements
`X_i = M(e_i)` of the ambient skew field, one for each index `i`, where `e_i` is the `i`-th
standard basis vector.  Together they form the free generating set of the seed; those at the
exchangeable indices form its cluster, and the others are its coefficients.  The three sets do
not depend on the pair of a toric frame and an exchange matrix that gives the seed: a
relabelling of the indices permutes the elements `X_i`.

## Main definitions

* `Cluster.ToricSeed.Labelling.var`: the element `X_i = M(e_i)` of a pair.
* `Cluster.ToricSeed.cluster`: the set of the `X_j` with `j` exchangeable.
* `Cluster.ToricSeed.freeGeneratingSet`: the set of all `X_i`.
* `Cluster.ToricSeed.coefficients`: the free generating set without the cluster.
-/

namespace Cluster

open Skein

namespace ToricSeed

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The element `X_i = M(e_i)` of a pair `(M, B)` of a toric frame and an exchange matrix at the
index `i`: the value of the toric frame at the `i`-th standard basis vector. -/
def Labelling.var (S : Labelling ω ι) (i : ι) :
    QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω :=
  S.M (Pi.single i 1)

/-- A relabelling of the indices by `σ` takes the element `X_i` to the element `X_{σ i}`. -/
theorem Labelling.IsRelabelling.var_apply {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : S.IsRelabelling σ S') (i : ι) : S'.var (σ i) = S.var i := by
  unfold Labelling.var
  rw [h.1]
  congr 1
  funext j
  by_cases hj : j = i
  · rw [hj, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun h' => hj (σ.injective h')]

/-- The cluster of a quantum seed of Berenstein and Zelevinsky in the ambient skew field `F`.
For the quantum seed given by a pair `(M, B̃)` of a toric frame `M` and an exchange matrix `B̃`
whose columns are labelled by the set `ex` of exchangeable indices, it is the subset
`X = {X_j : j ∈ ex}` of `F`, where `X_i = M(e_i)` is the value of the toric frame at the `i`-th
standard basis vector.  It is a subset of the free generating set `X̃ = {X_i}` of the seed, in
which `i` runs over all indices, and its complement `C = X̃ - X` in that set, made up of the
`X_i` with `i` outside `ex`, is the set of coefficients of the seed.

Convention: quantum seeds are those of `Cluster.ToricSeed`, pairs `(M, B̃)` up to relabelling of the indices, which permutes the `X_i` and keeps the cluster; `F` is the skew field of fractions of a quantum torus over `ℤ` with `q ^ (± 1 / 2)` adjoined; the indices form a finite type `ι` in place of `1, …, m`.

See more: berenstein-zelevinsky-quantum-cluster p.12
See more: berenstein-zelevinsky-quantum-cluster p.12 -/
def cluster (s : ToricSeed ω ι) : Set (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) :=
  Quot.lift (fun S : Labelling ω ι => S.var '' (S.ex : Set ι)) (fun S S' ⟨σ, h⟩ => by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ j, (h.2.1 j).2 hj, h.var_apply j⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨σ.symm j, (h.2.1 _).1 ?_, ?_⟩
      · rw [Equiv.apply_symm_apply]
        exact hj
      · rw [← h.var_apply, Equiv.apply_symm_apply]) s

/-- The free generating set `X̃ = {X_i}` of a quantum seed: the elements `X_i = M(e_i)` of a pair
`(M, B̃)` that gives the seed, for all indices `i`. -/
def freeGeneratingSet (s : ToricSeed ω ι) :
    Set (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) :=
  Quot.lift (fun S : Labelling ω ι => Set.range S.var) (fun S S' ⟨σ, h⟩ => by
    rw [← funext h.var_apply]
    exact σ.surjective.range_comp S'.var) s

/-- The set of coefficients of a quantum seed: the complement `C = X̃ - X` of the cluster
`X = {X_j : j ∈ ex}` in the free generating set `X̃ = {X_i}`, made up of the elements
`X_i = M(e_i)` at the indices `i` that are not exchangeable. -/
def coefficients (s : ToricSeed ω ι) :
    Set (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) :=
  freeGeneratingSet s \ cluster s

end ToricSeed

end Cluster
