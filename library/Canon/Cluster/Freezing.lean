import Canon.Cluster.QuantumSeed

/-!
# Freezing exchangeable indices of a quantum seed

Some exchangeable indices of a quantum seed can be declared frozen. The exchange matrix loses
their columns, while the compatibility matrix and the toric frame stay as they are.

## Main definitions

* `Cluster.QuantumSeed.freeze`: the seed in which only the indices in a given subset of the
  exchangeable indices remain exchangeable.
-/

namespace Cluster

namespace QuantumSeed

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The quantum seed obtained from `S` by freezing the exchangeable indices outside the subset
`ex'` of `ex`. Its exchange matrix is the matrix of `S` restricted to the columns in `ex'`, its
compatibility matrix and its toric frame are those of `S`. The quantum cluster algebra and the
quantum upper cluster algebra of the frozen seed are its `clusterAlgebra` and
`upperClusterAlgebra`, subalgebras of the same skew field `F`.

See more: muller-skein-cluster-marked-surfaces p.38
See more: muller-skein-cluster-marked-surfaces p.38
Convention: the freezing is given by the set `ex'` of the indices that remain exchangeable; the freezing at a set `s` of exchangeable indices is the case `ex' = ex \ s`. -/
def freeze (S : QuantumSeed v F ex) (ex' : Finset ι) (h : ex' ⊆ ex) : QuantumSeed v F ex' where
  B := S.B.submatrix id (fun j : ex' => (⟨j, h j.2⟩ : ex))
  Λ := S.Λ
  M := S.M
  principal_skew := fun i j => S.principal_skew ⟨i, h i.2⟩ ⟨j, h j.2⟩
  Λ_skew := S.Λ_skew
  compatible := by
    obtain ⟨D, hD, hc⟩ := S.compatible
    refine ⟨D, hD, ?_⟩
    ext a l
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using congrFun (congrFun hc a) ⟨l, h l.2⟩
  M_mul := S.M_mul
  M_linearIndependent := S.M_linearIndependent
  M_fractions := S.M_fractions

end QuantumSeed

end Cluster
