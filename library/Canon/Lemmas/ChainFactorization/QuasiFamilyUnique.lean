/-
The quasi-R-matrix of a reductive datum is the only one.
-/
import Canon.ChainFactorization.RMatrix

/-!
# The quasi-R-matrix of a reductive datum

The quasi-R-matrix of a reductive datum `G` at a unit `q` is a chosen solution of the defining
equations.  They have no other.

## Main results

* `ChainFactorization.isQuasiRMatrix_iff_eq_quasiFamily`
-/

open QuantumGroup
open scoped TensorProduct

namespace ChainFactorization

open Classical in
/-- The chosen quasi-R-matrix is the only family with the property of a quasi-R-matrix. -/
theorem isQuasiRMatrix_iff_eq_quasiFamily {I Λ k : Type*} [Fintype I] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} [CommRing k] {q : kˣ}
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q} :
    RestrictedUq.IsQuasiRMatrix G.cartan k q Θ ↔ Θ = quasiFamily G q :=
  ⟨fun h => h.eq G.isFiniteType isQuasiRMatrix_quasiFamily, fun h => h ▸ isQuasiRMatrix_quasiFamily⟩

end ChainFactorization
