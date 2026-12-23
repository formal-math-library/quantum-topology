/-
The smooth observables are quasi-isomorphic to all observables, given local parametrices.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Diagonal
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LinearTranspose

/-!
# The retraction onto the smooth observables

With local parametrices of the linear bracket around every point the inclusion of the observables
with smooth first derivative into all observables is a quasi-isomorphism on every open set.

## Main results

* `BVTheory.IsHamiltonianDifferential.isQuasiIsoOn_of_isLocalParametrix`
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- **The smooth observables are quasi-isomorphic to all observables** for every Hamiltonian
differential, given local parametrices of the linear bracket inside every open set around each of
its points. -/
theorem IsHamiltonianDifferential.isQuasiIsoOn_of_isLocalParametrix {T : LInfinityTheory n M}
    {d : Jet T.bundle → Jet T.bundle} (hd : IsHamiltonianDifferential T d)
    (hpar : ∀ (V : Opens M), ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∃ H, IsLocalParametrix T.density (T.bracket 1).toFieldOp V W H)
    (U : Opens M) :
    IsQuasiIsoOn (T.smoothObservables U) (fun _ => d) (T.observables U) (fun _ => d) id :=
  hd.isQuasiIsoOn_smoothObservables fun V _ _ _ hF hQF =>
    T.exists_sub_opDerivationSmooth_mem_smoothPiece T.exists_isTransposePair_linear (hpar V) hF hQF

end BVTheory
