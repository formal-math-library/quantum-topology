/-
The sign of a configuration as an orientation transport.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator
import Canon.FurtherNotions.Agreement.OrientationTransport
import Canon.SeibergWitten.Linearization

/-!
# The sign of a configuration

The sign of a configuration `(ψ, A)` of the Seiberg-Witten equations on a three-manifold is the
orientation transport along the path of the linearised operators `T_(tψ,A)`, `0 ≤ t ≤ 1`.

## Main definitions

* `FurtherNotions.IsMonopoleSign he u c ε`: the sign of the configuration `c`.
-/

open Set MeasureTheory Manifold Quaternion
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

open SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The number `ε` is the *sign* `ε (ψ, A)` of the configuration `c = (ψ, A)`: the orientation
transport along the path of the linearised operators `T_(tψ,A)`, `0 ≤ t ≤ 1`, as self-adjoint
operators in the Hilbert space of square integrable triples with the domain `L²_1`.

See more: bohn-intro-sw-3-manifolds p.55
Convention: the operators are those of `SeibergWitten.linearization`, on a three-manifold with a frame; the scalar product of `L²` is the Euclidean one in the frame. -/
def IsMonopoleSign (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) (ε : ℤ) : Prop :=
  ∃ T : ℝ → ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e),
    (∀ t J, tripleGerm (frameVolume e) (T t J) =
      linearization he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2) J) ∧
      OrientationTransport.IsOrientationTransport (tripleIncl he) T zero_le_one ε

end FurtherNotions
