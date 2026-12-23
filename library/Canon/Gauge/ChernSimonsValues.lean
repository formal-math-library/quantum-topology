/-
The Chern–Simons values of the flat connections over a three-manifold.
-/
import Canon.Gauge.ChernSimons
import Canon.Gauge.DynkinIndex
import Canon.Gauge.SimpleGroup

/-!
# The Chern–Simons values of flat connections

Let `M` be an oriented smooth manifold of dimension three and let `G` be a compact, simple,
simply connected Lie group, given as a group of complex `n × n` matrices.  The Chern–Simons
functional `Gauge.chernSimons` of a connection on the trivial principal `G`-bundle over `M` is
computed with the trace of matrices.  The invariant form that does not depend on the matrices
by which the group is given is the basic one, and the trace form is the Dynkin index
`Gauge.dynkinIndex G` times it.

## Main definitions

* `Gauge.flatChernSimonsValues o G`: the set of values in `ℝ / ℤ` of the Chern–Simons
  functional on the flat `G`-connections, for a compact, simple, simply connected group `G` and a
  closed manifold of dimension three;
  the functional is taken in the basic invariant form of the Lie algebra of `G`, the trace of
  matrices divided by the Dynkin index.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

open Classical in
/-- The Chern–Simons functional of the connection `A` in the basic invariant form of the Lie
algebra of `G`: the number `CS(A) / j`, where `CS(A)` is `Gauge.chernSimons`, computed with the
trace of matrices, and `j` is the Dynkin index `Gauge.dynkinIndex G` of `G` in its matrices.
When the complexified Lie algebra of `G` is simple, the trace form `(X, Y) ↦ tr (X Y)` is `j`
times the invariant form in which the coroot of a long root has square length `2`, and
`CS(A) / j` is the integral `1 / (8 π²) ∫_M ⟨A ∧ dA + (2 / 3) A ∧ A ∧ A⟩` taken in that form.
When `j = 0`, as for a torus, whose Lie algebra has no basic form, the value is `CS(A)`. -/
def flatChernSimonsValues.basic (o : Manifold.Orientation I M) (A : Connection I M G) : ℂ :=
  if dynkinIndex G = 0 then chernSimons o A else chernSimons o A / dynkinIndex G

/-- The classes in `ℝ / ℤ` of the real values of the Chern–Simons functional in the basic
invariant form, `Gauge.flatChernSimonsValues.basic`, on the flat connections of the trivial
principal `G`-bundle over the oriented manifold `M`, for any group `G` of complex matrices: the
classes of the real numbers `x` that are the functional of a flat connection. -/
def flatChernSimonsValues.ofGroup (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) : Set (AddCircle (1 : ℝ)) :=
  {c | ∃ (A : Connection I M G) (x : ℝ), A.IsFlat ∧
    flatChernSimonsValues.basic o A = x ∧ (x : AddCircle (1 : ℝ)) = c}

/-- The **Chern–Simons values** of the flat connections of the trivial principal `G`-bundle over a
closed oriented manifold `M` of dimension three (compact, without boundary), for a compact, simple,
simply connected Lie group `G` of complex matrices: the classes in `ℝ / ℤ` of the real numbers
`1 / (8 π²) ∫_M ⟨A ∧ dA + (2 / 3) A ∧ A ∧ A⟩`, where `A` runs through the flat `G`-connections and
`⟨ , ⟩` is the invariant form in which the coroot of the highest root has square length `2`, the
negative of the basic inner product.  This is `Gauge.flatChernSimonsValues_eq_basicForm`.

The definition takes the numbers `CS(A) / j`, for the functional `CS(A)` with the trace of matrices,
`Gauge.chernSimons`, and the Dynkin index `j`, `Gauge.dynkinIndex G`: the trace form is `j` times
the form `⟨ , ⟩` (`Gauge.trace_mul_eq_dynkinIndex_mul`), and `j = 1` for `SU(n)`.  For other `G` and
`M` the set is empty.

See more: standard; ohtsuki-problems-invariants p.106
Convention: a Lie group is a group of complex matrices; the form is the matrix trace over `Gauge.dynkinIndex G`, minus the basic inner product; the set is empty unless `G` is compact, simple, simply connected and `M` a closed 3-manifold (compact, no boundary, of dimension 3); `CS(A)` is a real number for compact `G`, so every flat connection has a class. -/
def flatChernSimonsValues (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) : Set (AddCircle (1 : ℝ)) :=
  {c | IsCompactSimplyConnectedSimple G ∧
    (CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3) ∧
      c ∈ flatChernSimonsValues.ofGroup o G}

end Gauge
