/-
The late ends of the points of a moduli space and their framings.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.PointFraming
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLines
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation

/-!
# The late ends of the points of a moduli space

A point of a moduli space of index one determines its late end, the pointwise limit in time, and
with it the framing which orients it there.

## Main definitions

* `FarTopology.InstantonClosed.moduliEnd`: the late end of a continuous path of coefficients.

## Main results

* `FarTopology.InstantonClosed.moduliEnd_eq`: it is the late end of any solution giving the point.
* `FarTopology.InstantonClosed.pointFraming_moduliEnd`: the framing carried there by any gauge
  transformation which gives the end.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {d : OrientationData P π} {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
  {c : IrreducibleCriticalClass P' π'}

/-- The pointwise limit of a continuous path of coefficients at late times. -/
def moduliEnd (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) : Form M :=
  fun i y => limUnder atTop fun t => F (t, y) i

omit [CompactSpace M] in
/-- **The late end** of a flow line is the limit of its path of coefficients. -/
theorem moduliEnd_eq {α β : Form M} {B : ℝ → Form M} (hB : H.IsFlowLine α β B)
    {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} (hF : ∀ t y i, F (t, y) i = B t i y) : moduliEnd F = β :=
  funext fun i => funext fun y => (((tendsto_of_isExpSmall (e := e) (Ici_mem_atTop 0)
    tendsto_abs_atTop_atTop hB.2.2.2.2 i y).congr fun t => (hF t y i).symm)).limUnder_eq

omit [CompactSpace M] in
/-- A point of the moduli space has as late end a transform of the representative. -/
theorem exists_moduliEnd_eq (x : moduliSpace H d d' a c) :
    ∃ g ∈ gaugeGroup M, moduliEnd x.1 = gaugeTransform e' g (d'.rep c) := by
  obtain ⟨B, g, hg, hB, hF⟩ := x.2
  exact ⟨g, hg, moduliEnd_eq hB.1 hF⟩

/-- **The framing of a late end** is that of the class, carried by any gauge transformation with
which a solution gives the point. -/
theorem pointFraming_moduliEnd {B : ℝ → Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {α : Form M} (hB : H.IsFlowLine α (gaugeTransform e' g (d'.rep c)) B)
    {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} (hF : ∀ t y i, F (t, y) i = B t i y) :
    pointFraming d' (moduliEnd F) = (d'.framing c).transport (gaugeConj g) (gaugeConj g⁻¹) := by
  rw [moduliEnd_eq hB hF, pointFraming_rep_gauge d' c hg]

/-- The framing of the late end of a point of the moduli space frames its end. -/
theorem isEndFraming_moduliEnd (x : moduliSpace H d d' a c) :
    IsEndFraming P' π' (moduliEnd x.1) (pointFraming d' (moduliEnd x.1)) := by
  obtain ⟨g, hg, hx⟩ := exists_moduliEnd_eq x
  rw [hx]
  exact isEndFraming_pointFraming d' (gaugeTransform_mem_criticalSet P' π' hg
    (rep_mem_criticalSet d' c)) (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg)

end FarTopology.InstantonClosed

end
