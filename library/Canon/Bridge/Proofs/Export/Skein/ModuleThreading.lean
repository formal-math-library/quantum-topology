/-
Threaded framed links of three-manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.Skein.SpaceThreading
import Canon.Bridge.Proofs.Skein.Equiv

/-!
# Threaded framed links of three-manifolds in the two parts of the library

The comparison of skein modules, which thickens links, carries the skein threaded along the framed
link of the cores of a family of bands to the skein threaded along the bands.

## Main results

* `Export.skeinModuleEquiv_threadEach`: threadings correspond.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

open Skein Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [I.Boundaryless]
  (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threadings correspond.**  The comparison of skein modules sends the skein threaded along the
cores of a family of bands to the skein threaded along the bands. -/
theorem skeinModuleEquiv_threadEach {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (P : Fin n → Polynomial R) :
    skeinModuleEquiv o hE R A
        (Canon.SkeinModule.threadEach o.toOther A (Canon.bandCoreLink hb) P) =
      threadFamily o A P b := by
  choose C hC hCl using exists_isParallelCopies_linkClass_cable hb
  rw [Canon.SkeinModule.threadEach_eq_sum (K := Canon.bandCoreLink hb) P (L := C) fun i _ => hC i,
    map_sum, threadFamily]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, skeinModuleEquiv_mk o hE R A (C k) _ (hCl k).1]
  rfl

end Export
