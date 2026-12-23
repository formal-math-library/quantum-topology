/-
The flat connections on which the gauge group of a simply connected group acts freely.
-/
import Canon.Lemmas.ChernSimons.Prequantum.TrivialBundle
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.SimplyConnected

/-!
# The flat connections with free gauge action

The locally constant central gauge transformations fix every connection.  For a simply connected
group they also act trivially on all Chern–Simons lines, so the subset `𝒜♭_*` consists of all flat
connections on which the gauge group acts freely apart from them.

## Main results

* `ChernSimons.mem_flatStar_iff_of_simplyConnectedSpace`
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

/-- **The gauge group acts freely on `𝒜♭_*`, and on no other flat connection.**  Let `G` be simply
connected.  The connection `A` lies in `𝒜♭_*` exactly when it is flat and only locally constant
central gauge transformations fix it. -/
theorem mem_flatStar_iff_of_simplyConnectedSpace [SimplyConnectedSpace G] {A : P.Connection} :
    A ∈ flatStar D P ↔ A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth ∧
      ∀ φ, P.IsPullback φ A A → P.IsLocallyConstantCentral φ := by
  obtain ⟨s, hs, hsec⟩ := P.exists_smooth_section
  refine and_congr_right fun _ => ⟨fun h φ => (h.1 φ).1, fun h => ⟨fun φ => ?_, fun φ hφ => ?_⟩⟩
  · exact ⟨h φ, fun hφ => hφ.isPullback A⟩
  · exact actsTrivially_of_section D hs hsec (h φ hφ) A

end ChernSimons
