/-
Periodic classes with all jumps in the quadruple of a base.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseFiltering
import Canon.Lemmas.FloerAnalysis.HS.SlidePeriodicClasses

/-!
# The classes of the second and third family of a base

In the quadruple built from a base the slid family differs from the cores in the bands by a
multiple of the sine, and the avoided set misses the window and the bands.  So the model
conditions for periodic classes of index zero with all jumps hold.

## Main results

* `FloerAnalysis.HS.SlideBase.eventually_hasPrescribedJumps`: the classes.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- **Classes with all jumps of a base.**  For small translates every generator of the pair
`(1, 2)` has periodic classes of index zero with all jumps, whatever the first family. -/
theorem eventually_hasPrescribedJumps (hw : range D.w ⊆ K) (a : Fin D.d → Circle → D.Surface) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (hc : ∀ i, Isotopy.IsDiagramFamily D (B.families a η i))
      (hx : ∀ i j, i ≠ j →
        HeegaardFloer.CurveFamily.Crosses (B.families a η i) (B.families a η j))
      (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
        range (B.families a η i m) ∩ range (B.families a η j m') ∩
          range (B.families a η l m'') = ∅)
      (θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2),
      HasPrescribedJumps (familiesQuadruple D (B.families a η) hc hx h3) θ := by
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with η hη hc hx h3 θ
  obtain ⟨p, hp, hout, hold, hslid, hkept⟩ := B.exists_nested_shape hη
  refine (B.slideModel hη hw hc hx h3).hasPrescribedJumps hp hout hold hslid hkept
    (fun m => ?_) (fun l => ⟨0, fun t => ?_⟩) θ
  · have hK : D.w m ∈ K := hw (mem_range_self m)
    refine ⟨fun h => disjoint_left.1 B.disjoint_avoid h hK, fun l => ?_⟩
    rintro ⟨q, hq, he⟩
    exact B.isBandFamily.notMem l.1 q (abs_lt.2 hq.2) (by
      rw [show B.band l.1 q = D.w m from he]; exact hK)
  · simp [slideModel, modelHeight, Isotopy.wave]

end SlideBase

end FloerAnalysis.HS
