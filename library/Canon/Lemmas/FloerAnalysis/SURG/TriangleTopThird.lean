/-
The distinguished generator of the meridian family and the third family of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTops

/-!
# The third top

In each tunnel the third graph rises through the core at the angle `π / 3`, and on the torus the
meridian meets the longitude at the origin.  These points are the vertices, between the first and
the third family, of the small triangles at the two other tops.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.topThird`: the tuple.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.topThird_mem`: it is a generator.
* `FloerAnalysis.Surgery.TriangleFrame.isPositiveAt_band`: the bands are positive.
-/

open Set Function Manifold HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

/-- A map with a positive Jacobian at a point of the axis is positively oriented there. -/
theorem Isotopy.isPositiveAt_of_pos {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {G : ℝ × ℝ → S} {s : ℝ} (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, 0))
    (hpos : 0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, 0) ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, 0) ((0 : ℝ), (1 : ℝ)))) :
    Isotopy.IsPositiveAt G s := by
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, 0) =
      fderiv ℝ (fun r => chartAt ℂ (G (s, 0)) (G r)) (s, 0) := by
    rw [hG.mfderiv]
    simp [mfld_simps, Function.comp_def]
    rfl
  show 0 < HS.bandArea G (G (s, 0)) (s, 0)
  rw [HS.bandArea]
  exact h ▸ hpos

namespace Surgery.TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The bands are positive. -/
theorem isPositiveAt_band (i : Fin t) : Isotopy.IsPositiveAt (F.band i) 0 :=
  Isotopy.isPositiveAt_of_pos ((F.isBand i).contMDiff.mdifferentiableAt (by simp))
    (F.band_pos i (0, 0) (by simp))

/-- The tuple of the third pair: the points at the angle `π / 3` of the cores and the origin of
the torus. -/
def topThird : SymmetricProductSpace S (t + 1) :=
  SymmetricProductSpace.mk
    (Fin.snoc (α := fun _ => S) (fun i => F.band i (π / 3, 0)) (F.torus (0, 0)))

/-- **The third top is a generator.** -/
theorem topThird_mem (ε : ℝ) :
    F.topThird ∈
      HeegaardFloer.torus (range ∘ F.meridianSystem) ∩
        HeegaardFloer.torus (range ∘ F.longitudeSystem ε) := by
  refine ⟨⟨_, Fin.lastCases ?_ fun i => ?_, rfl⟩, ⟨_, Fin.lastCases ?_ fun i => ?_, rfl⟩⟩
  · simp only [comp_apply, Fin.snoc_last, meridianSystem, range_meridian]
    exact ⟨_, rfl⟩
  · simp only [comp_apply, Fin.snoc_castSucc, meridianSystem]
    exact F.mem_range_graphCircle_band i (fun _ => rfl) rfl
  · simp only [comp_apply, Fin.snoc_last, longitudeSystem, range_longitude]
    exact ⟨_, rfl⟩
  · simp only [comp_apply, Fin.snoc_castSucc, longitudeSystem]
    refine F.mem_range_graphCircle_band i (fun s => ?_) (by simp)
    rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi]

end Surgery.TriangleFrame

end FloerAnalysis

end
