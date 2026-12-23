/-
Parts of charts with values in the interior of an open set.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Charts inside an open set

Maps into an open set of a manifold with boundary are changed chart by chart, in the part of each
chart where small changes of the reading stay in the set.

## Main definitions

* `DiscEmbedding.chartPart J O y`: that part of the chart at `y`.

## Main results

* `DiscEmbedding.injective_mfderiv_iff_chart`: read in a chart an immersion is an immersion.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {O : Set M} {y : M}

variable (J) in
/-- The part of the chart about `y` over which it has interior values, inside `O`. -/
def chartPart (O : Set M) (y : M) : Set M :=
  (extChartAt J y).source ∩ extChartAt J y ⁻¹'
    interior ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' O)

/-- The part is open. -/
theorem isOpen_chartPart (O : Set M) (y : M) : IsOpen (chartPart J O y) :=
  isOpen_extChartAt_preimage' y isOpen_interior

/-- An interior point of an open set lies in its part. -/
theorem mem_chartPart (hO : IsOpen O) (hy : J.IsInteriorPoint y) (hyO : y ∈ O) :
    y ∈ chartPart J O y := by
  refine ⟨mem_extChartAt_source y, mem_interior_iff_mem_nhds.2 ?_⟩
  have ht : (extChartAt J y).target ∈ 𝓝 (extChartAt J y y) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hy)
  refine Filter.inter_mem ht ((continuousAt_extChartAt_symm y).preimage_mem_nhds ?_)
  rw [extChartAt_to_inv]
  exact hO.mem_nhds hyO

/-- The values of the chart inverse. -/
theorem symm_mem_chartPart {e : EM}
    (he : e ∈ interior ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' O)) :
    (extChartAt J y).symm e ∈ chartPart J O y ∧ (extChartAt J y).symm e ∈ O := by
  have h := interior_subset he
  refine ⟨⟨(extChartAt J y).map_target h.1, ?_⟩, h.2⟩
  rwa [mem_preimage, (extChartAt J y).right_inv h.1]

/-- Read in a chart an immersion is an immersion. -/
theorem injective_mfderiv_iff_chart [IsManifold J ∞ M] {g : P → M} {u : P → EM} {x : P}
    (hx : g x ∈ (extChartAt J y).source) (hg : ContMDiffAt 𝓘(ℝ, P) J ∞ g x)
    (hu : (fun z => extChartAt J y (g z)) =ᶠ[𝓝 x] u) :
    Injective (mfderiv 𝓘(ℝ, P) J g x) ↔ Injective (fderiv ℝ u x) := by
  rw [extChartAt_source] at hx
  have h := mfderiv_comp x ((contMDiffAt_extChartAt' (I := J) (n := ∞) hx).mdifferentiableAt
    (by simp)) (hg.mdifferentiableAt (by simp))
  have hi := isInvertible_mfderiv_extChartAt (I := J) (x := y) (y := g x)
    (by rwa [extChartAt_source])
  rw [show fderiv ℝ u x = mfderiv 𝓘(ℝ, P) 𝓘(ℝ, EM) ((extChartAt J y) ∘ g) x by
    rw [← mfderiv_eq_fderiv]; exact hu.symm.mfderiv_eq, h]
  exact (Injective.of_comp_iff hi.injective _).symm

end DiscEmbedding
