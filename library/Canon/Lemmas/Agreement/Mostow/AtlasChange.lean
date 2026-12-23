/-
The identity between two atlases of one smooth structure.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A homeomorphism that carries one atlas into the smooth structure of another

* `RefAgreement.Mostow.exists_diffeomorph_of_mem_maximalAtlas`: a homeomorphism along which the
  charts of the target are smooth charts of the source is a diffeomorphism, and its derivative at
  a point is
  the derivative of a chart of the target composed with it.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace RefAgreement.Mostow

variable {n : ℕ} {M : Type*} {tM : TopologicalSpace M}
  {cM : ChartedSpace (EuclideanSpace ℝ (Fin n)) M} [IsManifold (𝓡 n) ∞ M]
  {M' : Type*} {tM' : TopologicalSpace M'}
  {cM' : ChartedSpace (EuclideanSpace ℝ (Fin n)) M'} [IsManifold (𝓡 n) ∞ M']

omit [IsManifold (𝓡 n) ∞ M] in
/-- A homeomorphism along which every chart of the target is a smooth chart of the source is a
diffeomorphism, and its derivative is read in the chart of the target at the image point. -/
theorem exists_diffeomorph_of_mem_maximalAtlas (h : M ≃ₜ M')
    (hh : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M',
      h.toOpenPartialHomeomorph.trans e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    ∃ F : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M', (∀ x, F x = h x) ∧
      ∀ x, mfderiv (𝓡 n) (𝓡 n) F x =
        (mfderiv (𝓡 n) (𝓡 n) (fun q => chartAt (EuclideanSpace ℝ (Fin n)) (h x) (h q)) x :) := by
  have hs : ContMDiff (𝓡 n) (𝓡 n) ∞ h := fun x => by
    set e := chartAt (EuclideanSpace ℝ (Fin n)) (h x)
    have he : h x ∈ e.source := mem_chart_source _ _
    have hxe : x ∈ (h.toOpenPartialHomeomorph.trans e).source := by simpa using he
    refine ((contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (h x)) (e.map_source he)).comp x
      (contMDiffAt_of_mem_maximalAtlas (hh e (chart_mem_atlas _ _)) hxe)).congr_of_eventuallyEq ?_
    filter_upwards [h.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)]
      with a ha
    exact (e.left_inv ha).symm
  have hs' : ContMDiff (𝓡 n) (𝓡 n) ∞ h.symm := fun y => by
    set e := chartAt (EuclideanSpace ℝ (Fin n)) y
    have he : y ∈ e.source := mem_chart_source _ _
    have hye : e y ∈ (h.toOpenPartialHomeomorph.trans e).target := by simpa using e.map_source he
    refine ((contMDiffAt_symm_of_mem_maximalAtlas (hh e (chart_mem_atlas _ _)) hye).comp y
      (contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas y) he)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds he] with a ha
    change h.symm a = h.symm (e.symm (e a))
    rw [e.left_inv ha]
  refine ⟨⟨h.toEquiv, hs, hs'⟩, fun _ => rfl, fun x => ?_⟩
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) h x := (hs x).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt (𝓡 n) (𝓡 n)
      (fun q => chartAt (EuclideanSpace ℝ (Fin n)) (h x) (h q)) x :=
    (mdifferentiableAt_atlas (chart_mem_atlas _ _) (mem_chart_source _ _)).comp x hd
  change mfderiv (𝓡 n) (𝓡 n) h x = _
  rw [hd.mfderiv, hd'.mfderiv]
  rfl

end RefAgreement.Mostow
