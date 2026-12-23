/-
Marked diagrams and the charts of the surface.
-/
import Canon.Diagram.Marked
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Marked diagrams do not depend on the charts

The curves of a marked diagram are smooth and cross transversally as read in the charts of the
surface. A diffeomorphism takes marked diagrams to marked diagrams, and so two atlases of the same
smooth structure have the same marked diagrams.

## Main statements

* `Checks.MarkedCharts.exists_comp`: the image of a marked diagram under a diffeomorphism.
* `Checks.MarkedCharts.exists_iff`: two atlases of one smooth structure have the same marked
  diagrams.
-/

open scoped Manifold ContDiff

open Diagram

namespace Checks.MarkedCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {n : ℕ}

/-- A diffeomorphism takes the curves and the marks of a marked diagram to those of a marked
diagram. -/
theorem exists_comp {F F' : Type*} [TopologicalSpace F] [ChartedSpace H F] [TopologicalSpace F']
    [ChartedSpace H F'] [IsManifold J ∞ F'] (D : MarkedDiagram J F n) (φ : F ≃ₘ^∞⟮J, J⟯ F') :
    ∃ D' : MarkedDiagram J F' n, (∀ i t, D' i t = φ (D i t)) ∧
      ∀ i t, D'.IsAhead i t ↔ D.IsAhead i t := by
  have := D.isManifold
  have := D.t2Space
  have := φ.toHomeomorph.t2Space
  have hd : ∀ i t, mfderiv 𝓘(ℝ, ℝ) J (fun t => φ (D i t)) t =
      (mfderiv J J φ (D i t)).comp (mfderiv 𝓘(ℝ, ℝ) J (D i) t) := fun i t =>
    mfderiv_comp t (φ.mdifferentiable (by simp) _)
      ((D.contMDiff i).mdifferentiable (by simp) t)
  have hi : ∀ x, Function.Injective (mfderiv J J φ x) := fun x =>
    (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨{
    toFun := fun i t => φ (D i t)
    finrank_eq_two' := D.finrank_eq_two'
    contMDiff' := fun i => φ.contMDiff.comp (D.contMDiff i)
    periodic' := fun i t => congrArg φ (D.periodic i t)
    interior' := fun i t => ((φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      (D.interior' i t)
    mfderiv_ne_zero' := fun i t h => D.mfderiv_ne_zero' i t ?_
    transversal' := fun i j s t h hne => ?_
    no_triple' := fun i j k s t u h h' => D.no_triple (φ.injective h) (φ.injective h')
    IsAhead := D.IsAhead
    isAhead_periodic' := D.isAhead_periodic
    isAhead_crossing' := fun i s h => ?_ }, fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  · rw [hd] at h
    exact ContinuousLinearMap.ext fun v =>
      hi _ ((DFunLike.congr_fun h v).trans (map_zero _).symm)
  · let A : F → E →L[ℝ] E := fun x => mfderiv J J φ x
    have e := φ.injective h
    have hA : ∀ i t, mfderiv 𝓘(ℝ, ℝ) J (fun t => φ (D i t)) t (1 : ℝ) =
        A (D i t) (mfderiv 𝓘(ℝ, ℝ) J (D i) t (1 : ℝ)) := fun i t =>
      DFunLike.congr_fun (hd i t) (1 : ℝ)
    rw [hA, hA, ← e]
    have h1 := (D.transversal e hne).map' (A (D i s)).toLinearMap
      (LinearMap.ker_eq_bot.2 (hi (D i s)))
    refine (congrArg (fun v : Fin 2 → E => LinearIndependent ℝ v) (funext fun k => ?_)).mp h1
    fin_cases k <;> rfl
  · obtain ⟨j, t, h1, h2⟩ := D.isAhead_crossing h
    exact ⟨j, t, congrArg φ h1, h2⟩

/-- A homeomorphism is a diffeomorphism when it takes the charts of an atlas to charts of the
smooth structure. -/
theorem exists_diffeomorph {F F' : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [TopologicalSpace F'] [ChartedSpace H F'] [IsManifold J ∞ F'] (ψ : F ≃ₜ F')
    (h : ∀ e ∈ atlas H F', ψ.toOpenPartialHomeomorph.trans e ∈ IsManifold.maximalAtlas J ∞ F) :
    ∃ φ : F ≃ₘ^∞⟮J, J⟯ F', ∀ x, φ x = ψ x := by
  refine ⟨{ toEquiv := ψ.toEquiv, contMDiff_toFun := fun x => ?_, contMDiff_invFun := fun y => ?_ },
    fun _ => rfl⟩
  · have hx : ψ x ∈ (chartAt H (ψ x)).source := mem_chart_source H _
    have h1 := contMDiffAt_of_mem_maximalAtlas (x := x) (h _ (chart_mem_atlas H (ψ x))) (by simp)
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas (I := J) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (ψ x)) ((chartAt H (ψ x)).map_source hx)
    refine (h2.comp x h1).congr_of_eventuallyEq ?_
    filter_upwards [ψ.continuous.continuousAt.preimage_mem_nhds
      ((chartAt H (ψ x)).open_source.mem_nhds hx)] with z hz
    exact ((chartAt H (ψ x)).left_inv hz).symm
  · have hy : y ∈ (chartAt H y).source := mem_chart_source H _
    have h1 := contMDiffAt_of_mem_maximalAtlas (I := J) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas y) hy
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas (x := chartAt H y y)
      (h _ (chart_mem_atlas H y)) (by simp)
    refine (h2.comp y h1).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H y).open_source.mem_nhds hy] with z hz
    exact congrArg ψ.symm ((chartAt H y).left_inv hz).symm

/-- **The charts do not matter**: let the homeomorphism `ψ` take the charts of `F'` to charts of
the smooth structure of `F`, for example the identity of a surface with two atlases of one smooth
structure. Then curves `f` and marks `a` form a marked diagram on `F` exactly when they form one on
`F'`. -/
theorem exists_iff {F F' : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
    [TopologicalSpace F'] [ChartedSpace H F'] [IsManifold J ∞ F'] (ψ : F ≃ₜ F')
    (h : ∀ e ∈ atlas H F', ψ.toOpenPartialHomeomorph.trans e ∈ IsManifold.maximalAtlas J ∞ F)
    (f : Fin n → ℝ → F) (a : Fin n → ℝ → Prop) :
    (∃ D : MarkedDiagram J F n, (∀ i t, D i t = f i t) ∧ ∀ i t, D.IsAhead i t ↔ a i t) ↔
      ∃ D : MarkedDiagram J F' n, (∀ i t, D i t = ψ (f i t)) ∧ ∀ i t, D.IsAhead i t ↔ a i t := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph ψ h
  constructor
  · rintro ⟨D, hf, ha⟩
    obtain ⟨D', hf', ha'⟩ := exists_comp D φ
    exact ⟨D', fun i t => by rw [hf', hf, hφ], fun i t => (ha' i t).trans (ha i t)⟩
  · rintro ⟨D, hf, ha⟩
    obtain ⟨D', hf', ha'⟩ := exists_comp D φ.symm
    exact ⟨D', fun i t => by rw [hf', hf, ← hφ, φ.symm_apply_apply],
      fun i t => (ha' i t).trans (ha i t)⟩

end Checks.MarkedCharts
