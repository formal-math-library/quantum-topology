/-
Tests for smooth maps as the maps that pull smooth functions back to smooth functions.
-/
import Canon.Geometry.Manifold.SmoothMap
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-!
# Tests for `Manifold.IsSmoothMap`

* A map that is `C^∞` in the sense of charts is smooth, and a smooth map into a manifold
  modelled on a finite-dimensional space is `C^∞` in the sense of charts: for such targets the
  two notions agree. In particular a smooth map to the real line is a smooth function.
* The identity is smooth, a composite of smooth maps is smooth, and constant maps are smooth.
* Examples: the square on the real line, the inclusion of the unit sphere into Euclidean space
  and the antipodal map of the sphere are smooth.
* Non-example: the absolute value on the real line is continuous and not smooth.
-/

namespace Manifold

namespace SmoothMapSanity

open scoped Manifold ContDiff
open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map that is `C^∞` in the sense of charts is smooth. -/
theorem isSmoothMap_of_contMDiff {α : C(M, N)} (h : ContMDiff I J ∞ α) : IsSmoothMap I J α := by
  intro V f hf x
  classical
  let F : N → ℝ := fun n => if h : n ∈ V then f ⟨n, h⟩ else 0
  have hF : (fun v : V => F v) = f := by
    funext v
    simp only [F, dif_pos v.2]
  have hFα : (fun x : Opens.comap α V => f ⟨α x, x.2⟩) = fun x : Opens.comap α V => (F ∘ α) x := by
    funext x
    have hx : α x ∈ V := x.2
    simp only [F, Function.comp_apply, dif_pos hx]
  rw [hFα, contMDiffAt_subtype_iff]
  refine ContMDiffAt.comp _ ?_ (h _)
  have hx : α x ∈ V := x.2
  have h1 : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun v : V => F v) ⟨α x, hx⟩ := by
    rw [hF]
    exact hf _
  exact contMDiffAt_subtype_iff.mp h1

/-- A smooth map into a manifold modelled on a finite-dimensional space is `C^∞` in the sense of
charts. -/
theorem contMDiff_of_isSmoothMap [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N]
    {α : C(M, N)} (h : IsSmoothMap I J α) : ContMDiff I J ∞ α := by
  rw [contMDiff_iff_target]
  refine ⟨α.continuous, fun y x hx => ?_⟩
  rw [Set.mem_preimage, extChartAt_source] at hx
  let V : Opens N := ⟨(chartAt H' y).source, (chartAt H' y).open_source⟩
  let e : E' ≃L[ℝ] (Fin (Module.finrank ℝ E') → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) ∞ e :=
    (e : E' →L[ℝ] Fin (Module.finrank ℝ E') → ℝ).contMDiff
  have he' : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) 𝓘(ℝ, E') ∞ e.symm :=
    (e.symm : (Fin (Module.finrank ℝ E') → ℝ) →L[ℝ] E').contMDiff
  have hφ : ∀ v : V, ContMDiffAt J 𝓘(ℝ, E') ∞ (extChartAt J y) v :=
    fun v => (contMDiffOn_extChartAt (I := J) (x := y) (n := ∞)).contMDiffAt
      ((chartAt H' y).open_source.mem_nhds v.2)
  have key : ∀ i, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun m => e (extChartAt J y (α m)) i) x := by
    intro i
    have hfi : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun v : V => e (extChartAt J y v) i) := by
      intro v
      rw [contMDiffAt_subtype_iff (f := fun n => e (extChartAt J y n) i)]
      have h1 : ContMDiffAt J 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) ∞
          (e ∘ extChartAt J y) v :=
        he.contMDiffAt.comp _ (hφ v)
      exact contMDiffAt_pi_space.mp h1 i
    have h2 := h V _ hfi ⟨x, hx⟩
    exact (contMDiffAt_subtype_iff (U := Opens.comap α V)
      (f := fun m => e (extChartAt J y (α m)) i) (x := ⟨x, hx⟩)).mp h2
  have h3 : ContMDiffAt I 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) ∞
      (fun m => e (extChartAt J y (α m))) x := contMDiffAt_pi_space.mpr key
  have h4 : ContMDiffAt I 𝓘(ℝ, E') ∞ (e.symm ∘ fun m => e (extChartAt J y (α m))) x :=
    he'.contMDiffAt.comp _ h3
  have h5 : (e.symm ∘ fun m => e (extChartAt J y (α m))) = extChartAt J y ∘ α := by
    funext m
    simp
  rw [h5] at h4
  exact h4.contMDiffWithinAt

/-- **Smooth maps are the `C^∞` maps.** For a target modelled on a finite-dimensional space, a
continuous map is smooth exactly when it is `C^∞` in the sense of charts. -/
theorem isSmoothMap_iff_contMDiff [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N]
    {α : C(M, N)} : IsSmoothMap I J α ↔ ContMDiff I J ∞ α :=
  ⟨contMDiff_of_isSmoothMap, isSmoothMap_of_contMDiff⟩

/-- The identity map is smooth. -/
theorem isSmoothMap_id : IsSmoothMap I I (ContinuousMap.id M) :=
  fun _ _ hf => hf

/-- A composite of smooth maps is smooth. -/
theorem IsSmoothMap.comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H'' P] {β : C(N, P)} {α : C(M, N)} (hβ : IsSmoothMap J K β)
    (hα : IsSmoothMap I J α) : IsSmoothMap I K (β.comp α) :=
  fun V f hf => hα (Opens.comap β V) _ (hβ V f hf)

/-- A constant map is smooth. -/
theorem isSmoothMap_const (c : N) : IsSmoothMap I J (ContinuousMap.const M c) := by
  intro V f _ x
  exact contMDiffAt_const (c := f ⟨c, x.2⟩)

/-- The identity of the real line is smooth. -/
theorem isSmoothMap_id_real : IsSmoothMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ContinuousMap.id ℝ) :=
  isSmoothMap_id

/-- The constant map of the real line with value `0` is smooth. -/
theorem isSmoothMap_const_real :
    IsSmoothMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ContinuousMap.const ℝ (0 : ℝ)) :=
  isSmoothMap_const 0

/-- The square is a smooth map of the real line. -/
theorem isSmoothMap_sq :
    IsSmoothMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⟨fun x : ℝ => x ^ 2, by fun_prop⟩ : C(ℝ, ℝ)) :=
  isSmoothMap_of_contMDiff (contMDiff_iff_contDiff.mpr
    (show ContDiff ℝ ∞ fun x : ℝ => x ^ 2 from contDiff_id.pow 2))

/-- The absolute value is not a smooth map of the real line: the identity is a smooth function
and its composite with the absolute value is not differentiable at `0`. -/
theorem not_isSmoothMap_abs :
    ¬ IsSmoothMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⟨fun x : ℝ => |x|, continuous_abs⟩ : C(ℝ, ℝ)) := by
  intro h
  have h1 : ContDiff ℝ ∞ fun x : ℝ => |x| := contMDiff_iff_contDiff.mp (contMDiff_of_isSmoothMap h)
  exact not_differentiableAt_abs_zero ((h1.differentiable (by simp)) 0)

/-- A smooth function is a smooth map to the real line. -/
theorem isSmoothMap_iff_contMDiff_real [IsManifold I ∞ M] {f : C(M, ℝ)} :
    IsSmoothMap I 𝓘(ℝ, ℝ) f ↔ ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
  isSmoothMap_iff_contMDiff

/-- The inclusion of the unit sphere into Euclidean space is a smooth map. -/
theorem isSmoothMap_coe_sphere (n : ℕ) :
    IsSmoothMap (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (⟨fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          (x : EuclideanSpace ℝ (Fin (n + 1))), continuous_subtype_val⟩ :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          EuclideanSpace ℝ (Fin (n + 1)))) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  isSmoothMap_of_contMDiff contMDiff_coe_sphere

/-- The antipodal map of the unit sphere is a smooth map. -/
theorem isSmoothMap_neg_sphere (n : ℕ) :
    IsSmoothMap (𝓡 n) (𝓡 n)
      (⟨fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x, continuous_neg⟩ :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  isSmoothMap_of_contMDiff contMDiff_neg_sphere

end SmoothMapSanity

end Manifold
