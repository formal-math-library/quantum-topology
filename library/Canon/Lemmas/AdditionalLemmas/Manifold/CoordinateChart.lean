import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Charts with given coordinates near a compact set

On a manifold with boundary, functions which are injective on a compact set and have there linearly
independent differentials are the coordinates of a chart near this set, provided that the first of
them is nonnegative and vanishes on the boundary.

## Main results

* `AdditionalLemmas.exists_chart_eq_of_isCompact`: the chart.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace AdditionalLemmas

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- **Functions as coordinates near a compact set** of a manifold with boundary. -/
theorem exists_chart_eq_of_isCompact {f : M → EuclideanSpace ℝ (Fin n)} {K : Set M}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hf : ∀ᶠ y in 𝓝ˢ K, ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ f y)
    (hd : ∀ x ∈ K, Function.Injective (mfderiv (𝓡∂ n) (𝓡 n) f x)) (hinj : InjOn f K)
    (h0 : ∀ᶠ y in 𝓝ˢ K, 0 ≤ f y 0 ∧ (y ∈ (𝓡∂ n).boundary M → f y 0 = 0)) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M, K ⊆ φ.source ∧ ∀ y ∈ φ.source, (φ y).1 = f y := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
  obtain ⟨U, hUo, hKU, hU⟩ := mem_nhdsSet_iff_exists.1 (hf.and h0)
  obtain ⟨V, hVo, hKV, hVU⟩ := normal_exists_closure_subset hK.isClosed hUo hKU
  obtain ⟨η, hη1, hη0, hη⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ n) (n := ⊤)
    hK.isClosed (hKV.trans (interior_maximal subset_closure hVo))
  let F (y : M) : EuclideanSpace ℝ (Fin n) := η y • f y + (1 - η y) • EuclideanSpace.single 0 1
  have hF : ContMDiff (𝓡∂ n) (𝓡 n) ∞ F := by
    intro y
    have h1 : ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ (fun y => η y • f y) y := by
      by_cases hy : y ∈ U
      · exact (η.contMDiff y).smul (hU hy).1
      · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hy (hVU h)] with z hz
        rw [hη0 z hz, zero_smul]
    exact h1.add ((contMDiffAt_const.sub (η.contMDiff y)).smul contMDiffAt_const)
  have hF0 (y : M) : 0 ≤ F y 0 := by
    have h1 : F y 0 = η y * f y 0 + (1 - η y) := by simp [F]
    rw [h1]
    by_cases hy : y ∈ U
    · exact add_nonneg (mul_nonneg (hη y).1 (hU hy).2.1) (sub_nonneg.2 (hη y).2)
    · rw [hη0 y fun h => hy (hVU h)]
      norm_num
  have hFf : ∀ᶠ y in 𝓝ˢ K, F y = f y := hη1.mono fun y hy => by simp [F, hy]
  let g (y : M) : EuclideanHalfSpace n := ⟨F y, hF0 y⟩
  have hg : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ g :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_of_model_comp (I := 𝓡∂ n) hF.contMDiffOn)
  have hgf : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (g y).1 = f y := fun x hx =>
    hFf.filter_mono (nhds_le_nhdsSet hx)
  have hgd : ∀ x ∈ K, Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) g x) := by
    intro x hx
    have h1 : mfderiv (𝓡∂ n) (𝓡 n) f x =
        (mfderiv (𝓡∂ n) (𝓡 n) (𝓡∂ n) (g x)).comp (mfderiv (𝓡∂ n) (𝓡∂ n) g x) := by
      have h2 : f =ᶠ[𝓝 x] (𝓡∂ n) ∘ g := (hgf x hx).mono fun y hy => hy.symm
      rw [h2.mfderiv_eq]
      exact mfderiv_comp x (((𝓡∂ n).contMDiff (n := ∞)).mdifferentiable (by simp) _)
        (hg.mdifferentiable (by simp) x)
    have h2 : Function.Injective (mfderiv (𝓡∂ n) (𝓡∂ n) g x) := by
      have h3 := hd x hx
      rw [h1] at h3
      exact Function.Injective.of_comp h3
    let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡∂ n) (𝓡∂ n) g x
    exact ⟨h2, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 h2⟩
  have hloc : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ g x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hg (hgd x hx) <| by
      filter_upwards [hgf x hx, nhds_le_nhdsSet hx h0] with y h1 h2 h3
      rw [Manifold.mem_boundary_euclideanHalfSpace_iff, h1]
      exact h2.2 h3
  have hO : IsOpen {x | IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ g x} :=
    isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hginj : InjOn g K := fun x hx y hy h => hinj hx hy <| by
    rw [← hFf.self_of_nhdsSet x hx, ← hFf.self_of_nhdsSet y hy]
    exact congrArg Subtype.val h
  obtain ⟨T, hT, hTinj⟩ := hginj.exists_mem_nhdsSet hK (fun x _ => hg.continuous.continuousAt)
    fun x hx => (hloc x hx).exists_injOn
  obtain ⟨O, hOo, hKO, hOT⟩ := mem_nhdsSet_iff_exists.1
    (inter_mem (inter_mem hT (hO.mem_nhdsSet.2 hloc)) hFf)
  have : Nonempty M := hne.nonempty
  obtain ⟨φ, hφ, -, hφg, h1, h2⟩ := Manifold.exists_openPartialHomeomorph_of_injOn hOo
    (hTinj.mono fun x hx => (hOT hx).1.1) fun x hx => (hOT hx).1.2
  exact ⟨φ, φ.mem_maximalAtlas_of_contMDiffOn h1 h2, hφ ▸ hKO, fun y hy => by
    rw [hφg]
    exact (hOT (hφ ▸ hy)).2⟩

end AdditionalLemmas
