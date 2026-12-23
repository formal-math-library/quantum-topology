/-
Lifts of a smooth triangulation read through a diffeomorphism into space are of class C¹.
-/
import Canon.Bridge.Proofs.EquivariantSphere.LevelCorrection
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Topology.PiecewiseLinear.PiecewiseDifferentiable
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth triangulations read in space

Let a covering space lie over a smoothly triangulated manifold and let a map to space be smooth
near a point with a smooth map back.  Then the map read on a lifted simplex is strictly
differentiable with differential injective on the directions of the simplex.

## Main results

* `EquivariantSphere.exists_strictWithin_reading`
-/

noncomputable section

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map with a differentiable left inverse near a point has injective differential there. -/
theorem injective_fderiv_of_eventually_leftInverse {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {H : F → E} {y : E}
    (hu : DifferentiableAt ℝ u y) (hH : DifferentiableAt ℝ H (u y))
    (h : ∀ᶠ z in 𝓝 y, H (u z) = z) : Injective (fderiv ℝ u y) := by
  have hid := ((hH.hasFDerivAt.comp y hu.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := id) (h.mono fun z hz => hz.symm)).unique (hasFDerivAt_id y)
  exact LeftInverse.injective (g := fderiv ℝ H (u y)) fun v => DFunLike.congr_fun hid v

/-- Near an interior point a smooth map with a smooth left inverse reads in the chart as a map
differentiable with injective differential. -/
theorem contDiffAt_reading {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {F : M → E3} {G : E3 → M}
    {q : M} (hq : (𝓡∂ 3).IsInteriorPoint q) (hF : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ F q)
    (hG : ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ G (F q)) (hGF : ∀ᶠ m in 𝓝 q, G (F m) = m) :
    ContDiffAt ℝ ∞ (F ∘ (extChartAt (𝓡∂ 3) q).symm) (extChartAt (𝓡∂ 3) q q) ∧
      Injective (fderiv ℝ (F ∘ (extChartAt (𝓡∂ 3) q).symm) (extChartAt (𝓡∂ 3) q q)) := by
  set y₀ := extChartAt (𝓡∂ 3) q q with hy₀
  have hint : range (𝓡∂ 3) ∈ 𝓝 y₀ := mem_interior_iff_mem_nhds.1 hq
  have hu0 : (F ∘ (extChartAt (𝓡∂ 3) q).symm) y₀ = F q :=
    congrArg F (extChartAt_to_inv q)
  have hu : ContDiffAt ℝ ∞ (F ∘ (extChartAt (𝓡∂ 3) q).symm) y₀ := by
    have h := (contMDiffAt_iff.1 hF).2
    simp only [extChartAt_self_eq, modelWithCornersSelf_coe, id_comp] at h
    exact h.contDiffAt hint
  have hH : ContDiffAt ℝ ∞ (extChartAt (𝓡∂ 3) q ∘ G) (F q) := by
    have h := (contMDiffAt_iff.1 hG).2
    rw [hGF.self_of_nhds] at h
    simpa [extChartAt, Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using h
  refine ⟨hu, injective_fderiv_of_eventually_leftInverse (H := extChartAt (𝓡∂ 3) q ∘ G)
    (hu.differentiableAt (by simp)) ?_ ?_⟩
  · rw [hu0]
    exact hH.differentiableAt (by simp)
  · have htgt : (extChartAt (𝓡∂ 3) q).target ∈ 𝓝 y₀ := by
      have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) q
      rwa [nhdsWithin_eq_nhds.2 hint] at h
    have hsymm : Tendsto (extChartAt (𝓡∂ 3) q).symm (𝓝 y₀) (𝓝 q) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 3) q).tendsto
      rwa [extChartAt_to_inv] at h
    filter_upwards [htgt, hsymm.eventually hGF] with z hz hzq
    show extChartAt (𝓡∂ 3) q (G (F ((extChartAt (𝓡∂ 3) q).symm z))) = z
    rw [hzq, (extChartAt (𝓡∂ 3) q).right_inv hz]

variable {M X E E₂ : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂]

/-- A lifted simplex of a smooth triangulation, read by a map to space with a smooth inverse near
the point, is strictly differentiable with injective differential. -/
theorem exists_strictWithin_reading {p : X → M} {x : X}
    (hp : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ p x) (hx : x ∈ manifoldInterior 3 X)
    {F : X → E3} {G : E3 → X} (hF : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ F x)
    (hG : ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ G (F x)) (hGF : ∀ᶠ z in 𝓝 x, G (F z) = z)
    {K : SimplicialComplex ℝ E} {f : E → M}
    (himm : K.IsPiecewiseSmoothImmersion (𝓡∂ 3) fun y : K.space => f y)
    {s : Finset E₂} {t : Finset E} (ht : t ∈ K.faces) {A : E₂ →L[ℝ] E}
    (hA : ∀ y ∈ convexHull ℝ (s : Set E₂), A y ∈ convexHull ℝ (t : Set E))
    (hAinj : ∀ w ∈ vectorSpan ℝ (s : Set E₂), A w = 0 → w = 0)
    {h₂ : E₂ → X} {z : E₂} (hz : z ∈ convexHull ℝ (s : Set E₂))
    (hh₂ : ContinuousWithinAt h₂ (convexHull ℝ (s : Set E₂)) z) (hzx : h₂ z = x)
    (hlift : ∀ y ∈ convexHull ℝ (s : Set E₂), p (h₂ y) = f (A y)) :
    ∃ B : E₂ →L[ℝ] E3, StrictWithin (F ∘ h₂) B (convexHull ℝ (s : Set E₂)) z ∧
      ∀ w ∈ vectorSpan ℝ (s : Set E₂), B w = 0 → w = 0 := by
  obtain ⟨Φ, hxΦ, hpΦ⟩ := hp
  set q := Φ x with hq
  have hqt : q ∈ Φ.target := Φ.map_source hxΦ
  have hsq : Φ.invFun q = x := Φ.left_inv hxΦ
  -- the point below is interior
  have hqi : (𝓡∂ 3).IsInteriorPoint q := by
    obtain ⟨e, hxe⟩ := hx
    refine isInteriorPoint_of_mem_manifoldInterior (n := 3)
      ⟨Φ.toOpenPartialHomeomorph.symm.trans e, hqt, ?_⟩
    show Φ.invFun q ∈ e.source
    rwa [hsq]
  have hinv : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ Φ.invFun q :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hqt)
  have hpx : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ p x :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hxΦ)).congr_of_eventuallyEq
      (eventually_of_mem (Φ.open_source.mem_nhds hxΦ) hpΦ)
  have hFq : (F ∘ Φ.invFun) q = F x := congrArg F hsq
  obtain ⟨hu, huinj⟩ := contDiffAt_reading (F := F ∘ Φ.invFun) (G := p ∘ G) hqi
    ((hsq.symm ▸ hF : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ F (Φ.invFun q)).comp q hinv)
    (by
      rw [hFq]
      exact (hGF.self_of_nhds.symm ▸ hpx : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ p (G (F x))).comp _ hG)
    (by
      have hlim : Tendsto Φ.invFun (𝓝 q) (𝓝 x) := hsq ▸ hinv.continuousAt.tendsto
      filter_upwards [Φ.open_target.mem_nhds hqt, hlim.eventually hGF] with m hm hmG
      show p (G (F (Φ.invFun m))) = m
      rw [hmG]
      exact (hpΦ (Φ.map_target hm)).trans (Φ.right_inv hm))
  set u := (F ∘ Φ.invFun) ∘ (extChartAt (𝓡∂ 3) q).symm
  -- the triangulation in that chart
  have hzK : A z ∈ K.space := K.convexHull_subset_space ht (hA z hz)
  obtain ⟨g, U, hU, hg, hgval, hginj⟩ := himm t ht ⟨A z, hzK⟩ (hA z hz)
  have hfz : f (A z) = q := by rw [← hlift z hz, hzx, hpΦ hxΦ]
  have hgz : g (A z) = extChartAt (𝓡∂ 3) q q := by
    have h := (hgval ⟨A z, hzK⟩ ⟨mem_of_mem_nhds hU, hA z hz⟩).2
    simpa [hfz] using h
  have hgd : ContDiffAt ℝ ∞ g (A z) := hg.contDiffAt hU
  have hug : ContDiffAt ℝ ∞ (u ∘ g) (A z) := (hgz.symm ▸ hu).comp (A z) hgd
  obtain ⟨Aa, hAa⟩ : ∃ Aa : E₂ →ᴬ[ℝ] E, Aa = A.toContinuousAffineMap := ⟨_, rfl⟩
  have hAz : Aa z = A z := by rw [hAa]; rfl
  have hstrict := (StrictWithin.of_affine Aa (convexHull ℝ (s : Set E₂)) z).comp_strict
    (g := u ∘ g) hz (by rw [hAa]; exact hug.hasStrictFDerivAt (by simp))
  refine ⟨_, hstrict.congr_of_eqOn (U := {y | F (h₂ y) = u (g (A y))}) ?_ fun y hy => ?_, ?_⟩
  · have h1 : ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E₂)] z, h₂ y ∈ Φ.source := by
      rw [ContinuousWithinAt, hzx] at hh₂
      exact hh₂.eventually (Φ.open_source.mem_nhds hxΦ)
    have h2 : ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E₂)] z, A y ∈ U :=
      nhdsWithin_le_nhds (A.continuous.continuousAt.preimage_mem_nhds hU)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y hy1 hy2 hys
    obtain ⟨hsrc, hval⟩ :=
      hgval ⟨A y, K.convexHull_subset_space ht (hA y hys)⟩ ⟨hy2, hA y hys⟩
    simp only [hfz] at hsrc hval
    show F (h₂ y) = F (Φ.invFun ((extChartAt (𝓡∂ 3) q).symm (g (A y))))
    rw [hval, (extChartAt (𝓡∂ 3) q).left_inv hsrc, ← hlift y hys, hpΦ hy1]
    exact congrArg F (Φ.left_inv hy1).symm
  · rw [hAa]
    exact hy
  · intro w hw h0
    have hAlin : Aa.contLinear = A := by rw [hAa]; rfl
    rw [ContinuousLinearMap.comp_apply, hAlin] at h0
    try rw [hAz] at h0
    rw [fderiv_comp (A z) ((hgz.symm ▸ hu).differentiableAt (by simp))
        (hgd.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hgz] at h0
    have h1 := huinj (h0.trans (map_zero _).symm)
    refine hAinj w hw (hginj (A w) ?_ h1)
    have hle : (vectorSpan ℝ (s : Set E₂)).map (A : E₂ →ₗ[ℝ] E) ≤ vectorSpan ℝ (t : Set E) := by
      rw [← vectorSpan_convexHull (s : Set E₂), ← vectorSpan_convexHull (t : Set E),
        vectorSpan_def, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      simp only [vsub_eq_sub, map_sub, SetLike.mem_coe, ContinuousLinearMap.coe_coe]
      exact vsub_mem_vectorSpan ℝ (hA a ha) (hA b hb)
    exact hle (Submodule.mem_map_of_mem hw)

end EquivariantSphere
