/-
A map of trivial bundles that preserves the zero sections lifts to polar coordinates.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Model
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.PolarLift
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The lift to polar coordinates around the zero section

Let `Ψ` be a smooth map from `Y × ℝᵏ⁺¹` to `Y × ℝᵐ⁺¹` that is the identity on the zero section near
`y₀`, and let its derivative along `(0, u₀)` at `(y₀, 0)` not be tangent to the zero section.  Then
`Ψ` lifts, near the point `(y₀, 0, u₀)`, to a smooth map of the polar coordinates.
-/

open Set Metric Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k m : ℕ}

/-- The component normal to the zero section of the derivative of a map of trivial bundles, at a
point of the zero section and in a direction normal to it. -/
def normalDeriv (Ψ : Y × 𝔼 k → Y × 𝔼 m) (y : Y) (u : 𝔼 k) : 𝔼 m :=
  (mfderiv (normalModel K k) (normalModel K m) Ψ (y, 0) ((0, u) : F × 𝔼 k) : F × 𝔼 m).2

/-- The expression of the normal component of a map of trivial bundles in a chart of the base. -/
theorem fderiv_eq_normalDeriv [K.Boundaryless] [IsManifold K ∞ Y] {Ψ : Y × 𝔼 k → Y × 𝔼 m}
    {y₀ y : Y} (hy : y ∈ (extChartAt K y₀).source)
    (hΨ : MDifferentiableAt (normalModel K k) (normalModel K m) Ψ (y, 0)) (u : 𝔼 k) :
    fderiv ℝ (fun x : F × 𝔼 k => (Ψ ((extChartAt K y₀).symm x.1, x.2)).2) (extChartAt K y₀ y, 0)
      (0, u) = normalDeriv K Ψ y u := by
  have h1 : MDifferentiableAt 𝓘(ℝ, F) K (extChartAt K y₀).symm (extChartAt K y₀ y) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) y₀).contMDiffAt
      (extChartAt_target_mem_nhds' ((extChartAt K y₀).map_source hy))).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, F × 𝔼 k) (normalModel K k)
      (fun x : F × 𝔼 k => ((extChartAt K y₀).symm x.1, x.2)) (extChartAt K y₀ y, 0) _ :=
    (h1.hasMFDerivAt.comp (extChartAt K y₀ y, (0 : 𝔼 k)) hasFDerivAt_fst.hasMFDerivAt).prodMk
      hasFDerivAt_snd.hasMFDerivAt
  have h3 : ((extChartAt K y₀).symm (extChartAt K y₀ y), (0 : 𝔼 k)) = (y, 0) := by
    rw [(extChartAt K y₀).left_inv hy]
  have h4 : MDifferentiableAt (normalModel K k) (normalModel K m) Ψ
      ((extChartAt K y₀).symm (extChartAt K y₀ y), (0 : 𝔼 k)) := h3 ▸ hΨ
  have h5 := HasMFDerivAt.comp (f := fun x : F × 𝔼 k => ((extChartAt K y₀).symm x.1, x.2))
    (extChartAt K y₀ y, (0 : 𝔼 k)) ((hasMFDerivAt_snd (I := K) (I' := 𝓘(ℝ, 𝔼 m)) _).comp _
      h4.hasMFDerivAt) h2
  let A : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) K (extChartAt K y₀).symm (extChartAt K y₀ y)
  let D : Y × 𝔼 k → F × 𝔼 k →L[ℝ] F × 𝔼 m := fun z =>
    mfderiv (normalModel K k) (normalModel K m) Ψ z
  have h6 : HasFDerivAt (fun x : F × 𝔼 k => (Ψ ((extChartAt K y₀).symm x.1, x.2)).2)
      (((ContinuousLinearMap.snd ℝ F (𝔼 m)).comp
        (D ((extChartAt K y₀).symm (extChartAt K y₀ y), 0))).comp
          ((A.comp (ContinuousLinearMap.fst ℝ F (𝔼 k))).prod (ContinuousLinearMap.snd ℝ F (𝔼 k))))
      (extChartAt K y₀ y, 0) := hasMFDerivAt_iff_hasFDerivAt.1 h5
  rw [h6.fderiv, h3]
  show (D (y, 0) (A 0, u)).2 = _
  rw [map_zero]
  rfl

/-- **The lift to polar coordinates.** -/
theorem exists_contMDiffAt_lift [FiniteDimensional ℝ F] [K.Boundaryless] [IsManifold K ∞ Y]
    {Ψ : Y × 𝔼 (k + 1) → Y × 𝔼 (m + 1)} {b₀ : Y × EuclideanHalfSpace 1 × 𝕊 k}
    (hb₀ : halfLineCoord b₀.2.1 = 0)
    (hΨ : ∀ᶠ x in 𝓝 (b₀.1, (0 : 𝔼 (k + 1))),
      ContMDiffAt (normalModel K (k + 1)) (normalModel K (m + 1)) ∞ Ψ x)
    (h0 : ∀ᶠ y in 𝓝 b₀.1, Ψ (y, 0) = (y, 0)) (hd : normalDeriv K Ψ b₀.1 b₀.2.2 ≠ 0) :
    ∃ L : Y × EuclideanHalfSpace 1 × 𝕊 k → Y × EuclideanHalfSpace 1 × 𝕊 m,
      ContMDiffAt (polarModel K k) (polarModel K m) ∞ L b₀ ∧
      ∀ᶠ b in 𝓝 b₀, polar (L b) = Ψ (polar b) ∧ (halfLineCoord b.2.1 = 0 →
        ∃ c : ℝ, 0 < c ∧ normalDeriv K Ψ b.1 b.2.2 = c • ((L b).2.2 : 𝔼 (m + 1))) := by
  have : Fact (finrank ℝ (𝔼 (k + 1)) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨y₀, r₀, u₀⟩ := b₀
  let φ := extChartAt K y₀
  have hy₀ : φ.symm (φ y₀) = y₀ := extChartAt_to_inv y₀
  let f : F × 𝔼 (k + 1) → 𝔼 (m + 1) := fun x => (Ψ (φ.symm x.1, x.2)).2
  have hφs : ∀ᶠ a in 𝓝 (φ y₀), ContMDiffAt 𝓘(ℝ, F) K ∞ φ.symm a := by
    filter_upwards [extChartAt_target_mem_nhds (I := K) y₀] with a ha
    exact (contMDiffOn_extChartAt_symm y₀).contMDiffAt (extChartAt_target_mem_nhds' ha)
  have hφc : Tendsto φ.symm (𝓝 (φ y₀)) (𝓝 y₀) := by
    have := hφs.self_of_nhds.continuousAt.tendsto
    rwa [hy₀] at this
  have hf : ∀ᶠ x in 𝓝 (φ y₀, (0 : 𝔼 (k + 1))), ContDiffAt ℝ ∞ f x := by
    have h1 : Tendsto (fun x : F × 𝔼 (k + 1) => (φ.symm x.1, x.2)) (𝓝 (φ y₀, 0)) (𝓝 (y₀, 0)) :=
      (hφc.comp continuous_fst.continuousAt.tendsto).prodMk_nhds continuous_snd.continuousAt.tendsto
    filter_upwards [h1.eventually hΨ, continuous_fst.continuousAt.tendsto.eventually hφs]
      with x h2 h3
    have h4 : ContMDiffAt 𝓘(ℝ, F × 𝔼 (k + 1)) (normalModel K (k + 1)) ∞
        (fun x : F × 𝔼 (k + 1) => (φ.symm x.1, x.2)) x :=
      (h3.comp x contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
    exact (contMDiffAt_snd.comp x (h2.comp x h4)).contDiffAt
  have h0' : ∀ᶠ a in 𝓝 (φ y₀), f (a, 0) = 0 :=
    (hφc.eventually h0).mono fun a ha => congrArg Prod.snd ha
  have hder : ∀ᶠ y in 𝓝 y₀, ∀ u, fderiv ℝ f (φ y, 0) (0, u) = normalDeriv K Ψ y u := by
    have h1 : Tendsto (fun y : Y => (y, (0 : 𝔼 (k + 1)))) (𝓝 y₀) (𝓝 (y₀, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h1.eventually hΨ, extChartAt_source_mem_nhds (I := K) y₀] with y h2 h3 u
    exact fderiv_eq_normalDeriv K h3 (h2.mdifferentiableAt (by simp)) u
  obtain ⟨c, w, V, hV, hmem, hc, hw, hprop⟩ := exists_polarLift hf h0'
    (u₀ := (u₀ : 𝔼 (k + 1))) (by rwa [hder.self_of_nhds])
  let q : Y × EuclideanHalfSpace 1 × 𝕊 k → F × ℝ × 𝔼 (k + 1) := fun b =>
    (φ b.1, halfLineCoord b.2.1, (b.2.2 : 𝔼 (k + 1)))
  have hq₀ : q (y₀, r₀, u₀) = (φ y₀, 0, (u₀ : 𝔼 (k + 1))) := Prod.ext rfl (Prod.ext hb₀ rfl)
  have hq : ContMDiffAt (polarModel K k) 𝓘(ℝ, F × ℝ × 𝔼 (k + 1)) ∞ q (y₀, r₀, u₀) :=
    (contMDiffAt_extChartAt.comp (y₀, r₀, u₀) contMDiffAt_fst).prodMk_space
      ((contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd)).contMDiffAt.prodMk_space
        (contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffAt)
  have hVq : V ∈ 𝓝 (q (y₀, r₀, u₀)) := hq₀ ▸ hV.mem_nhds hmem
  have hcq : ContMDiffAt (polarModel K k) 𝓘(ℝ, ℝ) ∞ (fun b => c (q b)) (y₀, r₀, u₀) :=
    (hc.contDiffAt hVq).contMDiffAt.comp (y₀, r₀, u₀) hq
  have hwq : ContMDiffAt (polarModel K k) 𝓘(ℝ, 𝔼 (m + 1)) ∞ (fun b => w (q b)) (y₀, r₀, u₀) :=
    (hw.contDiffAt hVq).contMDiffAt.comp (y₀, r₀, u₀) hq
  have hev : ∀ᶠ b in 𝓝 (y₀, r₀, u₀), q b ∈ V := hq.continuousAt.eventually_mem hVq
  have hne : ∀ b, q b ∈ V → w (q b) ≠ 0 := fun b hb =>
    norm_ne_zero_iff.1 ((hprop _ hb).2.1.trans_ne one_ne_zero)
  have hpolar₀ : polar (y₀, r₀, u₀) = (y₀, (0 : 𝔼 (k + 1))) :=
    Prod.ext rfl (polar_snd_eq_zero_iff.2 hb₀)
  refine ⟨fun b => ((Ψ (polar b)).1, halfLineMk (halfLineCoord b.2.1 * c (q b)),
    Schoenflies.sphereRetraction m (w (q b))), ?_, ?_⟩
  · refine ContMDiffAt.prodMk ?_ (ContMDiffAt.prodMk ?_ ?_)
    · exact contMDiffAt_fst.comp _ ((hpolar₀ ▸ hΨ.self_of_nhds :
        ContMDiffAt (normalModel K (k + 1)) (normalModel K (m + 1)) ∞ Ψ (polar (y₀, r₀, u₀))).comp _
          (contMDiff_polar K).contMDiffAt)
    · refine contMDiffAt_iff_halfLineCoord_comp.2 ?_
      refine (((contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd)).contMDiffAt).mul
        hcq).congr_of_eventuallyEq ?_
      filter_upwards [hev] with b hb
      exact halfLineCoord_mk_of_nonneg (mul_nonneg (halfLineCoord_nonneg _) (hprop _ hb).1.le)
    · exact (contMDiffAt_sphereRetraction (hne _ hev.self_of_nhds)).comp (y₀, r₀, u₀) hwq
  · have hsrc : ∀ᶠ b in 𝓝 (y₀, r₀, u₀), b.1 ∈ φ.source :=
      continuousAt_fst.eventually_mem (extChartAt_source_mem_nhds (I := K) y₀)
    filter_upwards [hev, hsrc, continuousAt_fst.eventually hder] with b hb hbs hbd
    have hw1 : ((Schoenflies.sphereRetraction m (w (q b)) : 𝕊 m) : 𝔼 (m + 1)) = w (q b) := by
      rw [Schoenflies.coe_sphereRetraction (hne b hb), (hprop _ hb).2.1, inv_one, one_smul]
    refine ⟨Prod.ext rfl ?_, fun hr => ⟨c (q b), (hprop _ hb).1, ?_⟩⟩
    · show halfLineCoord (halfLineMk (halfLineCoord b.2.1 * c (q b))) •
        ((Schoenflies.sphereRetraction m (w (q b)) : 𝕊 m) : 𝔼 (m + 1)) = (Ψ (polar b)).2
      rw [halfLineCoord_mk_of_nonneg (mul_nonneg (halfLineCoord_nonneg _) (hprop _ hb).1.le), hw1,
        ← (hprop _ hb).2.2.1]
      show (Ψ (φ.symm (φ b.1), _)).2 = _
      rw [φ.left_inv hbs]
      rfl
    · rw [← hbd, hw1, ← (hprop _ hb).2.2.2 hr]

end ComplementaryLemmas.RealBlowUp
