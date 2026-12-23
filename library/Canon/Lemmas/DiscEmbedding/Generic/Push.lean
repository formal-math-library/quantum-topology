import Canon.Lemmas.DiscEmbedding.Generic.Transversality
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Small pushes and the finiteness of transverse meetings

The graph `push χ A` extends to a map `pushMap χ A` of `ℂ × ℂ` which is the identity where `χ`
vanishes, and for small `A` is, over a compact set, a local diffeomorphism near the plane, close
to the identity and injective on the plane.  Transverse meetings are isolated, so there are
finitely many of them in a compact set.

## Main definitions and results

* `DiscEmbedding.pushMap χ A`: the push of `ℂ × ℂ`.
* `DiscEmbedding.eventually_push_mem`, `DiscEmbedding.eventually_bijective_fderiv_pushMap`,
  `DiscEmbedding.eventually_injOn_push`: small pushes.
* `DiscEmbedding.eventually_eq_of_transverse`: transverse meetings are isolated.
* `DiscEmbedding.exists_of_eventually_of_ae`: a small coefficient with a property of almost all.
-/

open Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- A small coefficient with given properties of almost all coefficients. -/
theorem exists_of_eventually_of_ae {P Q : (Fin 6 → ℂ × ℂ) → Prop} (hP : ∀ᶠ A in 𝓝 0, P A)
    (hQ : ∀ᵐ A ∂(Measure.addHaar : Measure (Fin 6 → ℂ × ℂ)), Q A) : ∃ A, P A ∧ Q A := by
  obtain ⟨U, hUP, hU, h0⟩ := _root_.eventually_nhds_iff.1 hP
  have hpos : Measure.addHaar U ≠ 0 := (hU.measure_pos Measure.addHaar ⟨0, h0⟩).ne'
  by_contra! h
  refine hpos (measure_mono_null (fun A hA => ?_) (ae_iff.1 hQ))
  exact h A (hUP A hA)

/-- Points of a compact set which are isolated in a set meet it in a finite set. -/
theorem finite_inter_of_eventually {Z : Type*} [TopologicalSpace Z] {K P : Set Z}
    (hK : IsCompact K) (h : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, w ∈ P → w = z) : (K ∩ P).Finite := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun z => {w | w ∈ P → w = z}) h
  refine t.finite_toSet.subset fun w hw => ?_
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (ht hw.1)
  exact (hwz hw.2).symm ▸ hz

variable {χ : ℂ → ℝ}

/-- The push of `ℂ × ℂ`. -/
def pushMap (χ : ℂ → ℝ) (A : Fin 6 → ℂ × ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  p + ∑ j, quadFeatures χ p.1 j • A j

theorem pushMap_apply_zero (A : Fin 6 → ℂ × ℂ) (z : ℂ) : pushMap χ A (z, 0) = push χ A z := rfl

theorem pushMap_eq_of_eq_zero (A : Fin 6 → ℂ × ℂ) {p : ℂ × ℂ} (h : χ p.1 = 0) :
    pushMap χ A p = p := by
  simp [pushMap, quadFeatures, h]

theorem contDiff_pushMap {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ) (A : Fin 6 → ℂ × ℂ) :
    ContDiff ℝ n (pushMap χ A) :=
  contDiff_id.add (ContDiff.sum fun j _ =>
    ((contDiff_pi.1 (contDiff_quadFeatures hχ) j).comp contDiff_fst).smul contDiff_const)

theorem isLocalDiffeomorphAt_pushMap (hχ : ContDiff ℝ ∞ χ) (A : Fin 6 → ℂ × ℂ) {p : ℂ × ℂ}
    (h : Bijective (fderiv ℝ (pushMap χ A) p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (pushMap χ A) p :=
  Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun _ => (contDiff_pushMap hχ A).contDiffAt)
    ((contDiff_pushMap hχ A).differentiable (by simp) p).hasFDerivAt h

theorem continuous_push_uncurry (hχ : Continuous χ) :
    Continuous fun z : (Fin 6 → ℂ × ℂ) × ℂ => push χ z.1 z.2 := by
  have hk : Continuous (quadFeatures χ) :=
    hχ.smul (contDiff_monomials (n := (0 : ℕ∞))).continuous
  exact (continuous_snd.prodMk continuous_const).add (continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp hk).comp continuous_snd).smul
      ((continuous_apply j).comp continuous_fst))

/-- A small push keeps a compact part of the plane in an open set. -/
theorem eventually_push_mem (hχ : Continuous χ) {K : Set ℂ} (hK : IsCompact K) {V : Set (ℂ × ℂ)}
    (hV : IsOpen V) (hKV : ∀ z ∈ K, (z, (0 : ℂ)) ∈ V) :
    ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ z ∈ K, push χ A z ∈ V :=
  hK.eventually_forall_of_forall_eventually fun z hz =>
    (continuous_push_uncurry hχ).continuousAt.preimage_mem_nhds
      (hV.mem_nhds (by simpa [push, featurePerturb] using hKV z hz))

/-- A small push is a local diffeomorphism along a compact part of the plane. -/
theorem eventually_bijective_fderiv_pushMap (hχ : ContDiff ℝ 1 χ) {K : Set ℂ}
    (hK : IsCompact K) :
    ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ z ∈ K, Bijective (fderiv ℝ (pushMap χ A) (z, 0)) := by
  let D : (Fin 6 → ℂ × ℂ) × ℂ → (ℂ × ℂ →L[ℝ] ℂ × ℂ) := fun w =>
    ContinuousLinearMap.id ℝ (ℂ × ℂ) + ∑ j, ((fderiv ℝ (fun z => quadFeatures χ z j) w.2).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (w.1 j)
  have hk : ∀ j, ContDiff ℝ 1 fun z => quadFeatures χ z j := fun j =>
    contDiff_pi.1 (contDiff_quadFeatures hχ) j
  have hD : Continuous D := continuous_const.add (continuous_finsetSum _ fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ (ℂ × ℂ) (ℂ × ℂ)).continuous₂.comp
      ((((hk j).continuous_fderiv one_ne_zero).comp continuous_snd).clm_comp continuous_const
        |>.prodMk ((continuous_apply j).comp continuous_fst)))
  refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
  have hone : ∀ᶠ w in 𝓝 ((0 : Fin 6 → ℂ × ℂ), z), Bijective (D w) := by
    have h0 : D (0, z) = (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ) := by
      ext v <;> simp [D]
    filter_upwards [hD.continuousAt.preimage_mem_nhds (h0 ▸
      ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)))] with w hw
    obtain ⟨e, he⟩ := hw
    rw [← he]
    exact e.bijective
  filter_upwards [hone] with w hw
  have hd : HasFDerivAt (pushMap χ w.1) (D w) (w.2, 0) :=
    (hasFDerivAt_id _).add (HasFDerivAt.fun_sum fun j _ =>
      (HasFDerivAt.comp (g := fun z => quadFeatures χ z j) (f := Prod.fst) ((w.2, 0) : ℂ × ℂ)
        ((hk j).differentiable one_ne_zero w.2).hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ))).smul_const
          (w.1 j))
  rwa [hd.fderiv]

/-- A small push is injective on a compact part of the plane. -/
theorem eventually_injOn_push (hχ : ContDiff ℝ 1 χ) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), InjOn (push χ A) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC⟩ := (contDiff_quadFeatures hχ).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℂ) R) (isCompact_closedBall 0 R)
  have hsmall : ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), (C : ℝ) * ∑ j, ‖A j‖ < 1 :=
    (show Continuous fun A : Fin 6 → ℂ × ℂ => (C : ℝ) * ∑ j, ‖A j‖ by fun_prop).continuousAt
      |>.preimage_mem_nhds (Iio_mem_nhds (by simp))
  filter_upwards [hsmall] with A hA x hx y hy hxy
  by_contra hne
  have hk : ∀ j, |quadFeatures χ y j - quadFeatures χ x j| ≤ C * ‖x - y‖ := fun j => by
    have h := hC.norm_sub_le (hR hy) (hR hx)
    rw [norm_sub_rev x y]
    exact (norm_le_pi_norm (quadFeatures χ y - quadFeatures χ x) j).trans h
  have h1 : x - y = ∑ j, (quadFeatures χ y j - quadFeatures χ x j) • (A j).1 := by
    have h := congrArg Prod.fst hxy
    simp only [push, featurePerturb, Prod.fst_add, Prod.fst_sum, Prod.smul_fst] at h
    simp only [sub_smul, Finset.sum_sub_distrib]
    linear_combination h
  have h2 : ‖x - y‖ ≤ C * (∑ j, ‖A j‖) * ‖x - y‖ := by
    conv_lhs => rw [h1]
    rw [mul_right_comm, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hk j) (norm_fst_le _) (norm_nonneg _) (by positivity)
  nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]

/-- **Transverse meetings are isolated.** -/
theorem eventually_eq_of_transverse [IsManifold I ∞ M] {h : EA → M} {c : EB → M} {a : EA}
    {b : EB} (hh : MDifferentiableAt 𝓘(ℝ, EA) I h a) (hc : MDifferentiableAt 𝓘(ℝ, EB) I c b)
    (hab : h a = c b) (htr : ∀ (u : EA) (w : EB), (show EM from mfderiv 𝓘(ℝ, EA) I h a u) =
      mfderiv 𝓘(ℝ, EB) I c b w → u = 0 ∧ w = 0) :
    ∀ᶠ z in 𝓝 (a, b), h z.1 = c z.2 → z = (a, b) := by
  set y := h a
  have hy : h a ∈ (chartAt HM y).source := mem_chart_source HM (h a)
  obtain ⟨La, hLa, hLa'⟩ := hasFDerivAt_reading hh hy
  obtain ⟨Lb, hLb, hLb'⟩ := hasFDerivAt_reading (y := y) hc (by rw [← hab]; exact hy)
  let L : EA × EB →L[ℝ] EM :=
    La.comp (ContinuousLinearMap.fst ℝ EA EB) - Lb.comp (ContinuousLinearMap.snd ℝ EA EB)
  have hd : HasFDerivAt (fun z : EA × EB => extChartAt I y (h z.1) - extChartAt I y (c z.2))
      L (a, b) :=
    (hLa.comp (a, b) (hasFDerivAt_fst (𝕜 := ℝ))).sub
      (hLb.comp (a, b) (hasFDerivAt_snd (𝕜 := ℝ)))
  have hinj : Injective (L : EA × EB →ₗ[ℝ] EM) := (injective_iff_map_eq_zero _).2 fun z hz => by
    have h0 : La z.1 = Lb z.2 := sub_eq_zero.1 hz
    rw [hLa', hLb', ← hab] at h0
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I)
      (show h a ∈ (extChartAt I y).source by rw [extChartAt_source]; exact hy)
    rw [← he] at h0
    exact Prod.mk_eq_zero.2 (htr _ _ (e.injective h0))
  obtain ⟨K, -, hK⟩ :=
    (L : EA × EB →ₗ[ℝ] EM).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hne := hd.eventually_ne ⟨K, hK⟩
    (c := extChartAt I y (h a) - extChartAt I y (c b))
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with z hz hzeq
  by_contra hzab
  exact hz hzab (by rw [hzeq, show h a = c b from hab, sub_self, sub_self])

end DiscEmbedding
