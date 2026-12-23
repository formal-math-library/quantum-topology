/-
Isometries of Riemannian manifolds are the diffeomorphisms that preserve the lengths of curves.
-/
import Canon.Riemannian.Isometry
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Riemannian.PathELength

/-!
# Isometries and lengths of curves

A diffeomorphism preserves the metric tensors of two Riemannian manifolds exactly when it preserves
the lengths of all curves of class `C¹`.

## Main results

* `Checks.RiemannianIsometry.isIsometry_iff_length`
* `Checks.RiemannianIsometry.edist_eq`: isometries preserve the Riemannian distance.
-/

open scoped Manifold ContDiff ENNReal Topology
open Bundle Set MeasureTheory Filter

noncomputable section

namespace Checks.RiemannianIsometry

open Riemannian

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}

/-- The length of the part of a curve over `[a, b]` for a Riemannian metric. -/
def length (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  Manifold.pathELength (𝓡 n) γ a b

/-- The length is the integral of the speed. -/
theorem length_eq (γ : ℝ → M) (a b : ℝ) :
    length g γ a b = ∫⁻ t in Icc a b, ENNReal.ofReal
      √(g.inner (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  rw [length, Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  refine lintegral_congr fun t => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The velocity of the image of a curve under a diffeomorphism. -/
theorem mfderiv_comp_curve (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (γ : ℝ → M) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 n) (f ∘ γ) t 1 =
      mfderiv (𝓡 n) (𝓡 n) f (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) := by
  by_cases hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t
  · rw [mfderiv_comp t (f.mdifferentiable (by simp) _) hγ]
    rfl
  · have hfγ : ¬ MDifferentiableAt 𝓘(ℝ) (𝓡 n) (f ∘ γ) t := by
      intro H
      refine hγ ?_
      have := (f.symm.mdifferentiable (by simp) (f (γ t))).comp t H
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp
    rw [mfderiv_zero_of_not_mdifferentiableAt hγ, mfderiv_zero_of_not_mdifferentiableAt hfγ]
    simp

/-- An isometry preserves the lengths of all curves. -/
theorem length_comp {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hf : IsIsometry g h f) (γ : ℝ → M) (a b : ℝ) :
    length h (f ∘ γ) a b = length g γ a b := by
  rw [length_eq, length_eq]
  refine lintegral_congr fun t => ?_
  rw [mfderiv_comp_curve]
  exact congrArg (fun r => ENNReal.ofReal √r) (hf _ _ _)

/-- A function whose integrals over all short intervals `[0, b]` are at most those of another one
is at most the other one at `0`, when both are continuous there. -/
theorem le_of_lintegral_le {F G : ℝ → ℝ≥0∞} (hF : ContinuousAt F 0) (hG : ContinuousAt G 0) {ε : ℝ}
    (hε : 0 < ε) (hle : ∀ b ∈ Ioo 0 ε, ∫⁻ t in Icc 0 b, F t ≤ ∫⁻ t in Icc 0 b, G t) :
    F 0 ≤ G 0 := by
  by_contra hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.1 hlt)
  obtain ⟨d, hd1, hd2⟩ := exists_between hc2
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), d < F t ∧ G t < c :=
    (hF.eventually (lt_mem_nhds hd2)).and (hG.eventually (gt_mem_nhds hc1))
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  have hb0 : 0 < min δ ε / 2 := half_pos (lt_min hδ hε)
  have hb1 : min δ ε / 2 < min δ ε := half_lt_self (lt_min hδ hε)
  have hmem : ∀ t ∈ Icc 0 (min δ ε / 2), d < F t ∧ G t < c := fun t ht => hsub (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans_lt hb1).trans_le (min_le_left _ _))
  have h1 : d * volume (Icc 0 (min δ ε / 2)) ≤ c * volume (Icc 0 (min δ ε / 2)) := by
    rw [← setLIntegral_const, ← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_Icc fun t ht => (hmem t ht).1.le).trans ?_
    refine (hle _ ⟨hb0, hb1.trans_le (min_le_right _ _)⟩).trans ?_
    exact setLIntegral_mono' measurableSet_Icc fun t ht => (hmem t ht).2.le
  rw [Real.volume_Icc, sub_zero] at h1
  exact absurd ((ENNReal.mul_le_mul_iff_left (by simpa using hb0) ENNReal.ofReal_ne_top).1 h1)
    (not_le.2 hd1)

/-- Through every point there is a smooth curve with a given velocity. -/
theorem exists_curve (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ (γ : ℝ → M) (ε : ℝ), 0 < ε ∧ γ 0 = x ∧ ContMDiffOn 𝓘(ℝ) (𝓡 n) ∞ γ (Ioo (-ε) ε) ∧
      (mfderiv 𝓘(ℝ) (𝓡 n) γ 0 1 : EuclideanSpace ℝ (Fin n)) = v := by
  set ψ := extChartAt (𝓡 n) x with hψ
  have hl : ContDiff ℝ ∞ fun u : ℝ => ψ x + u • v :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : (fun u : ℝ => ψ.symm (ψ x + u • v)) 0 = x := by
    simp [hψ]
  have hT : ∀ᶠ u in 𝓝 (0 : ℝ), ψ x + u • v ∈ ψ.target :=
    (hl.continuous.tendsto' 0 (ψ x) (by simp)).eventually
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 hT
  refine ⟨fun u => ψ.symm (ψ x + u • v), ε, hε, h0, ?_, ?_⟩
  · refine (contMDiffOn_extChartAt_symm x).comp hl.contMDiff.contMDiffOn fun u hu => hsub ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hu
  · have hd : HasMFDerivAt 𝓘(ℝ) (𝓡 n) (fun u : ℝ => ψ.symm (ψ x + u • v)) 0
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
      refine ⟨?_, ?_⟩
      · have h1 : ContinuousAt ψ.symm ((fun u : ℝ => ψ x + u • v) 0) := by
          simpa [hψ] using continuousAt_extChartAt_symm (I := 𝓡 n) x
        exact ContinuousAt.comp (f := fun u : ℝ => ψ x + u • v) (x := (0 : ℝ)) h1
          hl.continuous.continuousAt
      · have hd : HasFDerivAt (fun u : ℝ => ψ x + u • v)
            ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
          ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add _
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          PartialEquiv.refl_symm, id_eq, Function.comp_def, modelWithCornersSelf_coe, range_id]
        rw [show ψ.symm (ψ x + (0 : ℝ) • v) = x from h0]
        refine (hd.congr_of_eventuallyEq ?_).hasFDerivWithinAt
        filter_upwards [hT] with u hu using ψ.right_inv hu
    rw [hd.mfderiv]
    exact one_smul ℝ v

/-- The speed of a smooth curve is continuous. -/
theorem continuousAt_speed (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 n) ∞ γ (Ioo (-ε) ε)) :
    ContinuousAt (fun t => ENNReal.ofReal
      √(g.inner (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) 0 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have h0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hsec : Continuous fun t : ℝ => (⟨t, 1⟩ : TangentBundle 𝓘(ℝ) ℝ) := by
    have := contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := 0) (V := fun _ : ℝ => (1 : ℝ))
    exact (this.2 contDiff_const).continuous
  have hT := hγ.continuousOn_tangentMapWithin (by simp) isOpen_Ioo.uniqueMDiffOn
  have hv : ContinuousAt (fun t => (⟨γ t, mfderiv 𝓘(ℝ) (𝓡 n) γ t 1⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x)) 0 := by
    have := (hT.comp hsec.continuousOn (s := Ioo (-ε) ε) fun t ht => ht).continuousAt h0
    refine this.congr ?_
    filter_upwards [h0] with t ht
    rw [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen isOpen_Ioo ht]
  have := hv.inner_bundle hv
  exact ENNReal.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp this)

/-- **Isometries preserve lengths, and only they do**: a diffeomorphism is an isometry exactly when
it preserves the lengths of all curves of class `C¹`. -/
theorem isIsometry_iff_length (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) :
    IsIsometry g h f ↔ ∀ (γ : ℝ → M) (a b : ℝ), ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc a b) →
      length h (f ∘ γ) a b = length g γ a b := by
  refine ⟨fun hf γ a b _ => length_comp hf γ a b, fun hf => ?_⟩
  have key : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)),
      h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x v) = g.inner x v v := by
    intro x v
    obtain ⟨γ, ε, hε, rfl, hγ, rfl⟩ := exists_curve x v
    have hγ' : ContMDiffOn 𝓘(ℝ) (𝓡 n) ∞ (f ∘ γ) (Ioo (-ε) ε) := f.contMDiff.comp_contMDiffOn hγ
    have hlen : ∀ b ∈ Ioo 0 ε, ∫⁻ t in Icc 0 b, ENNReal.ofReal
        √(h.inner ((f ∘ γ) t) (mfderiv 𝓘(ℝ) (𝓡 n) (f ∘ γ) t 1)
          (mfderiv 𝓘(ℝ) (𝓡 n) (f ∘ γ) t 1)) =
        ∫⁻ t in Icc 0 b, ENNReal.ofReal
          √(g.inner (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)) := by
      intro b hb
      rw [← length_eq, ← length_eq]
      exact hf γ 0 b ((hγ.mono (Icc_subset_Ioo (by linarith) hb.2)).of_le (by simp))
    have he := le_antisymm
      (le_of_lintegral_le (continuousAt_speed h hε hγ') (continuousAt_speed g hε hγ) hε
        fun b hb => (hlen b hb).le)
      (le_of_lintegral_le (continuousAt_speed g hε hγ) (continuousAt_speed h hε hγ') hε
        fun b hb => (hlen b hb).ge)
    have hpos : ∀ (y : N) (w : TangentSpace (𝓡 n) y), 0 ≤ h.inner y w w := fun y w => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (h.pos y w hw).le
    have hpos' : ∀ (y : M) (w : TangentSpace (𝓡 n) y), 0 ≤ g.inner y w w := fun y w => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (g.pos y w hw).le
    rw [mfderiv_comp_curve, ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_inj (hpos _ _) (hpos' _ _)] at he
    exact he
  intro x v w
  have h1 := key x (v + w)
  have h2 := key x v
  have h3 := key x w
  have h4 := h.symm (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
  have h5 := g.symm x v w
  simp only [map_add, add_apply] at h1
  linarith

/-- The distance of two points for a Riemannian metric: the infimum of the lengths of the curves
between them. -/
def edist (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist (𝓡 n) x y

/-- A diffeomorphism that preserves the lengths of all curves does not increase distances. -/
theorem edist_le {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hf : ∀ (γ : ℝ → M) (a b : ℝ),
    length h (f ∘ γ) a b = length g γ a b) (x y : M) : edist h (f x) (f y) ≤ edist g x y := by
  refine le_of_forall_gt fun r hr => ?_
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, hlt⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  refine (Manifold.riemannianEDist_le_pathELength (γ := f ∘ γ)
    ((f.contMDiff.of_le (by simp)).comp_contMDiffOn hγ) (congrArg f h0) (congrArg f h1)
      zero_le_one).trans_lt ?_
  exact (hf γ 0 1).trans_lt hlt

/-- Isometries preserve the Riemannian distance. -/
theorem edist_eq {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hf : IsIsometry g h f) (x y : M) :
    edist h (f x) (f y) = edist g x y := by
  refine le_antisymm (edist_le (length_comp hf) x y) ?_
  have := edist_le (f := f.symm) (h := g) (g := h) (fun γ a b => by
    rw [← length_comp hf, ← Function.comp_assoc]
    congr
    ext t
    simp) (f x) (f y)
  simpa using this

end Checks.RiemannianIsometry
