/-
Functions and forms on a surface in half discs.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.HalfDisc
import Canon.Lemmas.BareCurves.CurveFamily.Patch

/-!
# The Banach spaces of functions and forms in half discs

The spaces of functions and forms on a surface are defined by the charts at finitely many points.
Here the charts are replaced by half discs.

## Main definitions

* `BareCurves.discDeriv`: the derivative of a function in the half disc at a point.
* `BareCurves.discForm`: the values of a form there.

## Main results

* `BareCurves.coeFn_discDeriv`, `BareCurves.coeFn_discForm`: their values.
* `BareCurves.exists_antilipschitzWith_discForm`: a form is determined by its values.
-/

open MeasureTheory Metric Set SkeinCount
open HolomorphicDisc (halfDisc)
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace BareCurves

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The coordinates of a point of the half disc. -/
def discCoord (x : S) : ℂ ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (patchScale x) (patchScale_pos x).ne')).trans
    Complex.equivRealProdCLM

theorem discCoord_apply (x : S) (t : ℂ) :
    discCoord x t = (patchScale x * t.re, patchScale x * t.im) := by
  simp [discCoord, Units.smul_def]

theorem planeCoord_symm_discCoord (x : S) (t : ℂ) :
    planeCoord.symm (discCoord x t) = planeEquiv.symm (patchCoord x t) := by
  rw [discCoord_apply, planeCoord_symm_apply]
  refine planeEquiv.injective ?_
  rw [planeEquiv.apply_symm_apply]
  have h (v : EuclideanSpace ℝ (Fin 2)) : planeEquiv v = ⟨v 1, v 0⟩ := rfl
  rw [h]
  apply Complex.ext <;> simp [patchCoord]

theorem param_discCoord (x : S) (t : ℂ) : param x (discCoord x t) = patch x t :=
  congrArg (extChartAt (𝓡∂ 2) x).symm (planeCoord_symm_discCoord x t)

theorem exists_map_discCoord (x : S) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ (volume : Measure ℂ).map (discCoord x) = c • volume :=
  ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
    Measure.isAddLeftInvariant_eq_smul ((volume : Measure ℂ).map (discCoord x)) volume⟩

/-- The points of the half disc in the support of the cut-off function. -/
theorem mem_of_discCoord_mem {x : S} {t : ℂ} (h : discCoord x t ∈ piece x) :
    t ∈ patchSet x ∧ 0 ≤ t.re ∧ patch x t ∈ tsupport (bump x) := by
  obtain ⟨p, hp, h1⟩ := h
  have h2 : patchInv x p = t := by
    have h3 : planeEquiv (planeCoord.symm (coord x p)) = patchCoord x t := by
      rw [h1, planeCoord_symm_discCoord, planeEquiv.apply_symm_apply]
    rw [coord, planeCoord.symm_apply_apply] at h3
    exact (congrArg (· / (patchScale x * Complex.I : ℂ)) h3).trans
      (mul_div_cancel_left₀ _ (patchScale_mul_I_ne_zero x))
  refine ⟨h2 ▸ patchInv_mem hp, h2 ▸ patchInv_re_nonneg x p, ?_⟩
  rwa [← h2, patch_patchInv ((bump x).tsupport_subset_extChartAt_source hp)]

variable {F : Type} [NormedAddCommGroup F]

theorem memLp_toDisc (x : S) (g : Lp F 4 ((volume : Measure (ℝ × ℝ)).restrict (piece x))) :
    MemLp ((piece x).indicator g ∘ discCoord x) 4 (volume : Measure ℂ) := by
  obtain ⟨c, -, hc⟩ := exists_map_discCoord x
  refine (discCoord x).toHomeomorph.measurableEmbedding.memLp_map_measure_iff.1 ?_
  have h1 : MemLp ((piece x).indicator g) 4 volume :=
    (memLp_indicator_iff_restrict (isCompact_piece x).measurableSet).2 (Lp.memLp g)
  exact h1.of_measure_le_smul (c := c) ENNReal.coe_ne_top hc.le

theorem quasiMeasurePreserving_discCoord (x : S) :
    Measure.QuasiMeasurePreserving (discCoord x) (volume : Measure ℂ) volume := by
  obtain ⟨c, -, hc⟩ := exists_map_discCoord x
  exact ⟨(discCoord x).continuous.measurable, hc ▸ Measure.smul_absolutelyContinuous⟩

theorem toDisc_congr (x : S) {g h : ℝ × ℝ → F}
    (hgh : g =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (piece x)] h) :
    (piece x).indicator g ∘ discCoord x =ᵐ[volume] (piece x).indicator h ∘ discCoord x :=
  (quasiMeasurePreserving_discCoord x).ae_eq_comp
    ((ae_eq_restrict_iff_indicator_ae_eq (isCompact_piece x).measurableSet).1 hgh)

/-- The functions in a chart as functions in the half disc. -/
theorem exists_toDisc (x : S) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ T : ChartSpace F x →L[ℝ] Lp F 4 (volume : Measure ℂ), (∃ K, AntilipschitzWith K T) ∧
      ∀ g : Lp F 4 ((volume : Measure (ℝ × ℝ)).restrict (piece x)),
        T g =ᵐ[volume] (piece x).indicator g ∘ discCoord x := by
  obtain ⟨c, hc0, hc⟩ := exists_map_discCoord x
  let T : ChartSpace F x →ₗ[ℝ] Lp F 4 (volume : Measure ℂ) :=
    { toFun := fun g => (memLp_toDisc x g).toLp _
      map_add' := fun g h => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        refine (toDisc_congr x (Lp.coeFn_add g h)).trans (.of_forall fun t => ?_)
        exact congrFun (indicator_add (piece x) _ _) _
      map_smul' := fun r g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        refine (toDisc_congr x (Lp.coeFn_smul r g)).trans (.of_forall fun t => ?_)
        exact congrFun (indicator_const_smul (piece x) r _) _ }
  let k : ℝ≥0 := c ^ (1 / 4 : ℝ)
  have hk : 0 < k := NNReal.rpow_pos (pos_iff_ne_zero.2 hc0)
  have hT (g : Lp F 4 ((volume : Measure (ℝ × ℝ)).restrict (piece x))) : ‖T g‖ = k * ‖g‖ := by
    have h1 : eLpNorm ((piece x).indicator g ∘ discCoord x) 4 volume =
        eLpNorm ((piece x).indicator g) 4 ((volume : Measure ℂ).map (discCoord x)) :=
      ((discCoord x).toHomeomorph.measurableEmbedding.eLpNorm_map_measure).symm
    rw [hc, eLpNorm_smul_measure_of_ne_top' (by norm_num),
      eLpNorm_indicator_eq_eLpNorm_restrict (isCompact_piece x).measurableSet] at h1
    refine (Lp.norm_toLp _ (memLp_toDisc x g)).trans ((congrArg ENNReal.toReal h1).trans ?_)
    rw [Lp.norm_def]
    simp [k, ENNReal.smul_def]
  have hT' (g : ChartSpace F x) : ‖T g‖ = k * ‖g‖ := hT g
  refine ⟨T.mkContinuous k fun g => (hT' g).le, ⟨k⁻¹, AddMonoidHomClass.antilipschitz_of_bound _
    fun g => ?_⟩, fun g => (memLp_toDisc x g).coeFn_toLp⟩
  have h1 : ‖g‖ = (k⁻¹ : ℝ≥0) * ‖T g‖ := by
    rw [hT', NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 hk.ne')]
  exact h1.le

/-- The functions in a chart as functions in the half disc. -/
def toDisc (x : S) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ChartSpace F x →L[ℝ] Lp F 4 (volume : Measure ℂ) := (exists_toDisc x F).choose

/-- The support of the cut-off function in the half disc. -/
def discPiece (x : S) : Set ℂ := discCoord x ⁻¹' piece x

variable [NormedSpace ℝ F] [CompactSpace S]

theorem coeFn_toDisc_pull (x : S) (g : C(S, F)) :
    toDisc x F (pull x g) =ᵐ[volume] (discPiece x).indicator (g ∘ patch x) := by
  refine ((exists_toDisc x F).choose_spec.2 _).trans ((toDisc_congr x
    (memLp_comp_param x g).coeFn_toLp).trans (.of_forall fun t => ?_))
  by_cases ht : discCoord x t ∈ piece x
  · rw [Function.comp_apply, indicator_of_mem ht, indicator_of_mem (show t ∈ discPiece x from ht),
      Function.comp_apply, param_discCoord]
    rfl
  · rw [Function.comp_apply, indicator_of_notMem ht, indicator_of_notMem
      (show t ∉ discPiece x from ht)]

variable {n : ℕ}

/-- The derivative of a function in the half disc, cut off. -/
def discDeriv (x : Centre S) : MapSpace S n →L[ℝ] Lp (ℂ →L[ℝ] Fin n → ℂ) 4 (volume : Measure ℂ) :=
  toDisc x.1 (ℂ →L[ℝ] Fin n → ℂ) ∘L postcomp ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ)
    (Fin n → ℂ)).flip (discCoord x.1)) x.1 ∘L chartGradient x

theorem coeFn_discDeriv (x : Centre S) (w : realFunctions S n)
    {d : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hd : ∀ p, d p = mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w.1 p) :
    discDeriv x (ofMap S n w) =ᵐ[volume] (discPiece x.1).indicator fun t =>
      bump x.1 (patch x.1 t) • d (patch x.1 t) ∘L patchVector x.1 t := by
  have h1 : discDeriv x (ofMap S n w) = toDisc x.1 _ (pull x.1 (((ContinuousLinearMap.compL ℝ ℂ
      (ℝ × ℝ) (Fin n → ℂ)).flip (discCoord x.1)).compLeftContinuous ℝ S (gradient x.1 w))) :=
    congrArg (toDisc x.1 _) (postcomp_pull _ x.1 (gradient x.1 w))
  rw [h1]
  refine (coeFn_toDisc_pull x.1 _).trans (.of_forall fun t => ?_)
  by_cases ht : t ∈ discPiece x.1
  · rw [indicator_of_mem ht, indicator_of_mem ht]
    have h2 := piece_subset x.1 ht
    refine ContinuousLinearMap.ext fun ζ => ?_
    show bump x.1 (patch x.1 t) • fderivWithin ℝ (w.1 ∘ param x.1) halfPlane
      (coord x.1 (patch x.1 t)) (discCoord x.1 ζ) =
        bump x.1 (patch x.1 t) • d (patch x.1 t) (patchVector x.1 t ζ)
    congr 1
    have h3 := fderivWithin_comp_param h2 (w.2.1.mdifferentiable (by simp) _) (discCoord x.1 ζ)
    rw [planeCoord_symm_discCoord, param_discCoord] at h3
    have h4 : coord x.1 (patch x.1 t) = discCoord x.1 t := by
      rw [← param_discCoord, coord_param h2]
    rw [← h4] at h3
    exact h3.trans (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) =>
      L (patchVector x.1 t ζ)) (hd _).symm)
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]

/-- The values of a form in the half disc, cut off. -/
def discForm (x : Centre S) : FormSpace S n →L[ℝ] Lp (Fin n → ℂ) 4 (volume : Measure ℂ) :=
  patchScale x.1 • toDisc x.1 (Fin n → ℂ) ∘L chartForm x

omit [CompactSpace S] in
theorem patchVector_one (x : S) (t : ℂ) :
    patchVector x t 1 = patchScale x • inward x (patch x t) := by
  have h1 := planeCoord_symm_discCoord x 1
  have h2 : discCoord x 1 = patchScale x • ((1 : ℝ), (0 : ℝ)) := by simp [discCoord_apply]
  rw [h2, map_smul, planeCoord_symm_one] at h1
  exact (congrArg (tangentCoordChange (𝓡∂ 2) x (patch x t) (patch x t)) h1).symm.trans
    (map_smul _ _ _)

theorem coeFn_discForm (x : Centre S) (f : antilinearForms S n) :
    discForm x (ofForm S n f) =ᵐ[volume] (discPiece x.1).indicator fun t =>
      bump x.1 (patch x.1 t) • f.1 (patch x.1 t) (patchVector x.1 t 1) := by
  have h1 : discForm x (ofForm S n f) =
      patchScale x.1 • toDisc x.1 (Fin n → ℂ) (pull x.1 (component x.1 f)) := rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul (patchScale x.1)
    (toDisc x.1 (Fin n → ℂ) (pull x.1 (component x.1 f))), coeFn_toDisc_pull x.1 (component x.1 f)]
    with t h2 h3
  rw [h2, Pi.smul_apply, h3]
  by_cases ht : t ∈ discPiece x.1
  · rw [indicator_of_mem ht, indicator_of_mem ht, patchVector_one, map_smul, smul_comm (bump x.1 _)]
    rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]

/-- A form is determined by its values in the half discs. -/
theorem exists_antilipschitzWith_discForm (S : Type) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] (n : ℕ) :
    ∃ K, AntilipschitzWith K
      (ContinuousLinearMap.pi fun x : Centre S => discForm (n := n) x) := by
  choose K hK using fun x : Centre S => (exists_toDisc x.1 (Fin n → ℂ)).choose_spec.1
  let T := ContinuousLinearMap.pi fun x : Centre S => discForm (n := n) x
  let M (x : Centre S) : ℝ≥0 := K x * (patchScale x.1)⁻¹.toNNReal
  refine ⟨∑ x, M x, AddMonoidHomClass.antilipschitz_of_bound _ fun f =>
    norm_form_le (by positivity) fun x => ?_⟩
  have h1 := (hK x).le_mul_norm (map_zero _) (chartForm x f)
  have h2 : ‖discForm x f‖ = patchScale x.1 * ‖toDisc x.1 (Fin n → ℂ) (chartForm x f)‖ :=
    (norm_smul (patchScale x.1) (toDisc x.1 (Fin n → ℂ) (chartForm x f))).trans
      (by rw [Real.norm_of_nonneg (patchScale_pos x.1).le])
  have h3 : K x * ‖toDisc x.1 (Fin n → ℂ) (chartForm x f)‖ = M x * ‖discForm x f‖ := by
    rw [h2, NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.2 (patchScale_pos x.1).le), mul_assoc,
      inv_mul_cancel_left₀ (patchScale_pos x.1).ne']
  have h4 : M x ≤ ∑ x, M x := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ x)
  exact h1.trans (h3.trans_le (mul_le_mul h4 (norm_le_pi_norm (T f) x) (norm_nonneg _)
    (NNReal.coe_nonneg _)))

omit [CompactSpace S] in
/-- A smooth function that is one on the support of the cut-off function. -/
theorem exists_discCutoff (x : S) : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ patchSet x ∧
    (∀ t ∈ discPiece x, ∀ᶠ s in 𝓝 t, χ s = 1) ∧ ∀ t, ‖χ t‖ ≤ 1 := by
  obtain ⟨χ, h0, h1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    (isOpen_patchSet x).isClosed_compl
    ((isCompact_piece x).isClosed.preimage (discCoord x).continuous)
    (disjoint_left.2 fun t ht h => ht (mem_of_discCoord_mem h).1)
  refine ⟨χ, χ.contMDiff.contDiff, fun t ht => ?_,
    fun t ht => eventually_nhdsSet_iff_forall.1 h1 t ht, fun t => by
      rw [Real.norm_of_nonneg (hχ t).1]
      exact (hχ t).2⟩
  by_contra h
  exact notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 t h) ht

end BareCurves
