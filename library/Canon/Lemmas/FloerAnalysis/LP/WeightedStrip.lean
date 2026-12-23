/-
The Sobolev space of the strip with an exponential weight.
-/
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Canon.Lemmas.FloerAnalysis.StripModel.StripJets
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Exponential weights on the strip

Let `τ` be a smooth function of the time with `τ t = |t|` for `1 ≤ |t|`.  The maps of the strip
that lie in `L^p` for the measure `e^(δτ)`, with their partial derivatives, are the maps `f` for
which `e^(δτ/p) f` is of class `W^{1,p}`.

## Main results

* `FloerAnalysis.HasWeakPartial.ae_eq_interior`: weak partial derivatives are unique.
* `FloerAnalysis.LP.memLp_withDensity_exp_iff`: weights of `L^p` spaces and multiplication.
* `FloerAnalysis.LP.exists_mem_sobolevSpace_exp_iff`,
  `FloerAnalysis.LP.exists_mem_stripBoundarySpace_exp_iff`: the weighted space, without and with
  boundary conditions.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A weak partial derivative is locally integrable. -/
theorem HasWeakPartial.locallyIntegrableOn {U : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (h : HasWeakPartial U v f g) : LocallyIntegrableOn g (interior U) := by
  intro x hx
  obtain ⟨ε, hε, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hx)
  let φ : ContDiffBump x := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  obtain ⟨h₁, -, -⟩ := h φ φ.contDiff φ.hasCompactSupport (by rwa [φ.tsupport_eq])
  refine ⟨Metric.closedBall x (ε / 2), mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds x (half_pos hε)), ?_⟩
  have hsub : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans (hs.trans interior_subset)
  refine (h₁.mono_set hsub).congr_fun (fun y hy => ?_) Metric.isClosed_closedBall.measurableSet
  simp only [φ.one_of_mem_closedBall hy, one_smul]

/-- Two weak partial derivatives of one map agree almost everywhere on the interior. -/
theorem HasWeakPartial.ae_eq_interior {U : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g g' : ℝ × ℝ → V}
    (h : HasWeakPartial U v f g) (h' : HasWeakPartial U v f g') :
    g =ᵐ[volume.restrict (interior U)] g' := by
  have key := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h.locallyIntegrableOn.sub h'.locallyIntegrableOn) fun w hw hc hs => by
    obtain ⟨h₁, -, he⟩ := h w hw hc hs
    obtain ⟨h₁', -, he'⟩ := h' w hw hc hs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hx (interior_subset (hs hm))]]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub h₁ h₁', he, he', sub_self]
  refine (ae_restrict_iff' isOpen_interior.measurableSet).2 ?_
  filter_upwards [key] with x hx hm
  exact sub_eq_zero.1 (hx hm)

namespace LP

omit [CompleteSpace V] in
/-- A map is in `L^p` for the density `e^a` if and only if its product with `e^(a/p)` is in
`L^p`. -/
theorem memLp_withDensity_exp_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (hp : p ≠ 0) (hp' : p ≠ ⊤) {a : X → ℝ} (ha : Measurable a) {f : X → V} :
    MemLp f p (μ.withDensity fun x => ENNReal.ofReal (Real.exp (a x))) ↔
      MemLp (fun x => Real.exp (a x / p.toReal) • f x) p μ := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (a x)) := ha.exp.ennreal_ofReal
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hmeas : AEStronglyMeasurable f (μ.withDensity fun x => ENNReal.ofReal (Real.exp (a x))) ↔
      AEStronglyMeasurable (fun x => Real.exp (a x / p.toReal) • f x) μ := by
    have h₁ : AEStronglyMeasurable f (μ.withDensity fun x => ENNReal.ofReal (Real.exp (a x))) ↔
        AEStronglyMeasurable f μ :=
      ⟨fun h => h.mono_ac (withDensity_absolutelyContinuous' hm.aemeasurable
        (ae_of_all _ fun x => by simp [Real.exp_pos])),
        fun h => h.mono_ac (withDensity_absolutelyContinuous _ _)⟩
    refine h₁.trans ⟨fun h => (ha.div_const _).exp.aestronglyMeasurable.smul h, fun h => ?_⟩
    refine ((ha.div_const p.toReal).neg.exp.aestronglyMeasurable.smul h).congr
      (ae_of_all _ fun x => ?_)
    simp [smul_smul, ← Real.exp_add]
  refine and_congr hmeas ?_
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp hp',
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp hp',
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm (ae_of_all _ fun x => by simp)]
  refine iff_of_eq (congrArg (· < ⊤) (lintegral_congr fun x => ?_))
  rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hpos.le, Pi.mul_apply,
    Real.enorm_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← Real.exp_mul, div_mul_cancel₀ _ hpos.ne']

/-- A smooth function which is `|t|` for `1 ≤ |t|` has a bounded derivative. -/
theorem exists_abs_deriv_le {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 1 ≤ |t| → τ t = |t|) :
    ∃ C, ∀ t, |deriv τ t| ≤ C := by
  have hc : Continuous (deriv τ) := hτ.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, fun t => ?_⟩
  rcases le_or_gt |t| 1 with ht | ht
  · exact (hC t (abs_le.1 ht)).trans (le_max_left _ _)
  refine le_trans (le_of_eq ?_) (le_max_right C 1)
  have hev : τ =ᶠ[𝓝 t] fun s => |s| := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
      using hτ' s hs.le
  rw [hev.deriv_eq]
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [deriv_abs_neg h]
  · exact absurd ht (by simp)
  · simp [deriv_abs_pos h]

/-- The weak partial derivatives of the product of `f` with `e^(δτ/p)`. -/
theorem hasWeakPartial_exp_smul {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (c : ℝ) {f g h : ℝ × ℝ → V}
    (hf : LocallyIntegrable f (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hg : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) f g)
    (hh : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) f h) :
    HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) (fun x => Real.exp (c * τ x.2) • f x)
        (fun x => Real.exp (c * τ x.2) • g x) ∧
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) (fun x => Real.exp (c * τ x.2) • f x)
        (fun x => Real.exp (c * τ x.2) • h x +
          (c * deriv τ x.2) • Real.exp (c * τ x.2) • f x) := by
  have hE : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.exp (c * τ x.2) :=
    (contDiff_const.mul (hτ.comp contDiff_snd)).exp
  have hd : ∀ x : ℝ × ℝ, fderiv ℝ (fun x : ℝ × ℝ => Real.exp (c * τ x.2)) x =
      (Real.exp (c * τ x.2) * (c * deriv τ x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := fun x => by
    have h := ((((hτ.differentiable (by simp) x.2).hasDerivAt.const_mul c).exp).hasFDerivAt).comp x
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
    rw [show fderiv ℝ (fun x : ℝ × ℝ => Real.exp (c * τ x.2)) x = _ from h.fderiv]
    ext <;> simp
  have hm : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := measurableSet_Icc.prod .univ
  refine ⟨(hasWeakPartial_smul hm subset_rfl isClosed_univ inter_subset_right hE
    (fun x hx => absurd (mem_univ x) hx) hf hg).congr .rfl (ae_of_all _ fun x => ?_),
    (hasWeakPartial_smul hm subset_rfl isClosed_univ inter_subset_right hE
    (fun x hx => absurd (mem_univ x) hx) hf hh).congr .rfl (ae_of_all _ fun x => ?_)⟩
  · simp [hd]
  · simp [hd, smul_smul, mul_comm]

section Weighted

variable {τ : ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g h : ℝ × ℝ → V}

/-- **The weighted Sobolev space**: a map of the strip and its weak partial derivatives are in
`L^p` for the density `e^(δτ)` if and only if the product of the map with `e^(δτ/p)` is of class
`W^{1,p}`. -/
theorem exists_mem_sobolevSpace_exp_iff (hp : p ≠ ⊤) (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ∀ t, 1 ≤ |t| → τ t = |t|) (δ : ℝ)
    (hg : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) f g)
    (hh : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) f h) :
    (∃ ξ ∈ sobolevSpace V (Icc (0 : ℝ) 1 ×ˢ univ) p,
        (fun x => (ξ x).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)]
          fun x => Real.exp (δ * τ x.2 / p.toReal) • f x) ↔
      ∀ u ∈ ({f, g, h} : Set (ℝ × ℝ → V)),
        MemLp u p ((volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)).withDensity
          fun x => ENNReal.ofReal (Real.exp (δ * τ x.2))) := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hmτ : Measurable fun x : ℝ × ℝ => δ * τ x.2 :=
    (hτ.continuous.measurable.comp measurable_snd).const_mul δ
  simp only [memLp_withDensity_exp_iff h0 hp hmτ, mem_insert_iff, mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  obtain ⟨C, hC⟩ := exists_abs_deriv_le hτ hτ'
  set c : ℝ := δ / p.toReal with hc
  have hcτ : ∀ x : ℝ × ℝ, δ * τ x.2 / p.toReal = c * τ x.2 := fun x => by rw [hc]; ring
  simp only [hcτ]
  set μ : Measure (ℝ × ℝ) := volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isClosed_Icc.prod isClosed_univ
  -- the product determines the partial derivatives
  have key : MemLp (fun x => Real.exp (c * τ x.2) • f x) p μ →
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) (fun x => Real.exp (c * τ x.2) • f x)
        (fun x => Real.exp (c * τ x.2) • g x) ∧
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) (fun x => Real.exp (c * τ x.2) • f x)
        (fun x => Real.exp (c * τ x.2) • h x +
          (c * deriv τ x.2) • Real.exp (c * τ x.2) • f x) ∧
      MemLp (fun x => (c * deriv τ x.2) • Real.exp (c * τ x.2) • f x) p μ := by
    intro hF
    have hloc : LocallyIntegrable f μ := by
      refine (locallyIntegrableOn_iff_locallyIntegrable_restrict hclosed).1 ?_
      have h₁ := LocallyIntegrableOn.continuousOn_smul hclosed.isLocallyClosed
        ((locallyIntegrableOn_iff_locallyIntegrable_restrict hclosed).2
          (hF.locallyIntegrable Fact.out))
        (g := fun x : ℝ × ℝ => Real.exp (-(c * τ x.2)))
        (((continuous_const.mul (hτ.continuous.comp continuous_snd)).neg.rexp).continuousOn)
      refine h₁.congr (ae_of_all _ fun x => ?_)
      simp [smul_smul, ← Real.exp_add]
    obtain ⟨k₁, k₂⟩ := hasWeakPartial_exp_smul hτ c hloc hg hh
    have hd : Continuous fun x : ℝ × ℝ => c * deriv τ x.2 :=
      ((hτ.continuous_deriv (by simp)).comp continuous_snd).const_mul c
    refine ⟨k₁, k₂, hF.of_le_mul (c := |c| * C) (hd.aestronglyMeasurable.smul hF.1)
      (ae_of_all _ fun x => ?_)⟩
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
      (norm_nonneg _)
  constructor
  · rintro ⟨ξ, ⟨hξ₁, hξ₂⟩, he⟩
    have hF := (memLp_congr_ae he).1 (Lp.memLp ξ).fst
    obtain ⟨k₁, k₂, hD⟩ := key hF
    have e₁ := (hξ₁.congr he .rfl).ae_eq_interior k₁
    have e₂ := (hξ₂.congr he .rfl).ae_eq_interior k₂
    rw [Measure.restrict_congr_set StripModel.interior_strip_ae_eq] at e₁ e₂
    refine ⟨hF, (memLp_congr_ae e₁).1 (Lp.memLp ξ).snd.fst, ?_⟩
    refine (((memLp_congr_ae e₂).1 (Lp.memLp ξ).snd.snd).sub hD).ae_eq (ae_of_all _ fun x => ?_)
    simp
  · rintro ⟨hF, hG, hH⟩
    obtain ⟨k₁, k₂, hD⟩ := key hF
    have hm : MemLp (fun x => (Real.exp (c * τ x.2) • f x, Real.exp (c * τ x.2) • g x,
        Real.exp (c * τ x.2) • h x + (c * deriv τ x.2) • Real.exp (c * τ x.2) • f x)) p μ :=
      .of_fst_snd ⟨hF, .of_fst_snd ⟨hG, hH.add hD⟩⟩
    have he := hm.coeFn_toLp
    exact ⟨hm.toLp _, ⟨k₁.congr (he.mono fun x hx => by simp only [hx])
      (he.mono fun x hx => by simp only [hx]), k₂.congr (he.mono fun x hx => by simp only [hx])
      (he.mono fun x hx => by simp only [hx])⟩, he.mono fun x hx => by simp only [hx]⟩

/-- The weighted Sobolev space with boundary conditions: for a map continuous on the closed strip,
the product with `e^(δτ/p)` is in the space with boundary conditions if and only if the map and its
partial derivatives are in `L^p` for the density `e^(δτ)` and its values on the edges satisfy the
conditions. -/
theorem exists_mem_stripBoundarySpace_exp_iff (hp : p ≠ ⊤) (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ∀ t, 1 ≤ |t| → τ t = |t|) (δ : ℝ) {F₀ F₁ : ℝ → Submodule ℝ V}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ))
    (hg : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) f g)
    (hh : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) f h) :
    (∃ ξ ∈ stripBoundarySpace F₀ F₁ p,
        (fun x => (ξ x).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)]
          fun x => Real.exp (δ * τ x.2 / p.toReal) • f x) ↔
      (∀ t, f (0, t) ∈ F₀ t ∧ f (1, t) ∈ F₁ t) ∧ ∀ u ∈ ({f, g, h} : Set (ℝ × ℝ → V)),
        MemLp u p ((volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)).withDensity
          fun x => ENNReal.ofReal (Real.exp (δ * τ x.2))) := by
  have hE : ContinuousOn (fun x : ℝ × ℝ => Real.exp (δ * τ x.2 / p.toReal) • f x)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((continuous_const.mul (hτ.continuous.comp continuous_snd)).div_const _).rexp.continuousOn.smul
      hf
  have hmem : ∀ (S : Submodule ℝ V) (a : ℝ) (y : V), Real.exp a • y ∈ S ↔ y ∈ S := fun S a y =>
    S.smul_mem_iff (Real.exp_pos a).ne'
  rw [← exists_mem_sobolevSpace_exp_iff hp hτ hτ' δ hg hh]
  constructor
  · rintro ⟨ξ, ⟨hξ, u, hu, hue, hb⟩, he⟩
    refine ⟨fun t => ?_, ξ, hξ, he⟩
    have heq := StripModel.eqOn_strip (he.symm.trans hue) hE hu
    have h₀ := heq (x := (0, t)) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
    have h₁ := heq (x := (1, t)) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
    obtain ⟨b₀, b₁⟩ := hb t
    rw [← h₀, hmem] at b₀
    rw [← h₁, hmem] at b₁
    exact ⟨b₀, b₁⟩
  · rintro ⟨hb, ξ, hξ, he⟩
    exact ⟨ξ, ⟨hξ, _, hE, he, fun t => ⟨(hmem _ _ _).2 (hb t).1, (hmem _ _ _).2 (hb t).2⟩⟩, he⟩

end Weighted

end LP

end FloerAnalysis
