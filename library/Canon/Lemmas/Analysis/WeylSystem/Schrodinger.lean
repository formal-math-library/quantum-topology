import Canon.Lemmas.Analysis.WeylSystem.Schur
import Canon.Skein.Cluster.QuantumEnsemble.Intertwiner
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The Schrödinger Weyl system

On `L²(ℝ^ι)` the operator `W (a, s)` translates by `s` and multiplies by
`exp (i (a·x + a·s / 2))`. This is an irreducible, strongly continuous Weyl system for
`ω((a,s),(a',s')) = a·s' - a'·s`.

## Main results

* `WeylSystem.weylSystem_schrodinger`: the Weyl relations.
* `WeylSystem.dense_span_schrodinger`: every nonzero vector is cyclic.
* `WeylSystem.irreducible_schrodinger`: irreducibility.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace FourierTransform ContDiff SchwartzMap ENNReal

noncomputable section

namespace WeylSystem

variable (ι : Type*) [Fintype ι]

/-- The symplectic form `a·s' - a'·s` on pairs. -/
def stdForm : LinearMap.BilinForm ℝ ((ι → ℝ) × (ι → ℝ)) :=
  LinearMap.mk₂ ℝ (fun u v => u.1 ⬝ᵥ v.2 - v.1 ⬝ᵥ u.2)
    (fun u u' v => by simp [add_dotProduct, dotProduct_add]; ring)
    (fun c u v => by simp [smul_dotProduct, dotProduct_smul]; ring)
    (fun u v v' => by simp [add_dotProduct, dotProduct_add]; ring)
    (fun c u v => by simp [smul_dotProduct, dotProduct_smul]; ring)

variable {ι}

/-- The symbol `exp (i (a·x + a·s / 2))` of the Weyl operator at `(a, s)`. -/
def schrodingerPhase (u : (ι → ℝ) × (ι → ℝ)) : C(ι → ℝ, Circle) :=
  ⟨fun x => Circle.exp (u.1 ⬝ᵥ x + u.1 ⬝ᵥ u.2 / 2), by
    simp only [dotProduct]
    fun_prop⟩

/-- The Schrödinger operator at `(a, s)`. -/
def schrodinger (u : (ι → ℝ) × (ι → ℝ)) :
    Lp ℂ 2 (volume : Measure (ι → ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ι → ℝ)) :=
  (Lp.circleMul (schrodingerPhase u)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + u.2)
      (measurePreserving_add_right volume u.2)).toContinuousLinearMap

/-- Multiplication by a symbol of modulus one, almost everywhere. -/
theorem coeFn_circleMul {α : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace α]
    [OpensMeasurableSpace α] (h : C(α, Circle)) (f : Lp ℂ 2 μ) :
    (Lp.circleMul h f : α → ℂ) =ᵐ[μ] fun x => (h x : ℂ) * f x := by
  have hL : MemLp (fun x => (h x : ℂ)) ⊤ μ :=
    memLp_top_of_bound (continuous_subtype_val.comp h.continuous).aestronglyMeasurable 1
      (.of_forall fun x => (Circle.norm_coe (h x)).le)
  change ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hL.toLp _) f : α → ℂ) =ᵐ[μ] _
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
    (hL.toLp _) f, hL.coeFn_toLp] with x h1 h2
  simp only [ContinuousLinearMap.holderL_apply_apply, h1, h2, ContinuousLinearMap.mul_apply']

/-- The Schrödinger operator, almost everywhere. -/
theorem coeFn_schrodinger (u : (ι → ℝ) × (ι → ℝ)) (f : Lp ℂ 2 (volume : Measure (ι → ℝ))) :
    (schrodinger u f : (ι → ℝ) → ℂ) =ᵐ[volume] fun x =>
      Complex.exp ((u.1 ⬝ᵥ x + u.1 ⬝ᵥ u.2 / 2 : ℝ) * Complex.I) * f (x + u.2) := by
  have hmp := measurePreserving_add_right (volume : Measure (ι → ℝ)) u.2
  filter_upwards [coeFn_circleMul (schrodingerPhase u)
    (Lp.compMeasurePreserving (fun x => x + u.2) hmp f),
    Lp.coeFn_compMeasurePreserving f hmp] with x h1 h2
  exact h1.trans (by rw [h2]; rfl)

/-- The Schrödinger operators are a Weyl system. -/
theorem weylSystem_schrodinger :
    WeylSystem (stdForm ι) (schrodinger (ι := ι)) where
  alt u := by simp [stdForm]
  map_zero := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [coeFn_schrodinger (0 : (ι → ℝ) × (ι → ℝ)) f] with x hx
    rw [hx]
    simp
  map_mul u v := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    have hqmp := (measurePreserving_add_right (volume : Measure (ι → ℝ)) u.2).quasiMeasurePreserving
    filter_upwards [coeFn_schrodinger u (schrodinger v f),
      hqmp.ae (coeFn_schrodinger v f),
      coeFn_schrodinger (u + v) f,
      Lp.coeFn_smul (Complex.exp ((-(stdForm ι u v) / 2 : ℝ) * Complex.I))
        (schrodinger (u + v) f)] with x h1 h2 h3 h4
    simp only [mul_apply_eq_comp, smul_apply]
    rw [h1, h2, h4, Pi.smul_apply, smul_eq_mul, h3, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add, Prod.snd_add, add_assoc x]
    congr 2
    simp only [stdForm, LinearMap.mk₂_apply, Prod.fst_add, add_dotProduct, dotProduct_add]
    push_cast
    ring
  norm_map u f := by
    simp [schrodinger]
  continuous u f := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    -- translate by the group law to continuity at a fixed vector
    have hT : Continuous fun t : ℝ => Lp.compMeasurePreserving (fun x : ι → ℝ => x + t • u.2)
        (measurePreserving_add_right volume (t • u.2)) f :=
      Continuous.compMeasurePreservingLp (g := fun t : ℝ =>
        (⟨fun x => x + t • u.2, by fun_prop⟩ : C(ι → ℝ, ι → ℝ))) continuous_const
        (ContinuousMap.continuous_of_continuous_uncurry _
          (show Continuous fun q : ℝ × (ι → ℝ) => q.2 + q.1 • u.2 by fun_prop)) (fun t =>
          measurePreserving_add_right volume (t • u.2)) ENNReal.ofNat_ne_top
    set T := fun t : ℝ => Lp.compMeasurePreserving (fun x : ι → ℝ => x + t • u.2)
        (measurePreserving_add_right volume (t • u.2)) f with hTdef
    have hM : Tendsto (fun t : ℝ => Lp.circleMul (schrodingerPhase (t • u)) (T t₀)) (𝓝 t₀)
        (𝓝 (Lp.circleMul (schrodingerPhase (t₀ • u)) (T t₀))) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      set p : ℝ → (ι → ℝ) → ℂ := fun t x => (schrodingerPhase (t • u) x : ℂ) with hp
      have hlim : Tendsto (fun t => ∫⁻ x, ‖(p t x - p t₀ x) * T t₀ x‖ₑ ^ (2 : ℝ)) (𝓝 t₀)
          (𝓝 (∫⁻ _ : ι → ℝ, 0)) := by
        refine tendsto_lintegral_filter_of_dominated_convergence
          (fun x => (2 * ‖T t₀ x‖ₑ) ^ (2 : ℝ)) (.of_forall fun t => ?_) (.of_forall fun t =>
            .of_forall fun x => ?_) ?_ ?_
        · exact ((((continuous_subtype_val.comp (schrodingerPhase _).continuous).measurable.sub
            (continuous_subtype_val.comp (schrodingerPhase _).continuous).measurable).mul
            (Lp.stronglyMeasurable _).measurable).enorm.pow_const _)
        · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [enorm_mul]
          refine mul_le_mul' (enorm_sub_le.trans ?_) le_rfl
          simp only [hp, ← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one, one_add_one_eq_two,
            le_refl]
        · have h2 : ∫⁻ x, (2 * ‖T t₀ x‖ₑ) ^ (2 : ℝ) =
              2 ^ (2 : ℝ) * ∫⁻ x, ‖T t₀ x‖ₑ ^ (2 : ℝ) := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))]
          rw [h2]
          refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)) ?_
          have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
            (Lp.eLpNorm_lt_top (T t₀))
          simpa using h.ne
        · refine .of_forall fun x => ?_
          have hc : Continuous fun t => ‖(p t x - p t₀ x) * T t₀ x‖ₑ ^ (2 : ℝ) := by
            simp only [hp, schrodingerPhase, ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, Circle.coe_exp]
            fun_prop
          simpa using hc.tendsto t₀
      rw [lintegral_zero] at hlim
      have hsqrt := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hsqrt
      refine hsqrt.congr fun t => ?_
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
      simp only [Function.comp_apply, ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [coeFn_circleMul (schrodingerPhase (t • u)) (T t₀),
        coeFn_circleMul (schrodingerPhase (t₀ • u)) (T t₀)] with x h1 h2
      rw [Pi.sub_apply, h1, h2, hp, sub_mul]
    show Tendsto (fun t : ℝ => schrodinger (t • u) f) (𝓝 t₀) (𝓝 (schrodinger (t₀ • u) f))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hT.tendsto t₀)).add
        (tendsto_iff_norm_sub_tendsto_zero.1 hM)))
    calc ‖schrodinger (t • u) f - schrodinger (t₀ • u) f‖
        = ‖Lp.circleMul (schrodingerPhase (t • u)) (T t - T t₀) +
            (Lp.circleMul (schrodingerPhase (t • u)) (T t₀) -
              Lp.circleMul (schrodingerPhase (t₀ • u)) (T t₀))‖ := by
          rw [map_sub, sub_add_sub_cancel]
          rfl
      _ ≤ ‖T t - T t₀‖ + ‖Lp.circleMul (schrodingerPhase (t • u)) (T t₀) -
            Lp.circleMul (schrodingerPhase (t₀ • u)) (T t₀)‖ :=
          (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])

omit [Fintype ι] in
/-- An integrable function on an inner product space with zero Fourier transform vanishes almost
everywhere. -/
theorem ae_eq_zero_of_fourier_eq_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {h : V → ℂ} (hh : Integrable h)
    (h0 : ∀ w, 𝓕 h w = 0) : ∀ᵐ x, h x = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable fun g hg hsupp => ?_
  have hc : HasCompactSupport fun x => (g x : ℂ) := hsupp.comp_left Complex.ofReal_zero
  let ψ : 𝓢(V, ℂ) := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hψ : ∀ x, ψ x = (g x : ℂ) := fun x => rfl
  set φ : 𝓢(V, ℂ) := 𝓕⁻ ψ with hφ
  have h1 : ∀ x, ψ x = 𝓕 (⇑φ) x := fun x => by
    rw [← SchwartzMap.fourier_coe, hφ, FourierTransform.fourier_fourierInv_eq]
  calc ∫ x, g x • h x = ∫ x, 𝓕 (⇑φ) x • h x := by simp [← h1, hψ, Complex.real_smul]
    _ = ∫ x, φ x • 𝓕 h x := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
          Real.continuous_fourierChar continuous_inner φ.integrable hh
    _ = 0 := by simp [h0]

/-- An integrable function on `ℝ^ι` orthogonal to all characters vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_exp_dotProduct {h : (ι → ℝ) → ℂ} (hh : Integrable h)
    (h0 : ∀ a : ι → ℝ, ∫ x, Complex.exp ((a ⬝ᵥ x : ℝ) * Complex.I) * h x = 0) :
    ∀ᵐ x, h x = 0 := by
  have hmp := PiLp.volume_preserving_ofLp ι
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
  have hV := ae_eq_zero_of_fourier_eq_zero ((hmp.integrable_comp_emb hemb).2 hh) fun w => by
    rw [Real.fourier_eq', ← h0 (-(2 * Real.pi) • w.ofLp),
      ← hmp.integral_comp hemb]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [smul_eq_mul, Function.comp_apply]
    congr 3
    rw [smul_dotProduct, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      neg_mul]
  have hback := (PiLp.volume_preserving_toLp ι).quasiMeasurePreserving.ae hV
  simpa using hback

/-- Every nonzero vector of the Schrödinger system is cyclic. -/
theorem dense_span_schrodinger {f : Lp ℂ 2 (volume : Measure (ι → ℝ))} (hf : f ≠ 0) :
    Dense (Submodule.span ℂ (Set.range fun u => schrodinger u f) :
      Set (Lp ℂ 2 (volume : Measure (ι → ℝ)))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro g hg
  have hzero : ∀ s : ι → ℝ, ∀ᵐ x : ι → ℝ, g x * (starRingEnd ℂ) (f (x + s)) = 0 := by
    intro s
    have hmp := measurePreserving_add_right (volume : Measure (ι → ℝ)) s
    have hs : (fun x => g x * (starRingEnd ℂ) (f (x + s))) =ᵐ[volume]
        fun x => ⟪Lp.compMeasurePreserving (fun x => x + s) hmp f x, g x⟫_ℂ := by
      filter_upwards [Lp.coeFn_compMeasurePreserving f hmp] with x hx
      rw [hx]
      rfl
    refine ae_eq_zero_of_forall_integral_exp_dotProduct
      ((L2.integrable_inner (𝕜 := ℂ) (Lp.compMeasurePreserving (fun x => x + s) hmp f) g).congr
        hs.symm) fun a => ?_
    have horth : ⟪schrodinger (-a, s) f, g⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ g).1 hg _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [L2.inner_def] at horth
    have hfun : (fun x => ⟪(schrodinger (-a, s) f : (ι → ℝ) → ℂ) x, g x⟫_ℂ) =ᵐ[volume] fun x =>
        Complex.exp ((a ⬝ᵥ s / 2 : ℝ) * Complex.I) *
          (Complex.exp ((a ⬝ᵥ x : ℝ) * Complex.I) * (g x * (starRingEnd ℂ) (f (x + s)))) := by
      filter_upwards [coeFn_schrodinger (-a, s) f] with x hx
      simp only [hx, RCLike.inner_apply, _root_.map_mul]
      rw [← Complex.exp_conj]
      simp only [_root_.map_mul, Complex.conj_ofReal, Complex.conj_I, neg_dotProduct]
      rw [show ((-(a ⬝ᵥ x) + -(a ⬝ᵥ s) / 2 : ℝ) : ℂ) * -Complex.I =
        ((a ⬝ᵥ s / 2 : ℝ) : ℂ) * Complex.I + ((a ⬝ᵥ x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add]
      ring
    rw [integral_congr_ae hfun, integral_const_mul] at horth
    exact (mul_eq_zero.1 horth).resolve_left (Complex.exp_ne_zero _)
  have hgm := (Lp.stronglyMeasurable g).measurable
  have hfm := (Lp.stronglyMeasurable f).measurable
  have hprod : Measurable fun p : (ι → ℝ) × (ι → ℝ) =>
      g p.2 * (starRingEnd ℂ) (f (p.2 + p.1)) :=
    (hgm.comp measurable_snd).mul
      (continuous_star.measurable.comp (hfm.comp (measurable_snd.add measurable_fst)))
  have hswap := Measure.ae_ae_comm (μ := (volume : Measure (ι → ℝ)))
    (ν := (volume : Measure (ι → ℝ)))
    (p := fun s x => g x * (starRingEnd ℂ) (f (x + s)) = 0)
    (hprod (measurableSet_singleton 0))
  refine Lp.ext ?_
  filter_upwards [hswap.1 (.of_forall hzero), Lp.coeFn_zero ℂ 2 (volume : Measure (ι → ℝ))]
    with x hx h0
  rw [h0, Pi.zero_apply]
  by_contra hgx
  refine hf (Lp.ext ?_)
  have hfz : ∀ᵐ s : ι → ℝ, f (x + s) = 0 := hx.mono fun s hs => by simpa [hgx] using hs
  filter_upwards [(measurePreserving_add_left (volume : Measure (ι → ℝ))
    (-x)).quasiMeasurePreserving.ae hfz, Lp.coeFn_zero ℂ 2 (volume : Measure (ι → ℝ))] with s hs h0
  rw [h0, Pi.zero_apply]
  simpa using hs

/-- The Schrödinger system is irreducible. -/
theorem irreducible_schrodinger : Irreducible (schrodinger (ι := ι)) := by
  intro K hK hinv
  rw [or_iff_not_imp_left]
  intro hne
  obtain ⟨f, hfK, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine eq_top_iff.2 fun x _ => ?_
  have hsub : (Submodule.span ℂ (Set.range fun u => schrodinger u f) :
      Set (Lp ℂ 2 (volume : Measure (ι → ℝ)))) ⊆ (K : Set _) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun u => hinv u f hfK)
  exact hK.closure_subset_iff.2 hsub (dense_span_schrodinger hf x)

end WeylSystem
