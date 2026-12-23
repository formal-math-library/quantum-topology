/-
Functions with square integrable weak derivatives of every order are smooth.
-/
import Canon.Lemmas.Analysis.DiracSystem.Regularity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Smoothness of weak solutions

A smooth function with compact support is bounded by the integral of its mixed derivative along
a basis, one derivative in each direction.  So the mollifications of a function with enough weak
derivatives converge uniformly, and a function with weak derivatives of every order is almost
everywhere equal to a smooth one.  With the regularity of systems of Dirac type this makes their
weak solutions smooth.

## Main results

* `DiracSystem.exists_sup_le`: the bound by the mixed derivative.
* `DiracSystem.exists_contDiff_ae_eq`: smoothness from weak derivatives of every order.
* `DiracSystem.exists_contDiffOn_ae_eq`: weak solutions of homogeneous systems are smooth.
-/

open MeasureTheory Filter Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

noncomputable section

namespace DiracSystem

section DerivList

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type*}

/-- The derivatives along the vectors of a list, taken one after another. -/
def derivList (v : ι → E) : List ι → (E → F) → E → F
  | [], φ => φ
  | i :: L, φ => derivList v L fun x => fderiv ℝ φ x (v i)

/-- The derivatives along a list of a smooth function with compact support are such functions. -/
theorem contDiff_derivList (v : ι → E) (L : List ι) {φ : E → F} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) :
    ContDiff ℝ ∞ (derivList v L φ) ∧ HasCompactSupport (derivList v L φ) ∧
      tsupport (derivList v L φ) ⊆ tsupport φ := by
  induction L generalizing φ with
  | nil => exact ⟨hφ, hs, subset_rfl⟩
  | cons i L ih =>
    obtain ⟨h1, h2, h3⟩ := ih (contDiff_fderiv_apply hφ (v i)) (hs.fderiv_apply ℝ (v i))
    exact ⟨h1, h2, h3.trans (tsupport_fderiv_apply_subset ℝ (v i))⟩

/-- The derivatives along a list are additive. -/
theorem derivList_sub (v : ι → E) (L : List ι) {φ ψ : E → F} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) :
    derivList v L (fun x => φ x - ψ x) = fun x => derivList v L φ x - derivList v L ψ x := by
  induction L generalizing φ ψ with
  | nil => rfl
  | cons i L ih =>
    simp only [derivList, ← ih (contDiff_fderiv_apply hφ (v i)) (contDiff_fderiv_apply hψ (v i))]
    congr 1
    funext x
    rw [fderiv_fun_sub (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
    rfl

/-- The derivatives along a list after a linear change of variables. -/
theorem derivList_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E' →L[ℝ] E)
    (v : ι → E') (L : List ι) {φ : E → F} (hφ : ContDiff ℝ ∞ φ) :
    derivList v L (φ ∘ e) = derivList (e ∘ v) L φ ∘ e := by
  induction L generalizing φ with
  | nil => rfl
  | cons i L ih =>
    simp only [derivList]
    rw [show (fun x => fderiv ℝ (φ ∘ e) x (v i)) = (fun y => fderiv ℝ φ y (e (v i))) ∘ e by
      funext x
      rw [fderiv_comp x (hφ.differentiable (by simp) _) e.differentiableAt]
      simp, ih (contDiff_fderiv_apply hφ (e (v i)))]
    rfl

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A smooth function with compact support is bounded by the partial integral of its derivative
along distinct coordinates. -/
theorem enorm_le_lmarginal_derivList {L : List κ} (hL : L.Nodup) {φ : (κ → ℝ) → F}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (x : κ → ℝ) :
    ‖φ x‖ₑ ≤ (∫⋯∫⁻_L.toFinset, fun y => ‖derivList (fun i => Pi.single i (1 : ℝ)) L φ y‖ₑ
      ∂fun _ => volume) x := by
  induction L generalizing φ x with
  | nil => simp [derivList]
  | cons i L ih =>
    obtain ⟨hi, hL'⟩ := List.nodup_cons.1 hL
    have hψ := contDiff_fderiv_apply hφ (Pi.single i (1 : ℝ))
    rw [List.toFinset_cons, lmarginal_insert _
      (contDiff_derivList _ _ hφ hs).1.continuous.enorm.measurable (by simpa using hi)]
    refine le_trans ?_ (lintegral_mono fun t =>
      ih hL' hψ (hs.fderiv_apply ℝ _) (Function.update x i t))
    calc ‖φ x‖ₑ ≤ ∫⁻ t in Set.Iic (x i), ‖deriv (φ ∘ Function.update x i) t‖ₑ := by
          refine le_trans (by simp) (HasCompactSupport.enorm_le_lintegral_Ici_deriv ?_ ?_ _)
          · exact (hφ.of_le (by simp)).comp (by convert! contDiff_update 1 x i)
          · exact hs.comp_isClosedEmbedding (isClosedEmbedding_update x i)
      _ ≤ ∫⁻ t, ‖deriv (φ ∘ Function.update x i) t‖ₑ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := lintegral_congr fun t => by
          rw [fderiv_comp_deriv _ (hφ.differentiable (by simp)).differentiableAt
            (hasDerivAt_update x i t).differentiableAt, deriv_update]

end DerivList

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] {K : Set E}

omit [FiniteDimensional ℝ F] in
variable (μ) in
/-- A smooth function supported in a fixed compact set is bounded by the square mean of its
derivative along all vectors of a basis. -/
theorem exists_sup_le (b : Module.Basis ι ℝ E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : E → F, ContDiff ℝ ∞ φ → tsupport φ ⊆ K → ∀ x,
      ‖φ x‖ ≤ C * Real.sqrt (∫ y, ‖derivList b Finset.univ.toList φ y‖ ^ 2 ∂μ) := by
  classical
  set e := b.equivFunL.symm with he
  have : (Measure.map e (volume : Measure (ι → ℝ))).IsAddHaarMeasure :=
    e.isAddHaarMeasure_map _
  set c := (Measure.map e (volume : Measure (ι → ℝ))).addHaarScalarFactor μ
  have hμ : Measure.map e (volume : Measure (ι → ℝ)) = c • μ :=
    Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨c * Real.sqrt (μ.real K), by positivity, fun φ hφ hsub x => ?_⟩
  have hs : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) hsub
  obtain ⟨hD, hDs, hDsub⟩ := contDiff_derivList (b : ι → E) Finset.univ.toList hφ hs
  set D := derivList b Finset.univ.toList φ
  have h1 := enorm_le_lmarginal_derivList (L := (Finset.univ : Finset ι).toList)
    (Finset.nodup_toList _) (φ := φ ∘ e) (hφ.comp e.contDiff)
    (hs.comp_homeomorph e.toHomeomorph) (e.symm x)
  have hbe : (fun i => (e : (ι → ℝ) →L[ℝ] E) (Pi.single i 1)) = b := funext fun i => by
    rw [he]
    show b.equivFun.symm (Pi.single i 1) = b i
    simp
  rw [Function.comp_apply, e.apply_symm_apply, Finset.toList_toFinset, lmarginal_univ,
    show φ ∘ e = φ ∘ (e : (ι → ℝ) →L[ℝ] E) from rfl, derivList_comp _ _ _ hφ,
    show (e : (ι → ℝ) →L[ℝ] E) ∘ (fun i => Pi.single i (1 : ℝ)) = b from hbe,
    ← volume_pi] at h1
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
  rw [← lintegral_map hD.continuous.enorm.measurable e.continuous.measurable, hμ,
    lintegral_smul_measure] at h1
  have hi : Integrable D μ := hD.continuous.integrable_of_hasCompactSupport hDs
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi, ← ofReal_norm, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ c.coe_nonneg)
  have hD0 : ∀ y ∉ K, D y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hsub (hDsub h))
  have e1 : ∀ y, K.indicator (fun _ => (1 : ℝ)) y * ‖D y‖ = ‖D y‖ := fun y => by
    by_cases hy : y ∈ K <;> simp [hy, hD0]
  have e2 : ∀ y, K.indicator (fun _ => (1 : ℝ)) y * ‖D y‖ ^ 2 = ‖D y‖ ^ 2 := fun y => by
    by_cases hy : y ∈ K <;> simp [hy, hD0]
  have hD2 : MemLp D 2 μ := hD.continuous.memLp_of_hasCompactSupport hDs
  have key := sq_integral_mul_le (ν := μ) (h := K.indicator fun _ => (1 : ℝ))
    (fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y)
    ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet)
    (f := fun y => ‖D y‖) (by simpa only [e1] using hi.norm)
    (by simpa only [e2] using hD2.norm.integrable_sq)
  simp only [e1, e2, integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_one] at key
  rw [← Real.sqrt_mul measureReal_nonneg]
  exact (Real.le_sqrt (integral_nonneg fun _ => norm_nonneg _) (by positivity)).2 key

variable {v : ι → E}

omit [Fintype ι] in
/-- The derivative of a mollification is the mollification of the weak derivative. -/
theorem HasWeakDeriv.fderiv_mollify {w g : E → F} {u : E} (h : HasWeakDeriv μ w u g)
    (hw : MemLp w 2 μ) (hg : MemLp g 2 μ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (mollify μ ε w) x u = mollify μ ε g x := by
  set ρ : E → ℝ := mollifier μ ε with hρ_def
  have hρ : ContDiff ℝ ∞ ρ := contDiff_mollifier ε
  refine ext_inner_left ℝ fun e => ?_
  have hφ : ContDiff ℝ ∞ fun y => ρ (x - y) • e :=
    (hρ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hφs : HasCompactSupport fun y => ρ (x - y) • e := by
    refine HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => ?_
    rw [hρ_def, mollifier_eq_zero hε, zero_smul]
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hy
    exact (not_le.1 hy).le
  have hd : ∀ y, fderiv ℝ (fun y => ρ (x - y) • e) y u = (-(fderiv ℝ ρ (x - y) u)) • e :=
    fun y => by
    have h1 := (((hρ.differentiable (by simp) (x - y)).hasFDerivAt).comp y
      ((hasFDerivAt_id y).const_sub x)).smul_const e
    rw [HasFDerivAt.fderiv (by simpa [Function.comp_def] using h1)]
    simp
  have h0 := h _ hφ hφs
  simp only [hd, inner_smul_left, conj_trivial, neg_mul, integral_neg, neg_inj] at h0
  have J1 : Integrable (fun t => fderiv ℝ (mollifier μ ε) t u • w (x - t)) μ :=
    ((hasCompactSupport_mollifier hε).fderiv_apply ℝ u).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_fderiv_apply hρ u).continuous
      (hw.locallyIntegrable one_le_two) x
  have J2 : Integrable (fun t => mollifier μ ε t • g (x - t)) μ :=
    (hasCompactSupport_mollifier hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hρ.continuous (hg.locallyIntegrable one_le_two) x
  rw [fderiv_mollify_apply hε (hw.locallyIntegrable one_le_two), mollify_apply,
    ← integral_inner J1 e, ← integral_inner J2 e, ← integral_sub_left_eq_self _ μ x]
  conv_rhs => rw [← integral_sub_left_eq_self _ μ x]
  simpa [inner_smul_right, sub_sub_cancel] using h0

omit [Fintype ι] in
/-- A weak derivative is unique up to null sets. -/
theorem HasWeakDeriv.ae_eq {w g g' : E → F} {u : E} (h : HasWeakDeriv μ w u g)
    (h' : HasWeakDeriv μ w u g') (hw : MemLp w 2 μ) (hg : MemLp g 2 μ) (hg' : MemLp g' 2 μ) :
    g =ᵐ[μ] g' := by
  have hd : MemLp (fun x => g x - g' x) 2 μ := hg.sub hg'
  have h0 : ∫ x, ‖g x - g' x‖ ^ 2 ∂μ ≤ 0 := by
    have lim : Tendsto (fun ε : ℝ => 2 * ∫ x, ‖mollify μ ε g x - g x‖ ^ 2 ∂μ +
        2 * ∫ x, ‖mollify μ ε g' x - g' x‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_integral_norm_sq_mollify_sub hg).const_mul 2).add
        ((tendsto_integral_norm_sq_mollify_sub hg').const_mul 2)
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have i1 := ((memLp_mollify hε hg).1.sub hg).norm.integrable_sq.const_mul 2
    have i2 := ((memLp_mollify hε hg').1.sub hg').norm.integrable_sq.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul]
    refine le_trans (integral_mono hd.norm.integrable_sq (i1.add i2) fun x => ?_)
      (integral_add i1 i2).le
    have t := norm_sub_le (mollify μ ε g' x - g' x) (mollify μ ε g x - g x)
    rw [show mollify μ ε g' x - g' x - (mollify μ ε g x - g x) = g x - g' x by
      rw [← h.fderiv_mollify hw hg hε x, ← h'.fderiv_mollify hw hg' hε x]; abel] at t
    simp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [norm_nonneg (g x - g' x),
      sq_nonneg (‖mollify μ ε g' x - g' x‖ - ‖mollify μ ε g x - g x‖)]
  have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hd.norm.integrable_sq).1
    (le_antisymm h0 (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [this] with x hx
  simpa [sub_eq_zero] using hx

omit [Fintype ι] in
/-- The classes do not change on null sets, and the set may be any closed one outside which the
function vanishes. -/
theorem MemSobolevOn.congr {K' : Set E} (hK' : IsClosed K') {k : ℕ} {w w' : E → F}
    (h : MemSobolevOn μ v K k w) (he : w =ᵐ[μ] w') (h0 : ∀ x ∉ K', w' x = 0) :
    MemSobolevOn μ v K' k w' := by
  induction k generalizing w w' with
  | zero => exact ⟨h.1.ae_eq he, h0⟩
  | succ k ih =>
    refine ⟨⟨h.1.1.ae_eq he, h0⟩, fun i => ?_⟩
    obtain ⟨g, hg, hgk⟩ := h.2 i
    have hg' : HasWeakDeriv μ w' (v i) g := fun ψ hψ hs => by
      rw [← hg ψ hψ hs]
      exact integral_congr_ae (he.mono fun x hx => by simp [hx])
    have hae : g =ᵐ[μ] K'.indicator g := by
      filter_upwards [hg'.ae_eq_zero hK' hgk.memLp_and_eq_zero.1 h0] with x hx
      by_cases hxK : x ∈ K' <;> simp [hxK, hx]
    exact ⟨_, hg'.congr hae, ih hgk hae fun x hx => Set.indicator_of_notMem hx _⟩

omit [Fintype ι] in
/-- The derivatives of the mollifications along a list are mollifications of a square integrable
function. -/
theorem MemSobolevOn.exists_derivList_mollify {L : List ι} {k : ℕ} (hL : L.length ≤ k)
    {w : E → F} (h : MemSobolevOn μ v K k w) :
    ∃ g : E → F, MemLp g 2 μ ∧
      ∀ ε : ℝ, 0 < ε → derivList v L (mollify μ ε w) = mollify μ ε g := by
  induction L generalizing k w with
  | nil => exact ⟨w, h.memLp_and_eq_zero.1, fun ε _ => rfl⟩
  | cons i L ih =>
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 :=
      ⟨k - 1, by simp only [List.length_cons] at hL; omega⟩
    obtain ⟨g, hg, hgk⟩ := h.2 i
    obtain ⟨g', hg', hL'⟩ := ih (by simp only [List.length_cons] at hL; omega) hgk
    refine ⟨g', hg', fun ε hε => ?_⟩
    rw [derivList, ← hL' ε hε]
    congr 1
    exact funext fun x => hg.fderiv_mollify h.1.1 hgk.memLp_and_eq_zero.1 hε x

/-- The mollifications of a function with as many weak derivatives as there are dimensions
converge uniformly to a continuous function that is almost everywhere equal to it. -/
theorem exists_tendstoUniformly_mollify (b : Module.Basis ι ℝ E) (hK : IsCompact K) {w : E → F}
    (h : MemSobolevOn μ b K (Fintype.card ι) w) :
    ∃ u : E → F, Continuous u ∧ u =ᵐ[μ] w ∧
      TendstoUniformly (fun (n : ℕ) x => mollify μ (1 / (n + 1)) w x) u atTop := by
  obtain ⟨hw, hw0⟩ := h.memLp_and_eq_zero
  obtain ⟨g, hg, hgL⟩ := h.exists_derivList_mollify (L := Finset.univ.toList) (by simp)
  set K₁ := cthickening 1 K
  obtain ⟨C, hC, hsup⟩ := exists_sup_le (F := F) μ b (hK.cthickening (r := 1))
  set ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    simp only [ε]; rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have hεt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hε⟩
  set φ : ℕ → E → F := fun n x => mollify μ (ε n) w x
  have hφ : ∀ n, ContDiff ℝ ∞ (φ n) := fun n =>
    contDiff_mollify (hε n) (hw.locallyIntegrable one_le_two)
  have hφ0 : ∀ n, ∀ x ∉ K₁, φ n x = 0 := fun n x hx => mollify_eq_zero (hε n) fun y hy =>
    hw0 y fun hyK => hx (mem_cthickening_of_dist_le x y 1 K hyK
      (by rw [dist_eq_norm]; exact hy.le.trans (hε1 n)))
  set δ : ℕ → ℝ := fun n => ∫ x, ‖mollify μ (ε n) g x - g x‖ ^ 2 ∂μ
  have hδ : Tendsto δ atTop (𝓝 0) := (tendsto_integral_norm_sq_mollify_sub hg).comp hεt
  have hcau : UniformCauchySeqOn φ atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ ((η / (C + 1)) ^ 2 / 5) (by positivity)
    refine ⟨N, fun m hm n hn x _ => ?_⟩
    rw [dist_eq_norm]
    have hsub : tsupport (fun y => φ m y - φ n y) ⊆ K₁ :=
      closure_minimal (fun y hy => by
        by_contra hy1
        exact hy (by simp [hφ0 m y hy1, hφ0 n y hy1])) isClosed_cthickening
    refine (hsup _ ((hφ m).sub (hφ n)) hsub x).trans_lt ?_
    have i1 := ((memLp_mollify (hε m) hg).1.sub hg).norm.integrable_sq.const_mul 2
    have i2 := ((memLp_mollify (hε n) hg).1.sub hg).norm.integrable_sq.const_mul 2
    have hle : ∫ y, ‖derivList (b : ι → E) Finset.univ.toList (fun y => φ m y - φ n y) y‖ ^ 2 ∂μ
        ≤ 2 * δ m + 2 * δ n := by
      rw [derivList_sub _ _ (hφ m) (hφ n)]
      simp only [φ, hgL _ (hε m), hgL _ (hε n), δ, ← integral_const_mul]
      refine le_trans (integral_mono
        (((memLp_mollify (hε m) hg).1.sub (memLp_mollify (hε n) hg).1).norm.integrable_sq)
        (i1.add i2) fun y => ?_) (integral_add i1 i2).le
      have t := norm_sub_le (mollify μ (ε m) g y - g y) (mollify μ (ε n) g y - g y)
      rw [sub_sub_sub_cancel_right] at t
      simp only [Pi.add_apply, Pi.sub_apply]
      nlinarith [norm_nonneg (mollify μ (ε m) g y - mollify μ (ε n) g y),
        sq_nonneg (‖mollify μ (ε m) g y - g y‖ - ‖mollify μ (ε n) g y - g y‖)]
    have hm' := hN m hm
    have hn' := hN n hn
    rw [Real.dist_eq, sub_zero] at hm' hn'
    calc _ ≤ C * Real.sqrt ((η / (C + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle.trans
            (by nlinarith [le_abs_self (δ m), le_abs_self (δ n), sq_nonneg (η / (C + 1))]))) hC
      _ < η := by
          rw [Real.sqrt_sq (by positivity), mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hex : ∀ x, ∃ y, Tendsto (fun n => φ n x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (hcau.cauchySeq (Set.mem_univ x))
  choose u hu using hex
  have hunif : TendstoUniformly φ u atTop :=
    tendstoUniformlyOn_univ.1 (hcau.tendstoUniformlyOn_of_tendsto fun x _ => hu x)
  refine ⟨u, hunif.continuous (Frequently.of_forall fun n => (hφ n).continuous), ?_, hunif⟩
  have hu0 : ∀ x ∉ K₁, u x = 0 := fun x hx =>
    tendsto_nhds_unique (hu x) (by simp [hφ0 _ x hx])
  have hcont : Continuous u := hunif.continuous (Frequently.of_forall fun n => (hφ n).continuous)
  have huc : HasCompactSupport u := HasCompactSupport.intro (hK.cthickening (r := 1)) hu0
  have hd : MemLp (fun x => u x - w x) 2 μ := (hcont.memLp_of_hasCompactSupport huc).sub hw
  have h0 : ∫ x, ‖u x - w x‖ ^ 2 ∂μ ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set r : ℝ := Real.sqrt (η / (4 * (μ.real K₁ + 1))) with hr_def
    have hpos : 0 < μ.real K₁ + 1 := by positivity
    have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
    obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformly_iff.1 hunif r hr).and
      ((((tendsto_integral_norm_sq_mollify_sub hw).comp hεt).eventually_lt_const
        (show (0 : ℝ) < η / 4 by positivity)))).exists
    have i1 : Integrable (fun x => 2 * K₁.indicator (fun _ => r ^ 2) x) μ :=
      ((integrableOn_const (hs := (hK.cthickening (r := 1)).measure_lt_top.ne)).integrable_indicator
        (hK.cthickening (r := 1)).measurableSet).const_mul 2
    have i2 := ((memLp_mollify (hε n) hw).1.sub hw).norm.integrable_sq.const_mul 2
    have key := integral_mono hd.norm.integrable_sq (i1.add i2) fun x => by
      simp only [Pi.add_apply, Pi.sub_apply]
      have t := norm_add_le (u x - φ n x) (φ n x - w x)
      rw [sub_add_sub_cancel] at t
      have h1 : ‖u x - φ n x‖ ^ 2 ≤ K₁.indicator (fun _ => r ^ 2) x := by
        by_cases hx : x ∈ K₁
        · rw [Set.indicator_of_mem hx, ← dist_eq_norm]
          exact pow_le_pow_left₀ dist_nonneg (hn1 x).le 2
        · simp [hx, hu0 x hx, hφ0 n x hx]
      nlinarith [norm_nonneg (u x - w x), sq_nonneg (‖u x - φ n x‖ - ‖φ n x - w x‖)]
    simp only [Pi.add_apply, Pi.sub_apply] at key
    rw [integral_add i1 (by simpa using i2), integral_const_mul, integral_const_mul,
      integral_indicator_const _ (hK.cthickening (r := 1)).measurableSet, smul_eq_mul] at key
    have hr2 : μ.real K₁ * r ^ 2 ≤ η / 4 := by
      rw [hr_def, Real.sq_sqrt (by positivity)]
      calc μ.real K₁ * (η / (4 * (μ.real K₁ + 1)))
          ≤ (μ.real K₁ + 1) * (η / (4 * (μ.real K₁ + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 4 := by field_simp
    simp only [Function.comp_apply] at hn2
    linarith
  have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hd.norm.integrable_sq).1
    (le_antisymm h0 (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [this] with x hx
  simpa [sub_eq_zero] using hx

/-- A function with square integrable weak derivatives of every order is almost everywhere equal
to a smooth function. -/
theorem exists_contDiff_ae_eq (b : Module.Basis ι ℝ E) (hK : IsCompact K) {w : E → F}
    (h : ∀ k, MemSobolevOn μ b K k w) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧ u =ᵐ[μ] w := by
  suffices hm : ∀ m : ℕ, ∀ w : E → F, (∀ k, MemSobolevOn μ b K k w) →
      ∃ u : E → F, ContDiff ℝ m u ∧ u =ᵐ[μ] w by
    obtain ⟨u, hu, hue⟩ := hm 0 w h
    refine ⟨u, contDiff_infty.2 fun m => ?_, hue⟩
    obtain ⟨u', hu', hue'⟩ := hm m w h
    rwa [Measure.eq_of_ae_eq (hue.trans hue'.symm) hu.continuous hu'.continuous]
  intro m
  induction m with
  | zero =>
    intro w h
    obtain ⟨u, hu, hue, -⟩ := exists_tendstoUniformly_mollify b hK (h _)
    exact ⟨u, contDiff_zero.2 hu, hue⟩
  | succ m ih =>
    intro w h
    obtain ⟨hw, hw0⟩ := (h 0).memLp_and_eq_zero
    choose g hg hg1 using (h 1).2
    have hgk : ∀ i k, MemSobolevOn μ b K k (g i) := fun i k => by
      obtain ⟨g', hg', hgk'⟩ := (h (k + 1)).2 i
      exact hgk'.congr hK.isClosed (hg'.ae_eq (hg i) hw hgk'.memLp_and_eq_zero.1 (hg1 i).1)
        (hg1 i).2
    choose ui hui huie using fun i => ih (g i) (hgk i)
    obtain ⟨u, -, hue, hut⟩ := exists_tendstoUniformly_mollify b hK (h _)
    refine ⟨u, ?_, hue⟩
    have hlim : ∀ i, TendstoUniformly (fun (n : ℕ) x => mollify μ (1 / (n + 1)) (g i) x) (ui i)
        atTop := fun i => by
      obtain ⟨u', hu', hue', hut'⟩ := exists_tendstoUniformly_mollify b hK (hgk i _)
      rwa [Measure.eq_of_ae_eq ((huie i).trans hue'.symm) (hui i).continuous hu']
    set P : ι → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
    set U' : E → E →L[ℝ] F := fun x => ∑ i, (P i).smulRight (ui i x)
    have hn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
    have hfd : ∀ (n : ℕ) (x : E), fderiv ℝ (mollify μ (1 / (n + 1)) w) x =
        ∑ i, (P i).smulRight (mollify μ (1 / (n + 1)) (g i) x) := fun n x => by
      refine ContinuousLinearMap.ext fun y => ?_
      conv_lhs => rw [← b.sum_repr y, map_sum]
      simp only [map_smul, (hg _).fderiv_mollify hw (hg1 _).1 (hn n) x]
      simp [P]
    have hU' : TendstoUniformly (fun (n : ℕ) x => fderiv ℝ (mollify μ (1 / (n + 1)) w) x) U'
        atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro η hη
      set C : ℝ := ∑ i, ‖P i‖
      have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => norm_nonneg _
      have := eventually_all.2 fun i =>
        Metric.tendstoUniformly_iff.1 (hlim i) (η / (C + 1)) (by positivity)
      filter_upwards [this] with n hn' x
      rw [dist_eq_norm, hfd, ← Finset.sum_sub_distrib]
      calc ‖∑ i, ((P i).smulRight (ui i x) -
            (P i).smulRight (mollify μ (1 / (n + 1)) (g i) x))‖
          ≤ ∑ i, ‖P i‖ * (η / (C + 1)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [show (P i).smulRight (ui i x) -
                (P i).smulRight (mollify μ (1 / (n + 1)) (g i) x) =
                (P i).smulRight (ui i x - mollify μ (1 / (n + 1)) (g i) x) from
              ContinuousLinearMap.ext fun y => by simp [smul_sub],
              ContinuousLinearMap.norm_smulRight_apply, ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (hn' i x).le (norm_nonneg _)
        _ < η := by
            rw [← Finset.sum_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨U', ContDiff.sum fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ E F (P i)).contDiff.comp (hui i), fun x => ?_⟩
    exact hasFDerivAt_of_tendstoUniformly hU' (fun n y =>
      ((contDiff_mollify (hn n) (hw.locallyIntegrable one_le_two)).differentiable (by simp)
        y).hasFDerivAt) (fun y => hut.tendsto_at y) x

variable {a : ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}

/-- A square integrable weak solution of a homogeneous system of Dirac type on an open set is
almost everywhere equal there to a smooth function. -/
theorem exists_contDiffOn_ae_eq (v : Module.Basis ι ℝ E) {U : Set E} (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hsym : ∀ i j, ∀ x ∈ U, ∀ p q : F,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * G i j x * ⟪p, q⟫)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {b : E → F →L[ℝ] F} (hb : ContDiffOn ℝ ∞ b U) {w : E → F} (hw : MemLp w 2 μ)
    (h : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∑ i, ∫ x, ⟪fderiv ℝ ψ x (v i), a i x (w x)⟫ ∂μ) + ∫ x, ⟪ψ x, b x (w x)⟫ ∂μ = 0) :
    ∃ u : E → F, ContDiffOn ℝ ∞ u U ∧ u =ᵐ[μ.restrict U] w := by
  classical
  have hloc : ∀ x : U, ∃ V : Set E, IsOpen V ∧ x.1 ∈ V ∧ V ⊆ U ∧
      ∃ u : E → F, ContDiff ℝ ∞ u ∧ ∀ᵐ y ∂μ, y ∈ V → u y = w y := by
    rintro ⟨x, hx⟩
    obtain ⟨χ, hχ, hχs, hχU, -, W, hW, hxW, hone⟩ :=
      exists_cutoff isCompact_singleton hU (Set.singleton_subset_iff.2 hx)
    have hall : ∀ k, MemSobolevOn μ v (tsupport χ) k fun y => χ y • w y := fun k => by
      obtain ⟨K, -, -, -, hk⟩ :=
        exists_memSobolevOn_cutoff hU ha hsym hG hpos hb hw h k χ hχ hχs hχU
      exact hk.congr (isClosed_tsupport χ) EventuallyEq.rfl fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]
    obtain ⟨u, hu, hue⟩ := exists_contDiff_ae_eq v hχs hall
    refine ⟨W ∩ U, hW.inter hU, ⟨hxW rfl, hx⟩, Set.inter_subset_right, u, hu, ?_⟩
    filter_upwards [hue] with y hy hyV
    rw [hy, hone y hyV.1, one_smul]
  choose V hV hxV hVU ul hul hule using hloc
  refine ⟨fun y => if hy : y ∈ U then ul ⟨y, hy⟩ y else 0, fun y hy => ?_, ?_⟩
  · refine ((hul ⟨y, hy⟩).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(hV ⟨y, hy⟩).mem_nhds (hxV ⟨y, hy⟩)] with z hz
    rw [dif_pos (hVU _ hz)]
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ ((hV ⟨z, hVU _ hz⟩).inter (hV ⟨y, hy⟩))
      (hul _).continuous.continuousOn (hul _).continuous.continuousOn
      ⟨hxV ⟨z, hVU _ hz⟩, hz⟩
    refine (ae_restrict_iff' ((hV _).inter (hV _)).measurableSet).2 ?_
    filter_upwards [hule ⟨z, hVU _ hz⟩, hule ⟨y, hy⟩] with t h1 h2 ht
    rw [h1 ht.1, h2 ht.2]
  · refine (ae_restrict_iff' hU.measurableSet).2 (ae_iff.2 (measure_null_of_locally_null _ ?_))
    intro y hy
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hy
    refine ⟨_, inter_mem_nhdsWithin _ ((hV ⟨y, hy.1⟩).mem_nhds (hxV ⟨y, hy.1⟩)), ?_⟩
    have hV' : ∀ z ∈ V ⟨y, hy.1⟩, ∀ hz : z ∈ U, ul ⟨z, hz⟩ z = ul ⟨y, hy.1⟩ z := fun z hzV hz => by
      refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ ((hV ⟨z, hz⟩).inter (hV ⟨y, hy.1⟩))
        (hul _).continuous.continuousOn (hul _).continuous.continuousOn ⟨hxV ⟨z, hz⟩, hzV⟩
      refine (ae_restrict_iff' ((hV _).inter (hV _)).measurableSet).2 ?_
      filter_upwards [hule ⟨z, hz⟩, hule ⟨y, hy.1⟩] with t h1 h2 ht
      rw [h1 ht.1, h2 ht.2]
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (hule ⟨y, hy.1⟩))
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Classical.not_imp] at hz ⊢
    refine ⟨hz.2, fun he => hz.1.2 ?_⟩
    rw [dif_pos hz.1.1, hV' z hz.2 hz.1.1, he]

end DiracSystem
