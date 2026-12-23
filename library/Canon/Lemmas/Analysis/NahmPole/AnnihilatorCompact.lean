/-
Regularity and compactness for families of fields orthogonal to the range of a system.
-/
import Canon.Lemmas.Analysis.DiracSystem.FormalAdjoint
import Canon.Lemmas.Analysis.DiracSystem.LocalSolution
import Canon.Lemmas.Analysis.NahmPole.Rellich

/-!
# Fields orthogonal to the range of a system

A locally square integrable field orthogonal to the images of the test functions of a system of
Dirac type solves the system of the transposes weakly, so it is smooth.  When a Banach space maps
boundedly to square integrable fields of class `C¹` on an open set, the derivatives of their
cut-off multiples depend boundedly on the point by the closed graph theorem, so by Rellich the
cut-off multiples form compact operators, also up to `t = 0` after multiplication by `t`.  No
estimate on the derivatives is needed.

## Main results

* `NahmPole.exists_contDiffOn_ae_eq_of_orthogonal`: smoothness.
* `NahmPole.exists_clm_hasWeakDeriv`: bounded dependence of weak derivatives.
* `NahmPole.exists_isCompactOperator_smul_pole`: compactness up to `t = 0`.
-/

open MeasureTheory Filter Topology Set
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A continuous field vanishing outside a compact set pairs integrably with a field that is
square integrable on that set. -/
theorem integrable_inner_of_memLp {L : Set E} (hL : IsCompact L) {q k : E → F}
    (hq : ContinuousOn q L) (hq0 : ∀ x ∉ L, q x = 0) (hk : MemLp k 2 (μ.restrict L)) :
    Integrable (fun x => ⟪q x, k x⟫) μ := by
  have : IsFiniteMeasure (μ.restrict L) := ⟨by simpa using hL.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hq
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := L) ?_ fun x hx => by
    simp [hq0 x hx]
  refine ((hk.integrable one_le_two).norm.const_mul B).mono'
    ((hq.aestronglyMeasurable hL.measurableSet).inner hk.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hL.measurableSet).2 (ae_of_all _ fun x hx => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))

/-- **Smoothness.**  A field on an open set that is square integrable on compact subsets and
orthogonal to the images of the test functions under a system of Dirac type is almost everywhere
equal there to a smooth one. -/
theorem exists_contDiffOn_ae_eq_of_orthogonal (v : Module.Basis ι ℝ E) {U : Set E}
    (hU : IsOpen U) {a : ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hsym : ∀ i j, ∀ x ∈ U, ∀ p q : F,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * G i j x * ⟪p, q⟫)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {b : E → F →L[ℝ] F} (hb : ContDiffOn ℝ ∞ b U) {k : E → F}
    (hk : ∀ K ⊆ U, IsCompact K → MemLp k 2 (μ.restrict K))
    (h : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x, ⟪(∑ i, a i x (fderiv ℝ ψ x (v i))) + b x (ψ x), k x⟫ ∂μ = 0) :
    ∃ u : E → F, ContDiffOn ℝ ∞ u U ∧ u =ᵐ[μ.restrict U] k := by
  have := FiniteDimensional.complete ℝ F
  refine DiracSystem.exists_contDiffOn_ae_eq_of_compact v hU
    (a := fun i x => adjoint (a i x)) (b := fun x => adjoint (b x))
    (fun i => DiracSystem.contDiff_adjoint.comp_contDiffOn (ha i))
    (fun i j x hx p q => DiracSystem.inner_adjoint_add_inner_adjoint rfl
      (A := fun i => a i x) (g := fun i j => G i j x) (fun i j => hsym i j x hx) i j p q)
    hG hpos (DiracSystem.contDiff_adjoint.comp_contDiffOn hb) hk fun ψ hψ hψs hψU => ?_
  have hint : ∀ {B : E → F →L[ℝ] F} {p : E → F}, ContinuousOn B U → Continuous p →
      (∀ x ∉ tsupport ψ, p x = 0) → Integrable (fun x => ⟪B x (p x), k x⟫) μ :=
    fun hB hp h0 => integrable_inner_of_memLp hψs.isCompact
      ((hB.mono hψU).clm_apply hp.continuousOn) (fun x hx => by simp [h0 x hx])
      (hk _ hψU hψs.isCompact)
  have h1 : ∀ i, Integrable (fun x => ⟪a i x (fderiv ℝ ψ x (v i)), k x⟫) μ := fun i =>
    hint (ha i).continuousOn ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
  have h2 : Integrable (fun x => ⟪b x (ψ x), k x⟫) μ :=
    hint hb.continuousOn hψ.continuous fun x hx => image_eq_zero_of_notMem_tsupport hx
  simp only [adjoint_inner_right]
  rw [← h ψ hψ hψs hψU, ← integral_finsetSum _ fun i _ => h1 i,
    ← integral_add (integrable_finsetSum _ fun i _ => h1 i) h2]
  simp only [inner_add_left, sum_inner]

/-- A `C¹` function with compact support has its derivative as weak derivative. -/
theorem hasWeakDeriv_fderiv {u : E → F} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (w : E) : DiracSystem.HasWeakDeriv μ u w fun x => fderiv ℝ u x w := by
  intro ψ hψ hψs
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hd : ∀ x, fderiv ℝ (fun y => ⟪ψ y, u y⟫) x w =
      ⟪ψ x, fderiv ℝ u x w⟫ + ⟪fderiv ℝ ψ x w, u x⟫ := fun x => by
    simpa using fderiv_inner_apply ℝ (hψ1.differentiable one_ne_zero x)
      (hu.differentiable one_ne_zero x) w
  have hz := DiracSystem.integral_fderiv_apply_eq_zero (μ := μ) (hψ1.inner ℝ hu)
    (hψs.mono fun x hx => by contrapose! hx; simp [Function.notMem_support.1 hx]) w
  have i1 : Integrable (fun x => ⟪ψ x, fderiv ℝ u x w⟫) μ :=
    integrable_inner_of_memLp hψs.isCompact hψ.continuous.continuousOn
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      ((((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hs.fderiv_apply ℝ w)).restrict _)
  have i2 : Integrable (fun x => ⟪fderiv ℝ ψ x w, u x⟫) μ :=
    integrable_inner_of_memLp hψs.isCompact
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx])
      ((hu.continuous.memLp_of_hasCompactSupport hs).restrict _)
  simp only [hd, integral_add i1 i2] at hz
  linarith

/-- **Bounded dependence of weak derivatives.**  When every value of a bounded map into square
integrable classes on a Banach space has a square integrable weak derivative along a vector, this
derivative is a bounded map, by the closed graph theorem. -/
theorem exists_clm_hasWeakDeriv [CompleteSpace X] (Φ : X →L[ℝ] Lp F 2 μ) (w : E)
    (h : ∀ x, ∃ g : E → F, MemLp g 2 μ ∧ DiracSystem.HasWeakDeriv μ (Φ x) w g) :
    ∃ D : X →L[ℝ] Lp F 2 μ, ∀ x, DiracSystem.HasWeakDeriv μ (Φ x) w (D x) := by
  have hL : ∀ x, ∃ g : Lp F 2 μ, DiracSystem.HasWeakDeriv μ (Φ x) w g := fun x => by
    obtain ⟨g, hg, hgd⟩ := h x
    exact ⟨hg.toLp g, hgd.congr hg.coeFn_toLp.symm⟩
  choose g hg using hL
  have hpair : ∀ {ψ : E → F}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ v : Lp F 2 μ,
      Integrable (fun x => ⟪ψ x, v x⟫) μ := fun hψ hψs v =>
    DiracSystem.integrable_inner_test hψ.continuous hψs (Lp.memLp v)
  -- pairing with a test function is continuous on the classes
  have hcont : ∀ {ψ : E → F}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Continuous fun v : Lp F 2 μ => ∫ x, ⟪ψ x, v x⟫ ∂μ := fun {ψ} hψ hψs => by
    have hm : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hψs
    refine (continuous_const.inner continuous_id :
      Continuous fun v : Lp F 2 μ => ⟪hm.toLp ψ, v⟫).congr fun v => ?_
    rw [L2.inner_def]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx => by simp only [hx])
  have hu : ∀ {x : X} {g' : Lp F 2 μ}, DiracSystem.HasWeakDeriv μ (Φ x) w g' → g' = g x :=
    fun {x g'} hg' => Lp.ext (hg'.ae_eq (hg x) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _))
  let D : X →ₗ[ℝ] Lp F 2 μ :=
    { toFun := g
      map_add' := fun x y => (hu fun ψ hψ hψs => by
        have hψ' := DiracSystem.contDiff_fderiv_apply hψ w
        have hψs' := hψs.fderiv_apply ℝ w
        have e : ∀ {p : E → F}, ContDiff ℝ ∞ p → HasCompactSupport p → ∀ v v' : Lp F 2 μ,
            ∫ z, ⟪p z, (v + v') z⟫ ∂μ = ∫ z, ⟪p z, v z⟫ ∂μ + ∫ z, ⟪p z, v' z⟫ ∂μ :=
          fun {p} hp hps v v' => by
            rw [← integral_add (hpair hp hps v) (hpair hp hps v')]
            exact integral_congr_ae ((Lp.coeFn_add v v').mono fun z hz => by
              simp only [hz, Pi.add_apply, inner_add_right])
        rw [map_add, e hψ' hψs', e hψ hψs, hg x ψ hψ hψs, hg y ψ hψ hψs]
        ring).symm
      map_smul' := fun r x => (hu fun ψ hψ hψs => by
        have e : ∀ (p : E → F) (v : Lp F 2 μ),
            ∫ z, ⟪p z, (r • v) z⟫ ∂μ = r * ∫ z, ⟪p z, v z⟫ ∂μ := fun p v => by
          rw [← integral_const_mul]
          exact integral_congr_ae ((Lp.coeFn_smul r v).mono fun z hz => by
            simp [hz, real_inner_smul_right])
        rw [map_smul, e, RingHom.id_apply, e, hg x ψ hψ hψs]
        ring).symm }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := D) fun u x y hux hy => ?_, hg⟩
  refine hu fun ψ hψ hψs => ?_
  have l1 := ((hcont (DiracSystem.contDiff_fderiv_apply hψ w) (hψs.fderiv_apply ℝ w)).comp
    Φ.continuous).tendsto x |>.comp hux
  have l2 := ((hcont hψ hψs).tendsto y).comp hy |>.neg
  refine tendsto_nhds_unique l1 (l2.congr' (Eventually.of_forall fun n => ?_))
  exact (hg (u n) ψ hψ hψs).symm

/-- A cut-off multiple by a smooth function with compact support in the open set of fields of
class `C¹` there has weak derivatives bounded by the norm of the point. -/
theorem exists_bound_hasWeakDeriv_smul [CompleteSpace X] (b : Module.Basis ι ℝ E) {U : Set E}
    (hU : IsOpen U) (k : X →L[ℝ] Lp F 2 (μ.restrict U))
    (hk : ∀ x, ∃ u : E → F, ContDiffOn ℝ 1 u U ∧ u =ᵐ[μ.restrict U] k x) {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : HasCompactSupport ρ) (hρU : tsupport ρ ⊆ U)
    (T : X →L[ℝ] Lp F 2 μ) (hT : ∀ x, T x =ᵐ[μ] U.indicator fun z => ρ z • k x z) :
    ∃ C : ℝ, ∀ x i, ∃ g : E → F, MemLp g 2 μ ∧ DiracSystem.HasWeakDeriv μ (T x) (b i) g ∧
      ∫ z, ‖g z‖ ^ 2 ∂μ ≤ (C * ‖x‖) ^ 2 := by
  have hex : ∀ i x, ∃ g : E → F, MemLp g 2 μ ∧ DiracSystem.HasWeakDeriv μ (T x) (b i) g := by
    intro i x
    obtain ⟨u, hu, hue⟩ := hk x
    set w : E → F := fun z => ρ z • u z
    have hw : ContDiff ℝ 1 w :=
      DiracSystem.contDiff_smul_of_contDiffOn hU (hρ.of_le (by simp)) hρU hu
    have hws : HasCompactSupport w := hρs.smul_right
    refine ⟨fun z => fderiv ℝ w z (b i), ((hw.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).memLp_of_hasCompactSupport (hws.fderiv_apply ℝ _), fun ψ hψ hψs => ?_⟩
    rw [← hasWeakDeriv_fderiv hw hws (b i) ψ hψ hψs]
    refine integral_congr_ae ?_
    filter_upwards [hT x, (ae_restrict_iff' hU.measurableSet).1 hue] with z h1 h2
    rw [h1]
    by_cases hz : z ∈ U
    · simp [w, hz, h2 hz]
    · simp [w, hz, image_eq_zero_of_notMem_tsupport fun h' => hz (hρU h')]
  choose D hD using fun i => exists_clm_hasWeakDeriv T (b i) (hex i)
  refine ⟨∑ i, ‖D i‖, fun x i => ⟨D i x, Lp.memLp _, hD i x, ?_⟩⟩
  rw [← norm_sq_eq_integral]
  exact pow_le_pow_left₀ (norm_nonneg _) (((D i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => ‖D j‖)
      (fun j _ => ContinuousLinearMap.opNorm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _))) 2

/-- **Compactness up to `t = 0`.**  For an open set in `t > 0`, the multiples by `ρ t` of a
bounded family of fields of class `C¹` there form a compact operator when `ρ` is smooth with
compact support meeting `t > 0` only in the set. -/
theorem exists_isCompactOperator_smul_pole [CompleteSpace X] (t : E →L[ℝ] ℝ)
    (b : Module.Basis ι ℝ E) {U : Set E} (hU : IsOpen U) (hUt : U ⊆ {z | 0 < t z})
    (k : X →L[ℝ] Lp F 2 (μ.restrict U))
    (hk : ∀ x, ∃ u : E → F, ContDiffOn ℝ 1 u U ∧ u =ᵐ[μ.restrict U] k x) {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : HasCompactSupport ρ)
    (hρU : tsupport ρ ∩ {z | 0 < t z} ⊆ U) :
    ∃ T : X →L[ℝ] Lp F 2 μ, IsCompactOperator T ∧
      ∀ x, T x =ᵐ[μ] U.indicator fun z => (ρ z * t z) • k x z := by
  obtain ⟨M, hM⟩ := (hρ.continuous.mul t.continuous).bounded_above_of_compact_support hρs.mul_right
  obtain ⟨M', hM'⟩ := hρ.continuous.bounded_above_of_compact_support hρs
  have hself : (μ.restrict U).restrict U = μ.restrict U := by
    rw [Measure.restrict_restrict hU.measurableSet, inter_self]
  obtain ⟨Φ, hΦ⟩ := exists_clm_indicator_smul (F := F) (μ := μ) hU.measurableSet hself
    (hρ.continuous.mul t.continuous).aestronglyMeasurable (fun z _ => hM z)
  obtain ⟨Ψ, hΨ⟩ := exists_clm_indicator_smul (F := F) (μ := μ) hU.measurableSet hself
    hρ.continuous.aestronglyMeasurable (fun z _ => hM' z)
  refine ⟨Φ.comp k, isCompactOperator_of_le_pos t b hρs.isCompact (Φ.comp k) (Ψ.comp k)
    (fun x => ?_) (fun x => ?_) (fun ζ hζ hζs hζt => ?_), fun x => hΦ (k x)⟩
  · filter_upwards [hΦ (k x)] with z hz hzn
    rw [ContinuousLinearMap.comp_apply, hz]
    simp [image_eq_zero_of_notMem_tsupport hzn]
  · filter_upwards [hΦ (k x), hΨ (k x)] with z hz hz'
    simp only [ContinuousLinearMap.comp_apply, hz, hz']
    by_cases hzU : z ∈ U
    · have htz : 0 < t z := hUt hzU
      simp only [indicator_of_mem hzU, Pi.mul_apply, norm_smul, norm_mul, Real.norm_eq_abs,
        abs_of_pos htz, max_eq_left htz.le]
      exact le_of_eq (by ring)
    · simp [indicator_of_notMem hzU]
  · set ρ' : E → ℝ := fun z => ζ z * (ρ z * t z) with hρ'
    have hρ'U : tsupport ρ' ⊆ U := fun z hz => hρU
      ⟨tsupport_mul_subset_left (tsupport_mul_subset_right hz), hζt (tsupport_mul_subset_left hz)⟩
    obtain ⟨N, hN⟩ := hζ.continuous.bounded_above_of_compact_support hζs
    obtain ⟨Z, hZ⟩ := exists_clm_indicator_smul (F := F) (μ := μ) MeasurableSet.univ (ν := μ) rfl
      hζ.continuous.aestronglyMeasurable (fun z _ => hN z)
    have hZΦ : ∀ x, Z.comp (Φ.comp k) x =ᵐ[μ] U.indicator fun z => ρ' z • k x z := fun x => by
      filter_upwards [hZ (Φ (k x)), hΦ (k x)] with z h1 h2
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1]
      simp only [indicator_univ, h2]
      by_cases hzU : z ∈ U <;> simp [hzU, hρ', smul_smul]
    obtain ⟨C, hC⟩ := exists_bound_hasWeakDeriv_smul b hU k hk (ρ := ρ')
      (hζ.mul (hρ.mul t.contDiff)) hζs.mul_right hρ'U (Z.comp (Φ.comp k)) hZΦ
    refine ⟨C, fun x i => ?_⟩
    obtain ⟨g, hg, hgd, hgb⟩ := hC x i
    refine ⟨g, hg, fun ψ hψ hψs => ?_, hgb⟩
    rw [← hgd ψ hψ hψs]
    refine integral_congr_ae ?_
    filter_upwards [hZ (Φ (k x))] with z hz
    simp only [ContinuousLinearMap.comp_apply, hz, indicator_univ]

end NahmPole
