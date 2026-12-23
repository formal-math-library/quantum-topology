/-
Compact bounds on the functionals that vanish on the range of a system, piece by piece.
-/
import Canon.Lemmas.Analysis.NahmPole.AdjointEstimate
import Canon.Lemmas.Analysis.NahmPole.AnnihilatorCompact
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Compact bounds on annihilators

Let `Ext` extend square integrable fields on an open set of `t > 0` to a space `Y`, and let a
space of functionals on `Y` vanish on the extensions of `w` times the images of the test functions
under a system of Dirac type.  Such a functional is then the pairing with a field `k` for which
`w k` solves the adjoint system, so `k` is smooth.  If a cut-off multiple of such fields is
bounded by multiples `ρ t k`, then compact operators bound the functionals on the elements that
the cut-off leaves unchanged.  In a collar of a pole the collar inequality gives this bound with
the derivatives of the cut-off for `ρ`.

## Main results

* `NahmPole.PoleData.exists_annihilator_bound`: the bound by multiples in a collar.
* `NahmPole.exists_compact_bound_of_range`: the compact bound on a piece.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A functional is bounded in squares by its values on a basis. -/
theorem exists_norm_sq_le_sum_sq (b : Module.Basis ι ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : E →L[ℝ] ℝ, ‖L‖ ^ 2 ≤ C * ∑ i, L (b i) ^ 2 := by
  have : ∀ i, ∃ N : ℝ, 0 ≤ N ∧ ∀ x, |b.repr x i| ≤ N * ‖x‖ := fun i =>
    ⟨‖LinearMap.toContinuousLinearMap (b.coord i)‖, ContinuousLinearMap.opNorm_nonneg _,
      fun x => by
        simpa using (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm x⟩
  choose N hN hNx using this
  refine ⟨∑ i, N i ^ 2, Finset.sum_nonneg fun i _ => sq_nonneg _, fun L => ?_⟩
  calc ‖L‖ ^ 2 ≤ (∑ i, N i * |L (b i)|) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) (L.opNorm_le_bound
          (Finset.sum_nonneg fun i _ => mul_nonneg (hN i) (abs_nonneg _)) fun x => ?_) 2
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |b.repr x i| * |L (b i)| ≤ N i * ‖x‖ * |L (b i)| :=
              mul_le_mul_of_nonneg_right (hNx i x) (abs_nonneg _)
          _ = _ := by ring
    _ ≤ (∑ i, N i ^ 2) * ∑ i, |L (b i)| ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [sq_abs]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- Multiples of a square integrable field by a bounded continuous function have integrable
squares. -/
theorem integrable_norm_sq_smul {U : Set E} {f : E → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) {k : E → F} (hk : MemLp k 2 (μ.restrict U)) :
    MemLp (fun x => f x • k x) 2 (μ.restrict U) := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfs
  refine hk.of_le_mul (c := M) (hf.aestronglyMeasurable.smul hk.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- **The bound in a collar.**  For `|lam| < m`, if `t ^ (1/2 - lam) k` pairs to zero with the
images of the test functions of a system with a pole, a cut-off multiple of `k` close to `t = 0`
is bounded by the multiples of `t k` by the derivatives of the cut-off. -/
theorem PoleData.exists_annihilator_bound {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F}
    {a : ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ} {m : ℝ} (h : PoleData t e v A a G m)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (bas : Module.Basis (Option ι) ℝ E) (hbn : bas none = e) (hbs : ∀ i, bas (some i) = v i)
    {K : Set E} (hK : IsCompact K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (O : Set E) (χ : E → ℝ) (b : E → F →L[ℝ] F) (k : E → F),
        IsOpen O → O ⊆ K → ContDiff ℝ ∞ χ → tsupport χ ⊆ O → (∀ x ∈ tsupport χ, t x ≤ δ) →
        ContDiffOn ℝ ∞ b (O ∩ {x | 0 < t x}) →
        (∀ x ∈ O ∩ {x | 0 < t x}, ‖b x‖ ≤ η * (t x)⁻¹) →
        MemLp k 2 (μ.restrict (O ∩ {x | 0 < t x})) →
        (∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ O ∩ {x | 0 < t x} →
          ∫ x, ⟪poleSystem t e v A a ψ x + b x (ψ x), t x ^ (1 / 2 - lam) • k x⟫ ∂μ = 0) →
        ∫ x in O ∩ {x | 0 < t x}, ‖χ x • k x‖ ^ 2 ∂μ ≤
          C * ∑ i, ∫ x in O ∩ {x | 0 < t x},
            ‖(fderiv ℝ χ x (bas i) * t x) • k x‖ ^ 2 ∂μ := by
  obtain ⟨δ, hδ, η, hη, C, hC, hest⟩ :=
    h.exists_adjoint_collar_estimate (μ := μ) ha hG bas hbn hbs hK hc hpos hlam
  obtain ⟨N, hN, hNb⟩ := exists_norm_sq_le_sum_sq bas
  refine ⟨δ, hδ, η, hη, C * N, by positivity,
    fun O χ b k hO hOK hχ hχO hχδ hbs' hb hk hweak => ?_⟩
  set U := O ∩ {x | 0 < t x}
  have hU : IsOpen U := hO.inter (isOpen_lt continuous_const t.continuous)
  have hU0 : ∀ᵐ x ∂μ.restrict U, 0 < t x :=
    (ae_restrict_mem hU.measurableSet).mono fun x hx => hx.2
  have hχs : HasCompactSupport χ :=
    hK.of_isClosed_subset (isClosed_tsupport χ) (hχO.trans hOK)
  have hsq : ∀ r : ℝ, ∀ x, 0 < t x →
      t x ^ r * (t x ^ (1 / 2 - lam)) ^ 2 = t x ^ (r + 1 - 2 * lam) := fun r x hx => by
    rw [← Real.rpow_natCast (t x ^ (1 / 2 - lam)) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    norm_num
    ring
  have hw : AEStronglyMeasurable (fun x => t x ^ (1 / 2 - lam)) (μ.restrict U) :=
    (t.continuous.continuousOn.rpow_const fun x hx => Or.inl (ne_of_gt hx.2)).aestronglyMeasurable
      hU.measurableSet
  have hnorm : ∀ x, 0 < t x → ∀ p : F,
      ‖t x ^ (1 / 2 - lam) • p‖ ^ 2 = (t x ^ (1 / 2 - lam)) ^ 2 * ‖p‖ ^ 2 := fun x hx p => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hkN : IntegrableOn
      (fun x => t x ^ (2 * lam - 1) * ‖t x ^ (1 / 2 - lam) • k x‖ ^ 2) U μ := by
    refine hk.norm.integrable_sq.congr (hU0.mono fun x hx => ?_)
    simp only [hnorm x hx, ← mul_assoc, hsq _ x hx]
    rw [show 2 * lam - 1 + 1 - 2 * lam = 0 by ring, Real.rpow_zero, one_mul]
  refine le_trans (le_of_eq_of_le ?_ (hest O χ (fun x => t x ^ (1 / 2 - lam) • k x) b
    (fun x => DiracSystem.adjointMap F (b x)) hO hOK hχ hχO hχδ
    ((DiracSystem.adjointMap F).contDiff.comp_contDiffOn hbs')
    (fun x _ p q => by
      simpa using (DiracSystem.inner_adjointMap_comp (b x) (ContinuousLinearMap.id ℝ F) p q).symm)
    hb (hw.smul hk.aestronglyMeasurable) hkN hweak)) ?_
  · refine integral_congr_ae (hU0.mono fun x hx => ?_)
    simp only [smul_comm (χ x), hnorm x hx, ← mul_assoc, hsq _ x hx]
    rw [show 2 * lam - 1 + 1 - 2 * lam = 0 by ring, Real.rpow_zero, one_mul]
  · have hi : ∀ i, Integrable (fun x => ‖(fderiv ℝ χ x (bas i) * t x) • k x‖ ^ 2)
        (μ.restrict U) := fun i =>
      (integrable_norm_sq_smul (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        t.continuous) (hχs.fderiv_apply ℝ _).mul_right hk).norm.integrable_sq
    rw [← integral_finsetSum _ fun i _ => hi i, mul_assoc C, ← integral_const_mul N]
    refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (hU0.mono fun x hx => ?_)
      ((integrable_finsetSum _ fun i _ => hi i).const_mul N) (hU0.mono fun x hx => ?_)) hC
    · exact mul_nonneg (Real.rpow_nonneg hx.le _) (by positivity)
    · simp only [norm_smul, mul_pow, norm_mul, Real.norm_eq_abs, sq_abs,
        ← Finset.sum_mul]
      rw [show t x ^ (2 * lam + 1) * (‖fderiv ℝ χ x‖ ^ 2 *
          ((t x ^ (1 / 2 - lam)) ^ 2 * ‖k x‖ ^ 2)) =
        t x ^ (2 * lam + 1) * (t x ^ (1 / 2 - lam)) ^ 2 * ‖k x‖ ^ 2 * ‖fderiv ℝ χ x‖ ^ 2 by ring,
        hsq _ x hx, show 2 * lam + 1 + 1 - 2 * lam = ((2 : ℕ) : ℝ) by norm_num; ring,
        Real.rpow_natCast]
      refine (mul_le_mul_of_nonneg_left (hNb _) (by positivity)).trans_eq ?_
      ring

/-- **Compact bound on a piece.**  Let the functionals in `A` vanish on the extensions of `w`
times the images of the test functions of a system of Dirac type on an open set of `t > 0`, and
let the fields orthogonal to such images have a cut-off multiple bounded by multiples `ρ t`.
Then compact operators bound the functionals on the elements extended from fields that the
cut-off multiple of a bounded preimage gives. -/
theorem exists_compact_bound_of_range (t : E →L[ℝ] ℝ) (b : Module.Basis ι ℝ E) {U : Set E}
    (hU : IsOpen U) (hUt : U ⊆ {x | 0 < t x}) {a : ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hsym : ∀ i j, ∀ x ∈ U, ∀ p q : F,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * G i j x * ⟪p, q⟫)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {β : E → F →L[ℝ] F} (hβ : ContDiffOn ℝ ∞ β U) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    (hw0 : ∀ x ∈ U, w x ≠ 0) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ext : Lp F 2 (μ.restrict U) →L[ℝ] Y) (A : Submodule ℝ (StrongDual ℝ Y)) [CompleteSpace A]
    (hrange : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ v : Lp F 2 (μ.restrict U), v =ᵐ[μ.restrict U]
        (fun x => w x • ((∑ i, a i x (fderiv ℝ ψ x (b i))) + β x (ψ x))) →
      ∀ ℓ : A, (ℓ : StrongDual ℝ Y) (Ext v) = 0)
    {χ : E → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {κ : Type*} [Fintype κ]
    {ρ : κ → E → ℝ} (hρ : ∀ j, ContDiff ℝ ∞ (ρ j)) (hρs : ∀ j, HasCompactSupport (ρ j))
    (hρU : ∀ j, tsupport (ρ j) ∩ {x | 0 < t x} ⊆ U) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ k : E → F, MemLp k 2 (μ.restrict U) →
      (∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∫ x, ⟪(∑ i, a i x (fderiv ℝ ψ x (b i))) + β x (ψ x), w x • k x⟫ ∂μ = 0) →
      ∫ x in U, ‖χ x • k x‖ ^ 2 ∂μ ≤ C * ∑ j, ∫ x in U, ‖(ρ j x * t x) • k x‖ ^ 2 ∂μ)
    {Q : Set Y} {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ u ∈ Q, ∃ v v' : Lp F 2 (μ.restrict U), ‖v‖ ≤ M * ‖u‖ ∧
      v' =ᵐ[μ.restrict U] (fun x => χ x • v x) ∧ Ext v' = u) :
    ∃ T : κ → (A →L[ℝ] Lp F 2 μ), (∀ j, IsCompactOperator (T j)) ∧
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ℓ : A, ∀ u ∈ Q,
        |(ℓ : StrongDual ℝ Y) u| ≤ C' * (∑ j, ‖T j ℓ‖) * ‖u‖ := by
  have hex : ∃ k : A →L[ℝ] Lp F 2 (μ.restrict U),
      ∀ (ℓ : A) v, ⟪k ℓ, v⟫ = (ℓ : StrongDual ℝ Y) (Ext v) := by
    let r : StrongDual ℝ (Lp F 2 (μ.restrict U)) →ₗᵢ[ℝ] Lp F 2 (μ.restrict U) :=
      (InnerProductSpace.toDual ℝ (Lp F 2 (μ.restrict U))).symm.toLinearIsometry
    exact ⟨r.toContinuousLinearMap.comp ((ContinuousLinearMap.precomp ℝ Ext).comp A.subtypeL),
      fun ℓ v => InnerProductSpace.toDual_symm_apply⟩
  obtain ⟨k, hk⟩ := hex
  have hweak : ∀ ℓ : A, ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x, ⟪(∑ i, a i x (fderiv ℝ ψ x (b i))) + β x (ψ x), w x • k ℓ x⟫ ∂μ = 0 := by
    intro ℓ ψ hψ hψs hψU
    set q : E → F := fun x => w x • ((∑ i, a i x (fderiv ℝ ψ x (b i))) + β x (ψ x))
    have hq0 : ∀ x ∉ tsupport ψ, q x = 0 := fun x hx => by
      simp [q, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
    have hqc : ContinuousOn q U := hw.continuousOn.smul
      ((continuousOn_finsetSum _ fun i _ => (ha i).continuousOn.clm_apply
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).add
        (hβ.continuousOn.clm_apply hψ.continuous.continuousOn))
    have hqcont : Continuous q := continuous_of_tsupport fun x hx =>
      hqc.continuousAt (hU.mem_nhds (hψU (closure_minimal (fun y hy => by
        by_contra hy'
        exact hy (hq0 y hy')) (isClosed_tsupport ψ) hx)))
    have hm : MemLp q 2 (μ.restrict U) :=
      (hqcont.memLp_of_hasCompactSupport (HasCompactSupport.intro hψs hq0)).restrict U
    have h0 := hk ℓ (hm.toLp q)
    rw [hrange ψ hψ hψs hψU _ hm.coeFn_toLp ℓ, L2.inner_def] at h0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => ?_, ← h0]
    · refine integral_congr_ae (hm.coeFn_toLp.mono fun x hx => ?_)
      simp only [hx, q, real_inner_smul_right]
      rw [real_inner_comm]
    · have hx' : x ∉ tsupport ψ := fun h => hx (hψU h)
      simp [fderiv_of_notMem_tsupport ℝ hx', image_eq_zero_of_notMem_tsupport hx']
  have hsmooth : ∀ ℓ : A, ∃ u : E → F, ContDiffOn ℝ 1 u U ∧ u =ᵐ[μ.restrict U] k ℓ := by
    intro ℓ
    obtain ⟨u, hu, hue⟩ := exists_contDiffOn_ae_eq_of_orthogonal (μ := μ) b hU ha hsym hG hpos hβ
      (k := fun x => w x • k ℓ x) (fun K hKU hK => by
        obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hw.continuousOn.mono hKU)
        have hkK : MemLp (k ℓ) 2 (μ.restrict K) :=
          (Lp.memLp (k ℓ)).mono_measure (Measure.restrict_mono hKU le_rfl)
        refine hkK.of_le_mul (c := B) (((hw.continuousOn.mono hKU).aestronglyMeasurable
          hK.measurableSet).smul hkK.aestronglyMeasurable)
          ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx => ?_))
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)) (hweak ℓ)
    refine ⟨fun x => (w x)⁻¹ • u x, ((hw.inv hw0).smul hu).of_le (by simp), ?_⟩
    filter_upwards [hue, ae_restrict_mem hU.measurableSet] with x hx hxU
    rw [hx, inv_smul_smul₀ (hw0 x hxU)]
  choose T hTc hT using fun j =>
    exists_isCompactOperator_smul_pole (X := A) (μ := μ) t b hU hUt k hsmooth (hρ j) (hρs j) (hρU j)
  refine ⟨T, hTc, Real.sqrt C * M, by positivity, fun ℓ u hu => ?_⟩
  obtain ⟨v, v', hv, hv', rfl⟩ := hQ u hu
  have hm := integrable_norm_sq_smul (μ := μ) hχ hχs (Lp.memLp (k ℓ))
  have h1 : |(ℓ : StrongDual ℝ Y) (Ext v')| ≤ ‖hm.toLp _‖ * ‖v‖ := by
    rw [← hk]
    refine le_of_eq_of_le (congrArg abs ?_) (abs_real_inner_le_norm (hm.toLp _) v)
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv', hm.coeFn_toLp] with x hx hx'
    rw [hx, hx', real_inner_smul_left, real_inner_smul_right]
  have h2 : ‖hm.toLp _‖ ≤ Real.sqrt C * ∑ j, ‖T j ℓ‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [norm_toLp_sq, mul_pow, Real.sq_sqrt hC]
    refine (hest _ (Lp.memLp _) (hweak ℓ)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine le_trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
      (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg (T j ℓ))
    rw [norm_sq_eq_integral, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae ((hT j ℓ).mono fun x hx => ?_)
    show _ = ‖T j ℓ x‖ ^ 2
    rw [hx]
    by_cases hxU : x ∈ U <;> simp [hxU]
  calc |(ℓ : StrongDual ℝ Y) (Ext v')| ≤ ‖hm.toLp _‖ * ‖v‖ := h1
    _ ≤ (Real.sqrt C * ∑ j, ‖T j ℓ‖) * (M * ‖Ext v'‖) := by gcongr
    _ = _ := by ring

end NahmPole
