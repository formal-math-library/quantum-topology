/-
Limits of thick curves for the standard complex structure.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.DiscFamily
import Canon.Lemmas.EmbeddedContact.ManyValued.FibredCoordinates
import Canon.Lemmas.EmbeddedContact.ThickCurve.PolynomialLimit
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitSet

/-!
# Limits of thick curves as zeros of holomorphic functions

Thick curves for the standard complex structure tend near each point to the zeros of a holomorphic
function, for a subsequence. In suitable linear coordinates the planes `{x} × ℂ` meet the limit set
in a disc only, and there the function is a polynomial in the second variable.

## Main results

* `EmbeddedContact.exists_linearBox`: these coordinates.
* `EmbeddedContact.exists_tendstoZeros`: the convergence of a subsequence.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff
open ContinuousLinearMap (fst snd)

noncomputable section

namespace EmbeddedContact

/-- The standard structure is nearly standard. -/
theorem isNearlyStandard_smul_id {K : ℝ} (hK : 0 ≤ K) (U : Set (ℂ × ℂ)) :
    IsNearlyStandard (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) K U where
  apply_apply p hp x := by simp [smul_smul]
  norm_sub_smul_le p hp x := by
    simp
    positivity
  norm_sub_le p q hp hq := by
    rw [sub_self, norm_zero]
    positivity

/-- The complex lines form a family of discs. -/
theorem isDiscFamily_lines : IsDiscFamily (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (1 / 2)
    fun q => (q.1 + q.2.1 * q.2.2, q.2.2) := by
  have hd (x ζ z : ℂ) : HasFDerivAt (fun z : ℂ => (x + ζ * z, z))
      (((ζ • ContinuousLinearMap.id ℝ ℂ)).prod (ContinuousLinearMap.id ℝ ℂ)) z :=
    (((hasFDerivAt_id z).const_mul ζ).const_add x).prodMk (hasFDerivAt_id z)
  refine ⟨one_half_pos, by fun_prop, fun q hq => ?_, fun x ζ _ _ => by simp, fun x ζ _ _ => ?_,
    fun x ζ z _ _ _ => ?_⟩
  · have h1 := mem_ball_zero_iff.1 hq
    have h2 := (norm_fst_le q).trans_lt h1
    have h3 := (norm_snd_le q).trans_lt h1
    have h4 := (norm_fst_le q.2).trans_lt h3
    have h5 := (norm_snd_le q.2).trans_lt h3
    refine mem_ball_zero_iff.2 (max_lt ((norm_add_le _ _).trans_lt ?_) (by linarith))
    rw [norm_mul]
    nlinarith [norm_nonneg q.2.1, norm_nonneg q.2.2]
  · rw [(hd x ζ 0).fderiv]
    simp
  · rw [(hd x ζ z).fderiv]
    simp [mul_comm]

/-- **Linear coordinates** near a point of a set of dimension two in which the planes `{x} × ℂ` meet
the set in a disc only. -/
theorem exists_linearBox {Z : Set (ℂ × ℂ)} (hZ : IsClosed Z) {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ s, 0 < s → s < 1 → ∃ S : Finset (ℂ × ℂ), S.card ≤ C / s ^ 2 ∧
      Z ∩ ball 0 1 ⊆ ⋃ p ∈ S, ball p s) :
    ∃ (R : ℝ) (Ψ : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ), 1 < R ∧
      ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R, ‖Ψ p‖ < δ ∧ (1 ≤ ‖p.2‖ → Ψ p ∉ Z) := by
  obtain ⟨ζ, ρ, hζ, hρ, hρε, hcirc⟩ := isDiscFamily_lines.exists_circle
    (fun p _ u => by simp [smul_smul]) (fun u => by simp)
    (mod_cast HausdorffDimension.dimH_le_of_forall_exists_finset hC)
    (lt_min one_pos (by positivity : 0 < δ / 8))
  have hζ1 := hζ.trans_le (min_le_left _ _)
  have hρδ := hρε.trans_le (min_le_right _ _)
  -- the lines near the chosen one leave the set near the chosen circle
  obtain ⟨η, hη, hfar⟩ : ∃ η > 0, ∀ (x : ℂ) (a : ℝ), ‖x‖ < η → |a - 1| < η → ∀ z : ℂ, ‖z‖ = 1 →
      (x + ζ * ((a * ρ) • z), (a * ρ) • z) ∉ Z := by
    have h1 : ∀ᶠ y : ℂ × ℝ in 𝓝 (0, 1), ∀ z ∈ sphere (0 : ℂ) 1,
        (y.1 + ζ * ((y.2 * ρ) • z), (y.2 * ρ) • z) ∉ Z := by
      refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
      have h2 : ‖((1 : ℝ) * ρ) • z‖ = ρ := by
        rw [one_mul, norm_smul, mem_sphere_zero_iff_norm.1 hz, mul_one, Real.norm_of_nonneg hρ.le]
      have h3 : Continuous fun y : (ℂ × ℝ) × ℂ =>
          (y.1.1 + ζ * ((y.1.2 * ρ) • y.2), (y.1.2 * ρ) • y.2) := by fun_prop
      exact (h3.tendsto ((0, 1), z)).eventually (hZ.isOpen_compl.mem_nhds (hcirc _ h2))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨η, hη, fun x a hx ha z hz => h2 (x, a) ?_ z (mem_sphere_zero_iff_norm.2 hz)⟩
    rw [mem_ball, Prod.dist_eq, dist_zero_right]
    exact max_lt hx ha
  -- the coordinates
  set l := min ρ (η / 4)
  have hl : 0 < l := lt_min hρ (by positivity)
  have hlρ : l ≤ ρ := min_le_left _ _
  have hlη : l ≤ η / 4 := min_le_right _ _
  let A : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    ((l : ℂ) • fst ℂ ℂ ℂ + (ζ * ρ) • snd ℂ ℂ ℂ).prod ((ρ : ℂ) • snd ℂ ℂ ℂ)
  let B : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    ((l : ℂ)⁻¹ • (fst ℂ ℂ ℂ - ζ • snd ℂ ℂ ℂ)).prod ((ρ : ℂ)⁻¹ • snd ℂ ℂ ℂ)
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  refine ⟨1 + min 1 (η / 2), .equivOfInverse A B (fun p => ?_) (fun p => ?_), ?_, fun p hp => ?_⟩
  · refine Prod.ext ?_ ?_
    · simp [A, B]
      field_simp
      ring
    · simp [A, B]
      field_simp
  · refine Prod.ext ?_ ?_
    · simp [A, B]
      field_simp
      ring
    · simp [A, B]
      field_simp
  · linarith [lt_min one_pos (half_pos hη)]
  · have h1 := mem_ball_zero_iff.1 hp.1
    have h2 := mem_ball_zero_iff.1 hp.2
    have h3 := min_le_left 1 (η / 2)
    have h4 := min_le_right 1 (η / 2)
    have hA : A p = (l * p.1 + ζ * (ρ * p.2), ρ * p.2) := Prod.ext (by simp [A, mul_assoc]) rfl
    refine ⟨?_, fun hp1 => ?_⟩
    · change ‖A p‖ < δ
      have h5 : ‖(ρ : ℂ) * p.2‖ ≤ ρ * 2 := by
        rw [norm_mul, Complex.norm_of_nonneg hρ.le]
        gcongr
        linarith
      have h6 : ‖(l : ℂ) * p.1‖ ≤ ρ * 3 := by
        rw [norm_mul, Complex.norm_of_nonneg hl.le]
        gcongr
      rw [hA]
      refine max_lt ((norm_add_le _ _).trans_lt ?_) (by linarith)
      rw [norm_mul ζ]
      nlinarith [norm_nonneg ((ρ : ℂ) * p.2), norm_nonneg ζ]
    · change A p ∉ Z
      have h5 : 0 < ‖p.2‖ := by linarith
      have h6 := hfar (l * p.1) ‖p.2‖ (by
        rw [norm_mul, Complex.norm_of_nonneg hl.le]
        nlinarith) (by
        rw [abs_of_nonneg (by linarith)]
        linarith) (‖p.2‖⁻¹ • p.2) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h5.ne'])
      rw [smul_smul, mul_comm ‖p.2‖, mul_assoc, mul_inv_cancel₀ h5.ne', mul_one] at h6
      rwa [hA]


/-- Limits in linear coordinates. -/
theorem TendstoZeros.comp_symm {V W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
    {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {f : ℂ × ℂ → ℂ} (Ψ : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ)
    (h : TendstoZeros W (fun n => Ψ ⁻¹' Z n)
      (fun n p => (τ n (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)) f)
    (hV : MapsTo Ψ.symm V W) : TendstoZeros V Z τ (f ∘ Ψ.symm) where
  analyticOnNhd := h.analyticOnNhd.comp (fun p _ => Ψ.symm.analyticAt p) hV
  frequently_ne p hp := by
    have h1 : Tendsto Ψ (𝓝 (Ψ.symm p)) (𝓝 p) := by
      simpa using Ψ.continuous.tendsto (Ψ.symm p)
    exact h1.frequently ((h.frequently_ne _ (hV hp)).mono fun q hq => by simpa using hq)
  eventually_notMem K hK hKV h0 := by
    have h1 := h.eventually_notMem (Ψ.symm '' K) (hK.image Ψ.symm.continuous)
      ((image_mono hKV).trans (image_subset_iff.2 hV)) (forall_mem_image.2 h0)
    exact h1.mono fun n hn p hp => by simpa using hn _ (mem_image_of_mem _ hp)
  eventually_eq D m hD hDV hm := by
    have h1 := h.eventually_eq (Ψ.symm ∘ D) m
      ((Ψ.symm.contDiff.restrict_scalars ℝ).comp hD) (hV.comp hDV) hm
    refine h1.mono fun n hn => hn ▸ setIntegral_congr_fun measurableSet_ball fun z _ => ?_
    have h2 : fderiv ℝ (Ψ.symm ∘ D) z = _ := (Ψ.symm.restrictScalars ℝ).comp_fderiv
    have h3 : fderiv ℝ Ψ (Ψ.symm (D z)) = _ := (Ψ.restrictScalars ℝ).fderiv
    simp only [h2, Function.comp_apply, h3, Ψ.apply_symm_apply]
    refine congrArg (τ n (D z)) (funext fun i => ?_)
    fin_cases i <;> exact (Ψ.apply_symm_apply _).symm


/-- **Thick curves for the standard structure** tend near each point to the zeros of a holomorphic
function, for a subsequence. -/
theorem exists_tendstoZeros {K : ℝ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
    {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (h0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hZ : ∀ n, IsThickCurve (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) K (ε n) (ball 0 1) (Z n)
      (τ n)) (hτ : ∀ n, ∫ p in ball 0 1, ‖τ n p‖ ≤ K)
    (hD : ∀ n (D : ℂ → ℂ × ℂ), ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) (ball 0 1) →
      (∀ z, ‖z‖ = 1 → D z ∉ Z n) →
        ∃ m : ℤ, ∫ z in ball 0 1, τ n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ δ > 0, ∃ f, TendstoZeros (ball 0 δ) (Z ∘ ψ) (τ ∘ ψ) f := by
  have hK : 0 ≤ K := (setIntegral_nonneg measurableSet_ball fun _ _ => norm_nonneg _).trans (hτ 0)
  obtain ⟨ψ₁, C, hψ₁, hC⟩ := exists_limitSet_subset_biUnion h0 hε
    (fun _ => isNearlyStandard_smul_id hK _) hZ hτ
  obtain ⟨R, Ψ, hR, hbox⟩ := exists_linearBox ((isClosed_limitSet _).inter isClosed_closedBall)
    one_half_pos fun s hs hs1 => (hC s hs hs1).imp fun S hS =>
      ⟨hS.1, inter_subset_left.trans hS.2⟩
  have hΨd (p : ℂ × ℂ) : fderiv ℝ Ψ p = (Ψ : ℂ × ℂ →L[ℂ] ℂ × ℂ).restrictScalars ℝ :=
    ((Ψ : ℂ × ℂ →L[ℂ] ℂ × ℂ).restrictScalars ℝ).fderiv
  have hfar (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R) (h1 : 1 ≤ ‖p.2‖) :
      ∃ U ∈ 𝓝 (Ψ p), ∀ᶠ n in atTop, ¬(U ∩ Z (ψ₁ n)).Nonempty := by
    have h2 : Ψ p ∉ limitSet (Z ∘ ψ₁) := fun h2 => (hbox p hp).2 h1
      ⟨h2, mem_closedBall_zero_iff.2 (hbox p hp).1.le⟩
    simpa [limitSet] using h2
  obtain ⟨φ₁, K₁, R₁, N, hφ₁, hR₁, hR₁', hseq⟩ := exists_isThickSequence_comp (K := K)
    (J₀ := fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ))
    (J₁ := fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ))
    (J' := fun _ _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) hR
    (Ψ.contDiff.restrict_scalars ℝ).contDiffOn Ψ.injective.injOn contDiffOn_const
    (isNearlyStandard_smul_id zero_le_one _) (fun p hp => ⟨(hbox p hp).1.trans (by norm_num),
      ⟨Ψ.restrictScalars ℝ, (hΨd p).symm⟩, fun z => by simp, fun u => by simp; positivity,
      fun u => by simp [hΨd], hfar p hp⟩) (fun n => h0 (ψ₁ n)) (hε.comp hψ₁.tendsto_atTop)
    (fun u hu => .of_forall fun n p _ => refl_mem_uniformity hu)
    fun n => ⟨isNearlyStandard_smul_id hK _, hZ _, hτ _, hD _⟩
  obtain ⟨φ₂, K₂, g, a, b, y, y', hφ₂, hmv, hab, hT⟩ := hseq.exists_isManyValued
  have hac : ∀ᵐ x, x ∈ ball (0 : ℂ) 1 → ∀ i, y' x i I = I * y' x i 1 := by
    filter_upwards [hmv.apply_eq] with x hx hx1 i
    have h1 := hab x (y x i) 1 (mem_ball_zero_iff.1 hx1) (hT.norm_le_one x i)
    have h2 := hx hx1 i 1
    simp only [smul_apply, ContinuousLinearMap.id_apply, Prod.smul_mk, smul_eq_mul, mul_one,
      mul_zero, Prod.mk.injEq] at h1
    rwa [← h1.1, ← h1.2, add_zero] at h2
  have hsub : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R₁ ⊆ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R :=
    prod_mono (ball_subset_ball (by norm_num)) (ball_subset_ball hR₁'.le)
  have hlim := (hseq.comp hφ₂).tendstoZeros (fun p _ u => rfl) hT
    (hmv.analyticOnNhd_rootProduct hac) fun n D hD' hDm hDZ => by
      obtain ⟨m, hm⟩ := hD (ψ₁ (φ₁ (φ₂ n))) (Ψ ∘ D) ((Ψ.contDiff.restrict_scalars ℝ).comp hD')
        (fun z hz => mem_ball_zero_iff.2 ((hbox _ (hsub (hDm hz))).1.trans (by norm_num))) hDZ
      refine ⟨m, hm ▸ setIntegral_congr_fun measurableSet_ball fun z _ => ?_⟩
      have h1 : fderiv ℝ (Ψ ∘ D) z = _ := (Ψ.restrictScalars ℝ).comp_fderiv
      simp only [h1, hΨd]
      refine congrArg (τ _ _) (funext fun i => ?_)
      fin_cases i <;> rfl
  obtain ⟨δ, hδ, hδm⟩ := Metric.mem_nhds_iff.1 (Ψ.symm.continuous.continuousAt.preimage_mem_nhds
    (x := 0) ((isOpen_ball.prod isOpen_ball).mem_nhds (s := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R₁)
      (by simp [zero_lt_one.trans hR₁])))
  exact ⟨fun n => ψ₁ (φ₁ (φ₂ n)), hψ₁.comp (hφ₁.comp hφ₂), δ, hδ, _, hlim.comp_symm Ψ hδm⟩

end EmbeddedContact
