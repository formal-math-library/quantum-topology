/-
The kernel of the linearised Kapustin–Witten operator on `y^λ H¹₀`.
-/
import Canon.Lemmas.FurtherTheory.NahmPole.TransposePairing
import Canon.Lemmas.Gauge.NahmPole.Complete
import Canon.Lemmas.Gauge.NahmPole.JetChange

/-!
# The kernel of the linearised operator between weighted spaces

The linearised equations define a bounded operator from `y^λ H¹₀` to `y^(λ-1) L²`. Its kernel
consists of the weak solutions in `y^λ L²` that lie in `y^λ H¹₀`.

## Main statements

* `Checks.NahmPoleKernel.isKernelElement_iff`: an element of `y^λ H¹₀` is a weak solution exactly
  when the operator vanishes on it.
-/

open KapustinWitten KapustinWitten.WeakEquation FurtherTheory.TransposePairing Set MeasureTheory
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Checks.NahmPoleKernel

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [CompleteSpace 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {𝒰 : Atlas P o} {lam : ℝ}

omit [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- The operator on a jet is its zeroth-order part on the values plus the principal part on the
derivatives. -/
theorem linearization_eq (c : Fin 𝒰.size) (z : Coord) (j : OneJet 𝔸 × OneJet 𝔸) :
    linearization g F (𝒰.chart c) (𝒰.triv c) z j = zeroth g F 𝒰 c z (j.1.1, j.2.1) +
      ∑ μ, principal g F 𝒰 c μ z (j.1.2 μ, j.2.2 μ) := by
  simp only [zeroth, principal, LinearMap.comp_apply, ← map_sum, ← map_add]
  refine congrArg (linearizationMap _ _ _ _) ?_
  have h : ∑ μ, LinearMap.single ℝ (fun _ : Fin 4 => (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) μ
      (j.1.2 μ, j.2.2 μ) = fun μ => (j.1.2 μ, j.2.2 μ) := by
    simpa using Finset.univ_sum_single fun μ => (j.1.2 μ, j.2.2 μ)
  rw [h]
  refine Prod.ext ?_ ?_ <;> refine Prod.ext ?_ (funext₂ fun μ ν => ?_) <;> simp [valueJet, derivJet]

omit [CompleteSpace 𝔸] in
/-- **Integration by parts for weak gradients.** -/
theorem integral_transpose_of_isWeakGradientOn {c : Fin 𝒰.size}
    {u : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} {u' : Fin 4 → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hu : IsWeakGradientOn (𝒰.region c) u u') (hi : LocallyIntegrableOn u (𝒰.region c))
    (hi' : ∀ μ, LocallyIntegrableOn (u' μ) (𝒰.region c)) {χ : Coord → ℝ} (h1 : ContDiff ℝ ∞ χ)
    (h2 : HasCompactSupport χ) (h3 : tsupport χ ⊆ 𝒰.region c) :
    ∫ z in 𝒰.region c, (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
        (((u z).1, 0), ((u z).2, 0)) -
      ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ (u z).1), (0, Pi.single μ (u z).2))) z (Pi.single μ 1)) =
      ∫ z in 𝒰.region c, χ z • (zeroth g F 𝒰 c z (u z) + ∑ μ, principal g F 𝒰 c μ z (u' μ z)) := by
  have hO := 𝒰.isOpen_region c
  set S := fun μ z => (principal g F 𝒰 c μ z).toContinuousLinearMap
  set B := fun z => (zeroth g F 𝒰 c z).toContinuousLinearMap
  have hS : ∀ μ, ContDiffOn ℝ ∞ (S μ) (𝒰.region c) := contDiffOn_principalMap g F 𝒰 c
  have hB : ContinuousOn B (𝒰.region c) :=
    (contDiffOn_clm_apply.2 fun p => contDiffOn_zeroth g F 𝒰 c p : ContDiffOn ℝ ∞ B _).continuousOn
  have hd : ∀ μ, Continuous fun z => fderiv ℝ χ z (Pi.single μ 1) := fun μ =>
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have i0 : Integrable fun z => χ z • B z (u z) :=
    integrable_test_smul h1.continuous h2 h3 (locallyIntegrableOn_clm_apply hO hB hi)
  have i1 : ∀ μ, Integrable fun z => fderiv ℝ χ z (Pi.single μ 1) • S μ z (u z) := fun μ =>
    integrable_test_smul (hd μ) (h2.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans h3)
      (locallyIntegrableOn_clm_apply hO (hS μ).continuousOn hi)
  have i2 : ∀ μ, Integrable fun z => χ z • fderiv ℝ (S μ) z (Pi.single μ 1) (u z) := fun μ =>
    integrable_test_smul h1.continuous h2 h3 (locallyIntegrableOn_clm_apply hO
      (((hS μ).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const) hi)
  have i3 : ∀ μ, Integrable fun z => χ z • S μ z (u' μ z) := fun μ =>
    integrable_test_smul h1.continuous h2 h3
      (locallyIntegrableOn_clm_apply hO (hS μ).continuousOn (hi' μ))
  have i4 : ∀ μ, Integrable fun z => fderiv ℝ χ z (Pi.single μ 1) • S μ z (u z) +
      χ z • fderiv ℝ (S μ) z (Pi.single μ 1) (u z) := fun μ => (i1 μ).add (i2 μ)
  have hw : ∀ μ, ∫ z, fderiv ℝ χ z (Pi.single μ 1) • S μ z (u z) =
      -((∫ z, χ z • S μ z (u' μ z)) + ∫ z, χ z • fderiv ℝ (S μ) z (Pi.single μ 1) (u z)) :=
    fun μ => by
      rw [← integral_add (i3 μ) (i2 μ)]
      simpa only [smul_add] using hu.clm_apply hO (hS μ) hi hi' χ h1 h2 h3 μ
  have e1 : ∀ z ∈ 𝒰.region c, (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
        (((u z).1, 0), ((u z).2, 0)) -
      ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ (u z).1), (0, Pi.single μ (u z).2))) z (Pi.single μ 1)) =
      χ z • B z (u z) - ∑ μ, (fderiv ℝ χ z (Pi.single μ 1) • S μ z (u z) +
        χ z • fderiv ℝ (S μ) z (Pi.single μ 1) (u z)) := fun z hz => by
    simp only [transpose_eq, fderiv_smul_principal g F 𝒰 c h1 hz, B, S,
      LinearMap.coe_toContinuousLinearMap']
  have e2 : ∀ z ∈ 𝒰.region c, χ z • (zeroth g F 𝒰 c z (u z) +
      ∑ μ, principal g F 𝒰 c μ z (u' μ z)) = χ z • B z (u z) + ∑ μ, χ z • S μ z (u' μ z) :=
    fun z _ => by
      simp only [smul_add, Finset.smul_sum, B, S, LinearMap.coe_toContinuousLinearMap']
  have hz0 : ∀ z ∉ 𝒰.region c, χ z = 0 ∧ fderiv ℝ χ z = 0 := fun z hz =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hz (h3 h),
      fderiv_of_notMem_tsupport ℝ fun h => hz (h3 h)⟩
  rw [setIntegral_congr_fun hO.measurableSet e1, setIntegral_congr_fun hO.measurableSet e2,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hz0 z hz],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hz0 z hz],
    integral_sub i0 (integrable_finsetSum _ fun μ _ => i4 μ),
    integral_add i0 (integrable_finsetSum _ fun μ _ => i3 μ),
    integral_finsetSum _ fun μ _ => i4 μ, integral_finsetSum _ fun μ _ => i3 μ,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun μ _ => ?_)
  rw [integral_add (i1 μ) (i2 μ), hw]
  abel

/-- A pair of locally integrable functions is locally integrable. -/
theorem locallyIntegrableOn_prodMk {V V' : Type*} [NormedAddCommGroup V] [NormedAddCommGroup V']
    {O : Set Coord} {f : Coord → V} {f' : Coord → V'} (hf : LocallyIntegrableOn f O)
    (hf' : LocallyIntegrableOn f' O) : LocallyIntegrableOn (fun z => (f z, f' z)) O := by
  intro z hz
  obtain ⟨U, hU, h⟩ := hf z hz
  obtain ⟨U', hU', h'⟩ := hf' z hz
  exact ⟨U ∩ U', Filter.inter_mem hU hU',
    (h.mono_set inter_subset_left).prodMk (h'.mono_set inter_subset_right)⟩

/-- The weak gradients of two functions form one of the pair. -/
theorem isWeakGradientOn_prodMk {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] {O : Set Coord}
    {f : Coord → V} {f' : Coord → V'} {h : Fin 4 → Coord → V} {h' : Fin 4 → Coord → V'}
    (hf : IsWeakGradientOn O f h) (hf' : IsWeakGradientOn O f' h') (i : LocallyIntegrableOn f O)
    (i' : LocallyIntegrableOn f' O) (hi : ∀ μ, LocallyIntegrableOn (h μ) O)
    (hi' : ∀ μ, LocallyIntegrableOn (h' μ) O) :
    IsWeakGradientOn O (fun z => (f z, f' z)) fun μ z => (h μ z, h' μ z) := by
  intro χ h1 h2 h3 μ
  have hd : Continuous fun z => fderiv ℝ χ z (Pi.single μ 1) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs := (tsupport_fderiv_apply_subset ℝ (Pi.single μ 1)).trans h3
  simp only [Prod.smul_mk]
  rw [integral_pair (integrable_test_smul hd (h2.fderiv_apply ℝ _) hs i)
      (integrable_test_smul hd (h2.fderiv_apply ℝ _) hs i'),
    integral_pair (integrable_test_smul h1.continuous h2 h3 (hi μ))
      (integrable_test_smul h1.continuous h2 h3 (hi' μ)), Prod.neg_mk]
  exact Prod.ext (hf χ h1 h2 h3 μ) (hf' χ h1 h2 h3 μ)

/-- The components of an element of `y^λ H¹₀` in the charts. -/
def components (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) (z : Coord) :
    (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
  (z 3 ^ lam • (f.rep c z).1.1, z 3 ^ lam • (f.rep c z).2.1)

/-- **The kernel of the linearisation.** An element of `y^λ H¹₀` is a weak solution of the
linearised equations exactly when it lies in the kernel of the operator into `y^(λ-1) L²`. -/
theorem isKernelElement_iff {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}
    (hT : IsLinearisationOn g F T) (f : EdgeSobolev 𝒰 lam) :
    IsKernelElement g F 𝒰 lam (components f) ↔ T f = 0 := by
  have hO := 𝒰.isOpen_region
  obtain ⟨j, hj, hw1, hw2⟩ := f.2
  have hf1 : 𝒰.IsWeightedForm lam fun c z => (f.rep c z).1 :=
    hw1.congr fun c => (hj c).symm.mono fun z hz => congrArg Prod.fst hz
  have hf2 : 𝒰.IsWeightedForm lam fun c z => (f.rep c z).2 :=
    hw2.congr fun c => (hj c).symm.mono fun z hz => congrArg Prod.snd hz
  have m1 : ∀ c, MemLp (fun z => (f.rep c z).1) 2 (volume.restrict (𝒰.region c)) := fun c =>
    (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (Lp.memLp (f.1 c))
  have m2 : ∀ c, MemLp (fun z => (f.rep c z).2) 2 (volume.restrict (𝒰.region c)) := fun c =>
    (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (Lp.memLp (f.1 c))
  have l1 := fun c => Atlas.locallyIntegrableOn_unweight (lam := lam) (m1 c)
  have l2 := fun c => Atlas.locallyIntegrableOn_unweight (lam := lam) (m2 c)
  set D := fun c μ z =>
    ((unweight lam (z 3) (f.rep c z).1).2 μ, (unweight lam (z 3) (f.rep c z).2).2 μ)
  have hi : ∀ c, LocallyIntegrableOn (components f c) (𝒰.region c) := fun c =>
    locallyIntegrableOn_prodMk (l1 c).1 (l2 c).1
  have hi' : ∀ c μ, LocallyIntegrableOn (D c μ) (𝒰.region c) := fun c μ =>
    locallyIntegrableOn_prodMk ((l1 c).2 μ) ((l2 c).2 μ)
  have hg : ∀ c, IsWeakGradientOn (𝒰.region c) (components f c) (D c) := fun c =>
    isWeakGradientOn_prodMk (hf1.isWeakGradientOn (m1 c)) (hf2.isWeakGradientOn (m2 c)) (l1 c).1
      (l2 c).1 (l1 c).2 (l2 c).2
  set L := fun c z => zeroth g F 𝒰 c z (components f c z) + ∑ μ, principal g F 𝒰 c μ z (D c μ z)
  have hL : ∀ c z, linearization g F (𝒰.chart c) (𝒰.triv c) z
      (unweight lam (z 3) (f.rep c z).1, unweight lam (z 3) (f.rep c z).2) = L c z := fun c z =>
    linearization_eq c z _
  have key : T f = 0 ↔ ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c), L c z = 0 := by
    have hv : T f = 0 ↔ ∀ c, (T f).rep c =ᵐ[volume.restrict (𝒰.region c)] 0 :=
      ⟨fun h c => by
        have : (T f).1 c = 0 := congrArg (fun v : EdgeLebesgue 𝒰 (lam - 1) => v.1 c) h
        exact (Lp.eq_zero_iff_ae_eq_zero).1 this,
      fun h => Subtype.ext (funext fun c => (Lp.eq_zero_iff_ae_eq_zero).2 (h c))⟩
    refine hv.trans (forall_congr' fun c => ⟨fun h => ?_, fun h => ?_⟩)
    · filter_upwards [h, hT f c, ae_restrict_mem (hO c).measurableSet] with z h0 hz hzr
      rw [h0, hL] at hz
      exact (smul_eq_zero.1 hz.symm).resolve_left (Real.rpow_pos_of_pos hzr.2 _).ne'
    · filter_upwards [h, hT f c] with z h0 hz
      rw [hz, hL, h0, smul_zero, Pi.zero_apply]
  have hint := fun c χ h1 h2 h3 => integral_transpose_of_isWeakGradientOn (F := F) (g := g)
    (hg c) (hi c) (hi' c) (χ := χ) h1 h2 h3
  rw [key]
  constructor
  · intro h c
    have hloc : LocallyIntegrableOn (L c) (𝒰.region c) := by
      refine (locallyIntegrableOn_clm_apply (hO c) (contDiffOn_clm_apply.2 fun p =>
        contDiffOn_zeroth g F 𝒰 c p : ContDiffOn ℝ ∞ (fun z =>
          (zeroth g F 𝒰 c z).toContinuousLinearMap) _).continuousOn (hi c)).add ?_
      rw [locallyIntegrableOn_iff (hO c).isLocallyClosed]
      exact fun K hK hKc => integrable_finsetSum _ fun μ _ => (locallyIntegrableOn_clm_apply (hO c)
        (contDiffOn_principalMap g F 𝒰 c μ).continuousOn (hi' c μ)).integrableOn_compact_subset hK
          hKc
    refine (ae_restrict_iff' (hO c).measurableSet).2
      ((hO c).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun χ h1 h2 h3 => ?_)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝒰.region c) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun hx' => hx (h3 hx')], ← hint c χ h1 h2 h3]
    exact integral_smul_transpose g F 𝒰 lam c h h1 h2 h3
  · intro h
    have hm : ∀ c, MemLp (fun z => z 3 ^ (-lam) • components f c z) 2
        (volume.restrict (𝒰.region c)) := fun c => by
      let p : OneJet 𝔸 →L[ℝ] Fin 4 → 𝔸 := ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸)
      refine ((p.prodMap p).comp_memLp' (Lp.memLp (f.1 c))).ae_eq
        ((ae_restrict_iff' (hO c).measurableSet).2 (ae_of_all _ fun z hz => ?_))
      have h0 : z 3 ^ (-lam) * z 3 ^ lam = 1 := by
        rw [← Real.rpow_add hz.2, neg_add_cancel, Real.rpow_zero]
      simp only [components, Prod.smul_mk, smul_smul, h0, one_smul]
      rfl
    refine ⟨hm, fun c => ?_, fun c d => ?_, fun c η h1 h2 h3 => ?_⟩
    · filter_upwards [hf1.1 c, hf2.1 c] with z hz hz' ν
      exact ⟨Submodule.smul_mem _ _ (hz.1 ν), Submodule.smul_mem _ _ (hz'.1 ν)⟩
    · filter_upwards [hf1.2.2 c d, hf2.2.2 c d] with z hz hz' hd μ
      exact ⟨hz hd μ, hz' hd μ⟩
    · obtain ⟨n, C, θ, rfl, hθ⟩ := exists_sum_smul h1 h2 h3
      have hk := fun k => integrableOn_transpose g F 𝒰 lam c (hm c) (hθ k).1 (hθ k).2.1 (hθ k).2.2
      rw [setIntegral_congr_fun (hO c).measurableSet fun z hz =>
          transpose_sum g F 𝒰 c C (fun k => (hθ k).1) hz (components f c z),
        integral_finsetSum _ fun k _ => (C k).integrable_comp (hk k)]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [(C k).integral_comp_comm (hk k), hint c (θ k) (hθ k).1 (hθ k).2.1 (hθ k).2.2,
        integral_eq_zero_of_ae, map_zero]
      filter_upwards [h c] with z hz
      exact (congrArg _ hz).trans (smul_zero _)

end Checks.NahmPoleKernel

end
