/-
The universal equation of a family perturbed by finitely many fields.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Perturbation
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Proper
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Spanning
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations

/-!
# The universal equation

The perturbed equations, as equations in the point and in the coefficients together, have locally
compact zeros, and, completed by a multiple of the phase direction, an onto derivative wherever
the fields span, with Fredholm part along the points.

## Main results

* `SymmetricFamilyCount.exists_closedBall_isCompact`: the zeros near an unperturbed zero are
  compact.
* `SymmetricFamilyCount.surjective_fderiv_universal`,
  `SymmetricFamilyCount.isFredholm_fderiv_universal`:
  the derivative of the completed equation.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
open ContinuousLinearMap (IsFredholm)

namespace SymmetricFamilyCount

variable {D H G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [Group G] [MulAction G D] {ι : Type*} [Fintype ι]
  {j : D →L[ℝ] H} {J : H →L[ℝ] H} {U : G → H ≃ₗᵢ[ℝ] H} {Φ : ℝ × D → H} {W : Set (ℝ × D)}
  {ρ : ℝ → ℝ} {V : ι → D → H}

/-- The perturbed equation completed by a multiple `c` of the direction of the phases, as a
function of `((z, c), s)`. -/
def universal (j : D →L[ℝ] H) (J : H →L[ℝ] H) (Φ : ℝ × D → H) (ρ : ℝ → ℝ) (V : ι → D → H)
    (q : ((ℝ × D) × ℝ) × (ι → ℝ)) : H :=
  perturbed Φ ρ V q.2 q.1.1 + q.1.2 • J (j q.1.1.2)

theorem contDiffOn_universal (hΦ : ContDiffOn ℝ ∞ Φ W) (hρ : ContDiff ℝ ∞ ρ)
    (hV : ∀ i, IsPerturbationField j J U (V i)) :
    ContDiffOn ℝ ∞ (universal j J Φ ρ V) {q | q.1.1 ∈ W} := by
  refine ContDiffOn.add ?_ (ContDiff.contDiffOn ?_)
  · exact (contDiffOn_perturbed hΦ hρ hV).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun q hq => ⟨hq, trivial⟩
  · exact (contDiff_snd.comp contDiff_fst).smul
      ((J ∘L j).contDiff.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))

variable (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) (hρ : ContDiff ℝ ∞ ρ)
  (hV : ∀ i, IsPerturbationField j J U (V i))

include hW hΦ hρ hV in
/-- The derivative of the universal equation where the multiplier vanishes. -/
theorem fderiv_universal {z : ℝ × D} (hz : z ∈ W) (s : ι → ℝ) (k : (ℝ × D) × ℝ) (r : ι → ℝ) :
    fderiv ℝ (universal j J Φ ρ V) ((z, 0), s) (k, r) =
      spaceDeriv (perturbed Φ ρ V s) z k.1.2 + k.1.1 • timeDeriv (perturbed Φ ρ V s) z
        + k.2 • J (j z.2) + ρ z.1 • ∑ i, r i • V i z.2 := by
  have hq : (((z, (0 : ℝ)), s) : ((ℝ × D) × ℝ) × (ι → ℝ)) ∈ {q | q.1.1 ∈ W} := hz
  have hd : HasFDerivAt (universal j J Φ ρ V)
      (fderiv ℝ (universal j J Φ ρ V) ((z, 0), s)) ((z, 0), s) :=
    (((contDiffOn_universal hΦ hρ hV).contDiffAt
      ((hW.preimage (by fun_prop)).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hdz : DifferentiableAt ℝ Φ z :=
    (hΦ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have hp := hasFDerivAt_perturbed hρ hV s hdz.hasFDerivAt
  rw [← hp.differentiableAt.hasFDerivAt.unique hp] at hp
  -- along the points
  have h1 : HasFDerivAt (fun y : (ℝ × D) × ℝ => universal j J Φ ρ V (y, s))
      ((fderiv ℝ (universal j J Φ ρ V) ((z, 0), s)).comp (.inl ℝ ((ℝ × D) × ℝ) (ι → ℝ))) (z, 0) :=
    HasFDerivAt.comp ((z, 0) : (ℝ × D) × ℝ) (f := fun y => (y, s)) hd
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (z, (0 : ℝ)) s)
  have h2 : HasFDerivAt (fun y : (ℝ × D) × ℝ => universal j J Φ ρ V (y, s)) _ (z, 0) :=
    (HasFDerivAt.comp ((z, 0) : (ℝ × D) × ℝ) (f := Prod.fst) hp hasFDerivAt_fst).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((z, 0) : (ℝ × D) × ℝ))).smul
        ((J ∘L j ∘L .snd ℝ ℝ D ∘L .fst ℝ (ℝ × D) ℝ).hasFDerivAt (x := (z, 0))))
  -- along the coefficients
  have h3 : HasFDerivAt (fun t : ι → ℝ => universal j J Φ ρ V ((z, 0), t))
      ((fderiv ℝ (universal j J Φ ρ V) ((z, 0), s)).comp (.inr ℝ ((ℝ × D) × ℝ) (ι → ℝ))) s :=
    HasFDerivAt.comp s (f := fun t => ((z, (0 : ℝ)), t)) hd
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (z, (0 : ℝ)) s)
  have h4 : HasFDerivAt (fun t : ι → ℝ => universal j J Φ ρ V ((z, 0), t)) _ s :=
    (((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt (x := s)).smul_const
        (V i z.2)).const_smul (ρ z.1)).const_add (Φ z)).add_const ((0 : ℝ) • J (j z.2))
  have e1 := congrArg (fun L : (ℝ × D) × ℝ →L[ℝ] H => L k) (h1.unique h2)
  have e2 := congrArg (fun L : (ι → ℝ) →L[ℝ] H => L r) (h3.unique h4)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at e1 e2
  rw [show ((k, r) : ((ℝ × D) × ℝ) × (ι → ℝ)) = (k, 0) + (0, r) by simp, map_add, e1, e2]
  simp [← fderiv_apply_eq]

include hW hΦ hρ hV in
/-- Where the fields span and the cut-off does not vanish the derivative is onto. -/
theorem surjective_fderiv_universal {z : ℝ × D} (hz : z ∈ W) (s : ι → ℝ) (hρz : ρ z.1 ≠ 0)
    (hspan : IsSpanning (spaceDeriv (perturbed Φ ρ V s) z) (J (j z.2)) fun i => V i z.2) :
    Function.Surjective (fderiv ℝ (universal j J Φ ρ V) ((z, 0), s)) := by
  intro y
  obtain ⟨w, c, r, hw⟩ := isSpanning_iff.1 hspan y
  refine ⟨((((0 : ℝ), w), c), (ρ z.1)⁻¹ • r), ?_⟩
  rw [fderiv_universal hW hΦ hρ hV hz, ← hw]
  simp only [zero_smul, add_zero, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    smul_inv_smul₀ hρz]

variable [CompleteSpace D] [CompleteSpace H]

include hW hΦ hρ hV in
/-- Along the points the derivative is Fredholm. -/
theorem isFredholm_fderiv_universal {z : ℝ × D} (hz : z ∈ W) (s : ι → ℝ)
    (hcr : SpectralFlow.CompactResolvent j (spaceDeriv Φ z)) :
    IsFredholm ((fderiv ℝ (universal j J Φ ρ V) ((z, 0), s)).comp
      (.inl ℝ ((ℝ × D) × ℝ) (ι → ℝ))) := by
  have hA := compactResolvent_perturbed hρ hV s
    ((hΦ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)) hcr
  set R : ℝ × ℝ →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (J (j z.2))
      + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (timeDeriv (perturbed Φ ρ V s) z)
  let L : ((ℝ × D) × ℝ) ≃ₗ[ℝ] D × ℝ × ℝ :=
    { toFun := fun k => (k.1.2, k.2, k.1.1)
      invFun := fun p => ((p.2.2, p.1), p.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : ((ℝ × D) × ℝ) ≃L[ℝ] D × ℝ × ℝ :=
    { L with
      continuous_toFun := (continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
      continuous_invFun := ((continuous_snd.comp continuous_snd).prodMk continuous_fst).prodMk
        (continuous_fst.comp continuous_snd) }
  have h := (FloerAnalysis.isFredholm_equiv_comp (isFredholm_coprod hA R) e
    (ContinuousLinearEquiv.refl ℝ H)).1
  have heq : (fderiv ℝ (universal j J Φ ρ V) ((z, 0), s)).comp (.inl ℝ ((ℝ × D) × ℝ) (ι → ℝ)) =
      ((ContinuousLinearEquiv.refl ℝ H : H →L[ℝ] H) ∘L
        (spaceDeriv (perturbed Φ ρ V s) z ∘L .fst ℝ D (ℝ × ℝ) + R ∘L .snd ℝ D (ℝ × ℝ)) ∘L
          (e : (ℝ × D) × ℝ →L[ℝ] D × ℝ × ℝ)) := by
    refine ContinuousLinearMap.ext fun k => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      fderiv_universal hW hΦ hρ hV hz, Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero,
      add_zero]
    show _ = spaceDeriv (perturbed Φ ρ V s) z k.1.2
      + (k.2 • J (j z.2) + k.1.1 • timeDeriv (perturbed Φ ρ V s) z)
    abel
  rw [heq]
  exact h

include hW hΦ hρ hV in
/-- **The zeros near an unperturbed zero form a compact set.** -/
theorem exists_closedBall_isCompact {z : ℝ × D} (hz : z ∈ W)
    (hcr : SpectralFlow.CompactResolvent j (spaceDeriv Φ z)) :
    ∃ r > 0, closedBall ((z, 0) : (ℝ × D) × (ι → ℝ)) r ⊆ W ×ˢ univ ∧
      IsCompact (closedBall ((z, 0) : (ℝ × D) × (ι → ℝ)) r ∩
        (fun q => perturbed Φ ρ V q.2 q.1) ⁻¹' {0}) := by
  set Ψ : (ℝ × D) × (ι → ℝ) → H := fun q => perturbed Φ ρ V q.2 q.1
  have hWs : W ×ˢ (univ : Set (ι → ℝ)) ∈ 𝓝 ((z, 0) : (ℝ × D) × (ι → ℝ)) :=
    (hW.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩
  have hΨ : HasStrictFDerivAt Ψ (fderiv ℝ Ψ (z, 0)) (z, 0) :=
    ((contDiffOn_perturbed hΦ hρ hV).contDiffAt hWs).hasStrictFDerivAt (by simp)
  have hres : ∀ w : D, fderiv ℝ Ψ (z, 0) ((0, w), 0) = spaceDeriv Φ z w := fun w => by
    have h1 := HasFDerivAt.comp z (f := fun y => (y, (0 : ι → ℝ))) hΨ.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ι → ℝ))
    have h2 := ((hΦ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun y => perturbed_zero y))
    simpa [spaceDeriv] using congrArg (fun L : ℝ × D →L[ℝ] H => L (0, w)) h3
  obtain ⟨C, hC0, hC⟩ := hcr.exists_norm_le
  let Q : (ℝ × D) × (ι → ℝ) →L[ℝ] (ℝ × (ι → ℝ)) × H :=
    .inl ℝ (ℝ × (ι → ℝ)) H ∘L ((ContinuousLinearMap.fst ℝ ℝ D ∘L .fst ℝ (ℝ × D) (ι → ℝ)).prod
        (.snd ℝ (ℝ × D) (ι → ℝ)))
      + .inr ℝ (ℝ × (ι → ℝ)) H ∘L j ∘L .snd ℝ ℝ D ∘L .fst ℝ (ℝ × D) (ι → ℝ)
  have hQ : IsCompactOperator Q :=
    ((isCompactOperator_of_locallyCompactSpace_rng
      (.inl ℝ (ℝ × (ι → ℝ)) H : ℝ × (ι → ℝ) →L[ℝ] (ℝ × (ι → ℝ)) × H)).comp_clm _).add
      ((hcr.isCompactOperator.comp_clm
        (ContinuousLinearMap.snd ℝ ℝ D ∘L .fst ℝ (ℝ × D) (ι → ℝ))).clm_comp
          (.inr ℝ (ℝ × (ι → ℝ)) H))
  set M := ‖fderiv ℝ Ψ ((z, 0) : (ℝ × D) × (ι → ℝ))‖
  refine exists_isCompact_zeros hΨ hQ (C := C + C * M + C + 1) (by positivity) (fun p => ?_) hWs
    (contDiffOn_perturbed hΦ hρ hV).continuousOn
  obtain ⟨⟨τ, w⟩, r⟩ := p
  have hQp : Q ((τ, w), r) = ((τ, r), j w) := by simp [Q]
  rw [hQp]
  have hsplit : fderiv ℝ Ψ (z, 0) ((τ, w), r) =
      spaceDeriv Φ z w + fderiv ℝ Ψ (z, 0) ((τ, 0), r) := by
    rw [← hres, ← map_add]
    simp
  have h1 : ‖((τ, (0 : D)), r)‖ ≤ ‖((τ, r), j w)‖ := by
    simp only [Prod.norm_mk, norm_zero, max_le_iff]
    exact ⟨⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left
      ((norm_nonneg τ).trans (le_max_left _ _))⟩, le_max_of_le_left (le_max_right _ _)⟩
  have hτ : ‖τ‖ ≤ ‖((τ, r), j w)‖ := le_max_of_le_left (le_max_left _ _)
  have hr : ‖r‖ ≤ ‖((τ, r), j w)‖ := le_max_of_le_left (le_max_right _ _)
  have hjw : ‖j w‖ ≤ ‖((τ, r), j w)‖ := le_max_right _ _
  have h2 : ‖fderiv ℝ Ψ (z, 0) ((τ, 0), r)‖ ≤ M * ‖((τ, r), j w)‖ :=
    ((fderiv ℝ Ψ (z, 0)).le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  set N := ‖((τ, r), j w)‖
  set L := ‖fderiv ℝ Ψ (z, 0) ((τ, w), r)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hL : 0 ≤ L := norm_nonneg _
  have hw : ‖w‖ ≤ C * (L + M * N + N) := by
    refine (hC w).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hjw) hC0)
    have : spaceDeriv Φ z w = fderiv ℝ Ψ (z, 0) ((τ, w), r) - fderiv ℝ Ψ (z, 0) ((τ, 0), r) := by
      rw [hsplit, add_sub_cancel_right]
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h2)
  have hM : 0 ≤ M := norm_nonneg _
  simp only [Prod.norm_mk, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [mul_nonneg hC0 hM, mul_nonneg (mul_nonneg hC0 hM) hL,
    mul_nonneg hC0 hL, mul_nonneg hC0 hN, mul_nonneg (mul_nonneg hC0 hM) hN]

end SymmetricFamilyCount
