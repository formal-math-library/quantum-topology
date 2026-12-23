/-
An embedding which fixes a hypersurface pointwise, and keeps its sides, agrees near a compact
part of it with the end of a compactly supported family of diffeomorphisms starting at the
identity.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Canon.Lemmas.Analysis.CompactFamilyBijective
import Canon.Lemmas.Analysis.LogCutoff

/-!
# Interpolation normal to a hypersurface

Let `h` be smooth on an open set `U`, fix the points where the smooth function `f` vanishes, have
positive Jacobian there, and satisfy `‖h q - q‖ ≤ c |f q|` near each of them.  The family
`p + s η(p) β(f p) (h p - p)`, with a cut-off `η` and a logarithmic cut-off `β`, has invertible
differential, as its derivative is a convex combination of the identity and that of `h` up to an
error of the size of `|f| |β'(f)|`, which is small.

## Main results

* `LinearMap.det_id_add_smulRight`: the determinant of the identity plus a map of rank one.
* `NormalInterpolation.eventually_norm_sub_le`: the bound, from a retraction onto the
  hypersurface.
* `NormalInterpolation.exists_family`: the family.
-/

open Set Filter Metric
open scoped Topology ContDiff Manifold

/-- The determinant of the identity plus a map of rank one. -/
theorem LinearMap.det_id_add_smulRight {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module.Finite ℝ F] (u : F →ₗ[ℝ] ℝ) (w : F) :
    LinearMap.det (LinearMap.id + u.smulRight w) = 1 + u w := by
  classical
  let b := Module.finBasis ℝ F
  have e : LinearMap.toMatrix b b (LinearMap.id + u.smulRight w) =
      1 + Matrix.replicateCol Unit (b.repr w) * Matrix.replicateRow Unit (fun j => u (b j)) := by
    rw [map_add, LinearMap.toMatrix_id]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [← LinearMap.det_toMatrix b, e, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  conv_rhs => rw [← b.sum_repr w, map_sum]
  simp [dotProduct, mul_comm]

namespace NormalInterpolation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Set F} {h : F → F} {f : F → ℝ}

omit [FiniteDimensional ℝ F] in
/-- A map which fixes the hypersurface moves a point by at most a multiple of its distance from
it, measured along a retraction. -/
theorem eventually_norm_sub_le {p : F} (hh : ContDiffAt ℝ 1 h p) {π : F → F} {c : ℝ}
    (hπc : ContinuousAt π p) (hπp : π p = p)
    (hπ : ∀ᶠ q in 𝓝 p, h (π q) = π q ∧ ‖q - π q‖ ≤ c * |f q|) :
    ∃ C, ∀ᶠ q in 𝓝 p, ‖h q - q‖ ≤ C * |f q| := by
  obtain ⟨K, t, ht, hK⟩ := (hh.sub contDiffAt_id).exists_lipschitzOnWith
  refine ⟨K * c, ?_⟩
  filter_upwards [ht, hπc.preimage_mem_nhds (hπp.symm ▸ ht), hπ] with q hq hπq hq'
  have h1 := hK.norm_sub_le hq hπq
  simp only [id_eq, hq'.1, sub_self, sub_zero] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hq'.2 K.2

omit [FiniteDimensional ℝ F] in
/-- At a point of the hypersurface the derivative of `h - id` is bounded by that of `f`. -/
theorem norm_fderiv_sub_le {p : F} (hh : DifferentiableAt ℝ h p) (hf : DifferentiableAt ℝ f p)
    (hp : h p = p) (hfp : f p = 0) {C : ℝ} (hC : ∀ᶠ q in 𝓝 p, ‖h q - q‖ ≤ C * |f q|) (w : F) :
    ‖(fderiv ℝ h p - ContinuousLinearMap.id ℝ F) w‖ ≤ C * |fderiv ℝ f p w| := by
  have h0 : HasFDerivAt (fun q => h q - q) (fderiv ℝ h p - ContinuousLinearMap.id ℝ F) p :=
    hh.hasFDerivAt.sub (hasFDerivAt_id p)
  have hl : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using h0) hl
  have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf.hasFDerivAt) hl
  rw [hasDerivAt_iff_tendsto_slope] at h1 h2
  refine le_of_tendsto_of_tendsto h1.norm (h2.abs.const_mul C) ?_
  have hc : Tendsto (fun t : ℝ => p + t • w) (𝓝[≠] 0) (𝓝 p) := by
    have : ContinuousAt (fun t : ℝ => p + t • w) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually hC] with t ht
  simp only [slope_def_module, Function.comp_apply, sub_zero, zero_smul, add_zero, hp, hfp,
    sub_self, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

/-- Between the identity and the derivative of `h` at a point of the hypersurface all convex
combinations have positive determinant. -/
theorem det_pos_of_norm_le {A : F →L[ℝ] F} {u : F →L[ℝ] ℝ} {C : ℝ}
    (hA : ∀ w, ‖(A - ContinuousLinearMap.id ℝ F) w‖ ≤ C * |u w|) (hdet : 0 < A.det) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (ContinuousLinearMap.id ℝ F + t • (A - ContinuousLinearMap.id ℝ F)).det := by
  set G := A - ContinuousLinearMap.id ℝ F with hG
  obtain ⟨v, hv⟩ : ∃ v : F, ∀ w, G w = u w • v := by
    by_cases hu : ∀ w, u w = 0
    · exact ⟨0, fun w => by simpa [hu w] using hA w⟩
    · push Not at hu
      obtain ⟨w₀, hw₀⟩ := hu
      refine ⟨(u w₀)⁻¹ • G w₀, fun w => ?_⟩
      have h0 : u (w - (u w / u w₀) • w₀) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₀, sub_self]
      have h1 := hA (w - (u w / u w₀) • w₀)
      rw [h0, abs_zero, mul_zero, norm_le_zero_iff, map_sub, map_smul, sub_eq_zero] at h1
      rw [h1, smul_smul, div_eq_mul_inv]
  have hform : ∀ r : ℝ, (ContinuousLinearMap.id ℝ F + r • G).det = 1 + r * u v := fun r => by
    have e : (↑(ContinuousLinearMap.id ℝ F + r • G) : F →ₗ[ℝ] F) =
        LinearMap.id + (u : F →ₗ[ℝ] ℝ).smulRight (r • v) := by
      ext w
      simp [hv, smul_comm r]
    rw [ContinuousLinearMap.det, e, LinearMap.det_id_add_smulRight]
    simp
  have h1 := hform 1
  rw [one_smul, hG, add_sub_cancel] at h1
  rw [hform t]
  rcases le_total 0 (u v) with huv | huv <;> nlinarith [ht.1, ht.2]

/-- **The interpolating family.**  If `h` fixes the zeros of `f` in `U`, has positive Jacobian
there and moves the points near them by at most a multiple of `|f|`, then for every compact set
`K` of zeros in `U` a family of bijections with positive Jacobian, supported in a compact subset
of `U` and fixing the points which `h` fixes, runs from the identity to a map which equals `h`
near `K`. -/
theorem exists_family (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hf : ContDiffOn ℝ ∞ f U)
    (hid : ∀ p ∈ U, f p = 0 → h p = p) (hdet : ∀ p ∈ U, f p = 0 → 0 < (fderiv ℝ h p).det)
    (hbd : ∀ p ∈ U, f p = 0 → ∃ C, ∀ᶠ q in 𝓝 p, ‖h q - q‖ ≤ C * |f q|)
    {K : Set F} (hK : IsCompact K) (hKU : K ⊆ U) (hfK : ∀ p ∈ K, f p = 0) :
    ∃ (Φ : ℝ → F → F) (C : Set F), ContDiff ℝ ∞ (fun q : ℝ × F => Φ q.1 q.2) ∧
      (∀ p, Φ 0 p = p) ∧ IsCompact C ∧ C ⊆ U ∧ (∀ s p, p ∉ C → Φ s p = p) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Function.Bijective (Φ s) ∧ ∀ p, 0 < (fderiv ℝ (Φ s) p).det) ∧
      (∀ s, ∀ p ∈ U, h p = p → Φ s p = p) ∧ ∀ᶠ p in 𝓝ˢ K, Φ 1 p = h p := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨S, hSc, hKS, hSU⟩ := exists_compact_between hK hU hKU
  obtain ⟨η, hη1, hη0, hηI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, F)
    (n := (⊤ : ℕ∞)) hK.isClosed hKS
  have hηc : ContDiff ℝ ∞ (η : F → ℝ) := contMDiff_iff_contDiff.1 η.contMDiff
  have hhd : ∀ p ∈ U, DifferentiableAt ℝ h p := fun p hp =>
    (hh.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hfd : ∀ p ∈ U, DifferentiableAt ℝ f p := fun p hp =>
    (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  set g : F → F := fun p => h p - p with hg
  -- one constant for the bound on all of `S`
  have hloc : ∀ p ∈ S, ∃ C, ∀ᶠ q in 𝓝 p, ‖g q‖ ≤ C * |f q| := fun p hp => by
    by_cases h0 : f p = 0
    · exact hbd p (hSU hp) h0
    refine ⟨(‖g p‖ + 1) / (|f p| / 2), ?_⟩
    have hgc : ContinuousAt g p := (hhd p (hSU hp)).continuousAt.sub continuousAt_id
    have hp2 : 0 < |f p| := abs_pos.2 h0
    filter_upwards [hgc.norm.eventually (Iio_mem_nhds (show ‖g p‖ < ‖g p‖ + 1 by linarith)),
      (hfd p (hSU hp)).continuousAt.abs.eventually
        (Ioi_mem_nhds (show |f p| / 2 < |f p| by linarith))] with q h1 h2
    calc ‖g q‖ ≤ ‖g p‖ + 1 := le_of_lt h1
      _ = (‖g p‖ + 1) / (|f p| / 2) * (|f p| / 2) := (div_mul_cancel₀ _ (by linarith)).symm
      _ ≤ (‖g p‖ + 1) / (|f p| / 2) * |f q| :=
        mul_le_mul_of_nonneg_left (le_of_lt h2) (by positivity)
  obtain ⟨C₀, hC₀, hC₀b⟩ : ∃ C, 0 ≤ C ∧ ∀ q ∈ S, ‖g q‖ ≤ C * |f q| := by
    choose! C hC using hloc
    obtain ⟨T, hT, hcov⟩ := hSc.elim_nhds_subcover (fun p => {q | ‖g q‖ ≤ C p * |f q|})
      fun p hp => hC p hp
    refine ⟨∑ p ∈ T, |C p|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun q hq => ?_⟩
    obtain ⟨p, hp, hq'⟩ := mem_iUnion₂.1 (hcov hq)
    refine (show ‖g q‖ ≤ C p * |f q| from hq').trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) hp)
  -- small errors keep the determinant positive
  set Q : ℝ × F × (F →L[ℝ] F) → ℝ := fun z => (ContinuousLinearMap.id ℝ F +
    z.1 • (fderiv ℝ h z.2.1 - ContinuousLinearMap.id ℝ F) + z.2.2).det with hQ
  obtain ⟨δ, hδ, hδ1, hpos⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, ∀ E : F →L[ℝ] F,
      |f p| ≤ δ → ‖E‖ ≤ δ → 0 < Q (t, p, E) := by
    set B := Icc (0 : ℝ) 1 ×ˢ (S ×ˢ closedBall (0 : F →L[ℝ] F) 1) with hB
    have hQc : ContinuousOn Q B := by
      refine (ContinuousLinearMap.continuous_det).comp_continuousOn ?_
      have h1 : ContinuousOn (fun z : ℝ × F × (F →L[ℝ] F) => fderiv ℝ h z.2.1) B :=
        (hh.continuousOn_fderiv_of_isOpen hU (by simp)).comp
          (continuous_fst.comp continuous_snd).continuousOn fun z hz => hSU hz.2.1
      exact (continuousOn_const.add (continuous_fst.continuousOn.smul
        (h1.sub continuousOn_const))).add (continuous_snd.comp continuous_snd).continuousOn
    have hBc : IsCompact B := isCompact_Icc.prod (hSc.prod (isCompact_closedBall _ _))
    have hbad : IsCompact (B ∩ Q ⁻¹' Iic 0) :=
      hBc.of_isClosed_subset (hQc.preimage_isClosed_of_isClosed hBc.isClosed isClosed_Iic)
        inter_subset_left
    rcases (B ∩ Q ⁻¹' Iic 0).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, le_rfl, fun t ht p hp E _ hE => not_le.1 fun hle =>
        (eq_empty_iff_forall_notMem.1 h0 (t, p, E)) ⟨⟨ht, hp, mem_closedBall_zero_iff.2 hE⟩, hle⟩⟩
    · have hf' : ContinuousOn (fun z : ℝ × F × (F →L[ℝ] F) => f z.2.1) (B ∩ Q ⁻¹' Iic 0) :=
        hf.continuousOn.comp (continuous_fst.comp continuous_snd).continuousOn
          fun z hz => hSU hz.1.2.1
      have hm : ContinuousOn (fun z : ℝ × F × (F →L[ℝ] F) => max |f z.2.1| ‖z.2.2‖)
          (B ∩ Q ⁻¹' Iic 0) :=
        hf'.abs.sup (continuous_snd.comp continuous_snd).norm.continuousOn
      obtain ⟨z, hz, hmin⟩ := hbad.exists_isMinOn h0 hm
      have hzpos : 0 < max |f z.2.1| ‖z.2.2‖ := by
        refine lt_of_le_of_ne ((abs_nonneg _).trans (le_max_left _ _)) fun h' => ?_
        obtain ⟨t, p, E⟩ := z
        have hfp : f p = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans h'.symm.le)
        have hE : E = 0 := norm_le_zero_iff.1 ((le_max_right _ _).trans h'.symm.le)
        obtain ⟨C, hC⟩ := hbd p (hSU hz.1.2.1) hfp
        have := det_pos_of_norm_le (fun w => norm_fderiv_sub_le (hhd p (hSU hz.1.2.1))
          (hfd p (hSU hz.1.2.1)) (hid p (hSU hz.1.2.1) hfp) hfp hC w)
          (hdet p (hSU hz.1.2.1) hfp) hz.1.1
        have hle : Q (t, p, E) ≤ 0 := hz.2
        simp only [hQ, hE, add_zero] at hle
        linarith
      refine ⟨min 1 (max |f z.2.1| ‖z.2.2‖ / 2), lt_min one_pos (by linarith),
        min_le_left _ _, fun t ht p hp E hfp hE => not_le.1 fun hle => ?_⟩
      have hin : (t, p, E) ∈ B ∩ Q ⁻¹' Iic 0 :=
        ⟨⟨ht, hp, mem_closedBall_zero_iff.2 (hE.trans (min_le_left _ _))⟩, hle⟩
      have h1 : max |f z.2.1| ‖z.2.2‖ ≤ max |f p| ‖E‖ := hmin hin
      have h2 : max |f p| ‖E‖ ≤ max |f z.2.1| ‖z.2.2‖ / 2 :=
        max_le (hfp.trans (min_le_right _ _)) (hE.trans (min_le_right _ _))
      linarith
  -- bounds for the derivatives of `f` and of the cut-off
  obtain ⟨M₁, hM₁⟩ := hSc.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hSU)
  obtain ⟨M₂, hM₂⟩ := hSc.exists_bound_of_continuousOn
    ((hηc.continuous_fderiv (by simp)).continuousOn (s := S))
  set M := C₀ * (|M₁| + |M₂|) + 1 with hM
  have hM0 : 0 < M := by positivity
  set a := δ / M with ha
  have ha0 : 0 < a := div_pos hδ hM0
  obtain ⟨ε, w, hε, hεσ, hwc, hwI, hw1, hw0, hws⟩ :=
    exists_logCutoff (η := a) (σ := min δ a) ha0 (lt_min hδ ha0)
  set β : ℝ → ℝ := fun x => w x * w (-x) with hβ
  have hβc : ContDiff ℝ ∞ β := hwc.mul (hwc.comp contDiff_neg)
  have hβI : ∀ x, β x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (hwI x).1 (hwI _).1, mul_le_one₀ (hwI x).2 (hwI _).1 (hwI _).2⟩
  have hβ0 : ∀ x, min δ a ≤ |x| → β x = 0 := fun x hx => by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      simp [hβ, hw0 x hx]
    · rw [abs_of_nonpos h0] at hx
      simp [hβ, hw0 (-x) hx]
  have hβd : ∀ x, |x| * |deriv β x| ≤ a := by
    intro x
    have hd : deriv β x = deriv w x * w (-x) - w x * deriv w (-x) := by
      have h1 := (hwc.differentiable (by simp) x).hasDerivAt
      have h2 := ((hwc.differentiable (by simp) (-x)).hasDerivAt.scomp x (hasDerivAt_neg x))
      simpa [hβ, Function.comp_def, Pi.mul_def, sub_eq_add_neg] using (h1.mul h2).deriv
    have key : ∀ y, 0 ≤ y → deriv w (-y) = 0 ∧ |y * deriv w y| ≤ a := fun y hy => by
      refine ⟨?_, abs_le.2 ⟨(hws y hy).1, (hws y hy).2.trans ha0.le⟩⟩
      have : w =ᶠ[𝓝 (-y)] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show -y < ε by linarith)] with z hz using hw1 z (le_of_lt hz)
      rw [this.deriv_eq, deriv_const]
    rcases le_total 0 x with h0 | h0
    · obtain ⟨k1, k2⟩ := key x h0
      rw [hd, k1, mul_zero, sub_zero, abs_of_nonneg h0, abs_mul, abs_of_nonneg (hwI (-x)).1,
        ← mul_assoc]
      rw [abs_mul, abs_of_nonneg h0] at k2
      exact (mul_le_of_le_one_right (by positivity) (hwI _).2).trans k2
    · obtain ⟨k1, k2⟩ := key (-x) (neg_nonneg.2 h0)
      rw [neg_neg] at k1
      rw [hd, k1, zero_mul, zero_sub, abs_neg, abs_of_nonpos h0, abs_mul,
        abs_of_nonneg (hwI x).1, mul_left_comm]
      rw [abs_mul, abs_of_nonneg (neg_nonneg.2 h0)] at k2
      exact (mul_le_of_le_one_left (mul_nonneg (neg_nonneg.2 h0) (abs_nonneg _)) (hwI _).2).trans k2
  -- the family
  have hg' : ∀ p ∈ U, HasFDerivAt g (fderiv ℝ h p - ContinuousLinearMap.id ℝ F) p := fun p hp =>
    (hhd p hp).hasFDerivAt.sub (hasFDerivAt_id p)
  set c : F → ℝ := fun p => η p * β (f p) with hc
  have hc0 : ∀ p, p ∉ S → c p = 0 := fun p hp => by simp [hc, hη0 p hp]
  set Φ : ℝ → F → F := fun s p => p + (s * c p) • g p with hΦ
  have hΦfix : ∀ s p, p ∉ S → Φ s p = p := fun s p hp => by simp [hΦ, hc0 p hp]
  have hΦc : ContDiff ℝ ∞ fun q : ℝ × F => Φ q.1 q.2 := contDiff_iff_contDiffAt.2 fun ⟨s, p⟩ => by
    by_cases hp : p ∈ U
    · have h1 : ContDiffAt ℝ ∞ c p :=
        hηc.contDiffAt.mul (hβc.contDiffAt.comp p (hf.contDiffAt (hU.mem_nhds hp)))
      have h2 : ContDiffAt ℝ ∞ g p := (hh.contDiffAt (hU.mem_nhds hp)).sub contDiffAt_id
      exact contDiffAt_snd.add ((contDiffAt_fst.mul (h1.comp (s, p) contDiffAt_snd)).smul
        (h2.comp (s, p) contDiffAt_snd))
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (s, p))
        (hSc.isClosed.isOpen_compl.mem_nhds fun h' => hp (hSU h'))] with q hq
      exact hΦfix q.1 q.2 hq
  have hΦdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, 0 < (fderiv ℝ (Φ s) p).det := by
    intro s hs p
    by_cases hp : p ∈ S
    · have hpU := hSU hp
      have hcd : HasFDerivAt c (η p • (deriv β (f p) • fderiv ℝ f p) +
          β (f p) • fderiv ℝ (η : F → ℝ) p) p :=
        (hηc.differentiable (by simp) p).hasFDerivAt.mul
          ((hβc.differentiable (by simp) (f p)).hasDerivAt.comp_hasFDerivAt p
            (hfd p hpU).hasFDerivAt)
      set G := η p • (deriv β (f p) • fderiv ℝ f p) + β (f p) • fderiv ℝ (η : F → ℝ) p with hG
      have hd : HasFDerivAt (Φ s) (ContinuousLinearMap.id ℝ F + ((s * c p) •
          (fderiv ℝ h p - ContinuousLinearMap.id ℝ F) + (s • G).smulRight (g p))) p :=
        (hasFDerivAt_id p).add ((hcd.const_mul s).smul (hg' p hpU))
      rw [hd.fderiv, ← add_assoc]
      have hcI : c p ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (hηI p).1 (hβI _).1,
        mul_le_one₀ (hηI p).2 (hβI _).1 (hβI _).2⟩
      by_cases hfp : |f p| < min δ a
      · refine hpos (s * c p) ⟨mul_nonneg hs.1 hcI.1, mul_le_one₀ hs.2 hcI.1 hcI.2⟩ p hp _
          (le_of_lt (hfp.trans_le (min_le_left _ _))) ?_
        calc ‖(s • G).smulRight (g p)‖ = |s| * ‖G‖ * ‖g p‖ := by
              rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * (|deriv β (f p)| * |M₁| + |M₂|) * (C₀ * |f p|) := by
              refine mul_le_mul (mul_le_mul (abs_le.2 ⟨by linarith [hs.1], hs.2⟩) ?_
                (norm_nonneg _) zero_le_one) (hC₀b p hp) (norm_nonneg _) (by positivity)
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (hηI p).1]
                exact (mul_le_of_le_one_left (by positivity) (hηI p).2).trans
                  (mul_le_mul_of_nonneg_left ((hM₁ p hp).trans (le_abs_self _)) (abs_nonneg _))
              · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβI _).1]
                exact (mul_le_of_le_one_left (norm_nonneg _) (hβI _).2).trans
                  ((hM₂ p hp).trans (le_abs_self _))
          _ = C₀ * (|f p| * |deriv β (f p)| * |M₁| + |f p| * |M₂|) := by ring
          _ ≤ C₀ * (a * |M₁| + a * |M₂|) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₀
              · exact mul_le_mul_of_nonneg_right (hβd _) (abs_nonneg _)
              · exact mul_le_mul_of_nonneg_right (hfp.le.trans (min_le_right _ _)) (abs_nonneg _)
          _ ≤ δ := by
              have hδM : a * M = δ := div_mul_cancel₀ _ hM0.ne'
              rw [hM] at hδM
              nlinarith
      · rw [not_lt] at hfp
        have hb0 : β (f p) = 0 := hβ0 _ hfp
        have hb1 : deriv β (f p) = 0 :=
          IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by rw [hb0]; exact (hβI x).1)
        rw [hG, hc]
        simp [hb0, hb1, ContinuousLinearMap.det]
    · have h1 : Φ s =ᶠ[𝓝 p] id := by
        filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hp] with q hq using hΦfix s q hq
      rw [h1.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
  have hΦ0 : ∀ p, Φ 0 p = p := fun p => by simp [hΦ]
  refine ⟨Φ, S, hΦc, hΦ0, hSc, hSU, hΦfix, fun s hs => ⟨CompactFamily.bijective hΦc hSc hΦfix hΦ0
    (fun u hu p => (hΦdet u hu p).ne') hs, hΦdet s hs⟩, fun s p _ hp => by simp [hΦ, hg, hp], ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  intro p hp
  filter_upwards [hη1.filter_mono (nhds_le_nhdsSet hp),
    (hfd p (hKU hp)).continuousAt.abs.eventually (Iio_mem_nhds
      (show |f p| < ε by rw [hfK p hp, abs_zero]; exact hε))] with q hq1 hq2
  have hβ1 : β (f q) = 1 := by
    have := abs_lt.1 (show |f q| < ε from hq2)
    simp [hβ, hw1 _ this.2.le, hw1 (-f q) (by linarith)]
  simp [hΦ, hc, hg, hq1, hβ1]

end NormalInterpolation
