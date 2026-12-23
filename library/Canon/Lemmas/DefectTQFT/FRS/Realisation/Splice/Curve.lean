/-
Two curves that overlap, made one.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Joining overlapping curves

Two regular curves in a manifold, the second through all points of a piece of the first with
positive multiples of its velocities, are parts of one: the time of the second is a smooth
increasing function of that of the first, and continues to a change of time up to the end of the
second.

## Main results

* `DefectTQFT.FRS.contDiffAt_of_comp_eventuallyEq`: a continuous change of time between smooth
  curves is smooth.
* `DefectTQFT.FRS.exists_time`: the time of one curve along another.
* `DefectTQFT.FRS.exists_joinTime`: the changes of time which join two curves.
-/

open Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity after a change of time. -/
theorem mfderivWithin_comp_time {γ : ℝ → M} {r : ℝ → ℝ} {S T : Set ℝ} {τ : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ T (r τ)) (hr : DifferentiableWithinAt ℝ r S τ)
    (hS : UniqueDiffWithinAt ℝ S τ) (hmaps : MapsTo r S T) :
    (mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ r) S τ (1 : ℝ) : E) =
      derivWithin r S τ • (mfderivWithin 𝓘(ℝ, ℝ) I γ T (r τ) (1 : ℝ) : E) := by
  rw [mfderivWithin_comp τ hγ hr.mdifferentiableWithinAt hmaps hS.uniqueMDiffWithinAt,
    mfderivWithin_eq_fderivWithin]
  change (mfderivWithin 𝓘(ℝ, ℝ) I γ T (r τ) : ℝ →L[ℝ] E)
    ((fderivWithin ℝ r S τ : ℝ →L[ℝ] ℝ) (1 : ℝ)) = _
  rw [fderivWithin_derivWithin]
  exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) I γ T (r τ) : ℝ →L[ℝ] E)
    (mul_one (derivWithin r S τ)).symm).trans
      (map_smul (mfderivWithin 𝓘(ℝ, ℝ) I γ T (r τ) : ℝ →L[ℝ] E) _ _)

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- A continuous change of time between smooth curves is smooth, where the second is regular. -/
theorem contDiffAt_of_comp_eventuallyEq {γ₁ γ₂ : ℝ → M} {s₀ u₀ : ℝ}
    (h₁ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ₁ s₀) (h₂ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ₂ u₀)
    (hv : (mfderiv 𝓘(ℝ, ℝ) I γ₂ u₀ (1 : ℝ) : E) ≠ 0) {ψ : ℝ → ℝ} (hψ : ContinuousAt ψ s₀)
    (hu : ψ s₀ = u₀) (he : ∀ᶠ s in 𝓝 s₀, γ₂ (ψ s) = γ₁ s) : ContDiffAt ℝ ∞ ψ s₀ := by
  have hp : γ₁ s₀ = γ₂ u₀ := by rw [← he.self_of_nhds, hu]
  set φ : M → E := ⇑(extChartAt I (γ₂ u₀)) with hφ
  have hφd : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (γ₂ u₀) := contMDiffAt_extChartAt
  have hF : ContDiffAt ℝ ∞ (φ ∘ γ₂) u₀ :=
    contMDiffAt_iff_contDiffAt.1 (hφd.comp u₀ h₂)
  have hw : deriv (φ ∘ γ₂) u₀ = (mfderiv 𝓘(ℝ, ℝ) I γ₂ u₀ (1 : ℝ) : E) := by
    have h := mfderiv_comp u₀ (hφd.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, hφ, mfderiv_extChartAt_self] at h
    rw [deriv]
    exact congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) h
  have hv' : deriv (φ ∘ γ₂) u₀ ≠ 0 := fun h0 => hv (hw.symm.trans h0)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv'
  have hg : ContDiffAt ℝ ∞ (ℓ ∘ φ ∘ γ₂) u₀ := ℓ.contDiff.contDiffAt.comp u₀ hF
  have hd : HasDerivAt (ℓ ∘ φ ∘ γ₂) (ℓ (deriv (φ ∘ γ₂) u₀)) u₀ :=
    ℓ.hasFDerivAt.comp_hasDerivAt u₀ (hF.differentiableAt (by simp)).hasDerivAt
  have hfd := hd.hasFDerivAt_equiv hℓ
  set L := hg.localInverse hfd (by simp) with hLdef
  have hL : ∀ᶠ u in 𝓝 u₀, L ((ℓ ∘ φ ∘ γ₂) u) = u :=
    (hg.hasStrictFDerivAt' hfd (by simp)).eventually_left_inverse
  have hLs : ContDiffAt ℝ ∞ L ((ℓ ∘ φ ∘ γ₂) u₀) := hg.to_localInverse hfd (by simp)
  have heq : ψ =ᶠ[𝓝 s₀] L ∘ ℓ ∘ φ ∘ γ₁ := by
    filter_upwards [he, (hu ▸ hψ : Tendsto ψ (𝓝 s₀) (𝓝 u₀)).eventually hL] with s hs hs'
    simp only [Function.comp_apply] at hs' ⊢
    rw [← hs]
    exact hs'.symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have h₁' : ContDiffAt ℝ ∞ (φ ∘ γ₁) s₀ :=
    contMDiffAt_iff_contDiffAt.1 ((hp ▸ hφd).comp s₀ h₁)
  refine ContDiffAt.comp s₀ ?_ (ℓ.contDiff.contDiffAt.comp s₀ h₁')
  simpa only [Function.comp_apply, hp] using hLs

variable [T2Space M]

/-- **The time of a curve along another.** The time at which the second curve passes a point of the
first increases continuously. -/
theorem exists_time {γ₁ γ₂ : ℝ → M} (h₁ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₁ (Icc 0 1))
    (h₂ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₂ (Icc 0 1)) (hinj : InjOn γ₂ (Icc 0 1))
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ, ℝ) I γ₂ (Icc 0 1) u (1 : ℝ) : E) ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hov : ∀ s ∈ Icc a b, ∃ u ∈ Ioo (0 : ℝ) 1, γ₂ u = γ₁ s ∧ ∃ x > (0 : ℝ),
      (mfderivWithin 𝓘(ℝ, ℝ) I γ₁ (Icc 0 1) s (1 : ℝ) : E) =
        x • (mfderivWithin 𝓘(ℝ, ℝ) I γ₂ (Icc 0 1) u (1 : ℝ) : E)) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc a b) ∧ StrictMonoOn ψ (Icc a b) ∧
      (∀ s ∈ Icc a b, ψ s ∈ Ioo (0 : ℝ) 1 ∧ γ₂ (ψ s) = γ₁ s) ∧
      ∀ s ∈ Ioo a b, ContDiffAt ℝ ∞ ψ s ∧ 0 < deriv ψ s := by
  choose! ψ hψI hψeq x hx hvel using hov
  -- the time of the second curve is continuous
  have hψc : ContinuousOn ψ (Icc a b) := by
    let f : Icc (0 : ℝ) 1 → M := fun u => γ₂ u
    have hf : Topology.IsEmbedding f :=
      (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 h₂.continuousOn)
        (injOn_iff_injective.1 hinj)).isEmbedding
    have hψ' : Continuous fun s : Icc a b =>
        (⟨ψ s, Ioo_subset_Icc_self (hψI s s.2)⟩ : Icc (0 : ℝ) 1) := by
      rw [hf.continuous_iff]
      refine Continuous.congr ?_ fun s => (hψeq s s.2).symm
      exact (h₁.continuousOn.mono (Icc_subset_Icc ha hb)).domRestrict
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hψ')
  have hnhds : ∀ s ∈ Ioo a b, Icc (0 : ℝ) 1 ∈ 𝓝 s := fun s hs =>
    Icc_mem_nhds (ha.trans_lt hs.1) (hs.2.trans_le hb)
  have hnhds' : ∀ s ∈ Ioo a b, Icc (0 : ℝ) 1 ∈ 𝓝 (ψ s) := fun s hs =>
    Icc_mem_nhds (hψI s (Ioo_subset_Icc_self hs)).1 (hψI s (Ioo_subset_Icc_self hs)).2
  have hψs : ∀ s ∈ Ioo a b, ContDiffAt ℝ ∞ ψ s ∧ deriv ψ s = x s := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hu := Ioo_subset_Icc_self (hψI s hs')
    have hv := hreg _ hu
    rw [mfderivWithin_of_mem_nhds (hnhds' s hs)] at hv
    have he : ∀ᶠ s' in 𝓝 s, γ₂ (ψ s') = γ₁ s' :=
      mem_of_superset (Icc_mem_nhds hs.1 hs.2) fun s' h => hψeq s' h
    have hsm := contDiffAt_of_comp_eventuallyEq (h₁.contMDiffAt (hnhds s hs))
      (h₂.contMDiffAt (hnhds' s hs)) hv (hψc.continuousAt (Icc_mem_nhds hs.1 hs.2)) rfl he
    refine ⟨hsm, ?_⟩
    have hcomp : (mfderivWithin 𝓘(ℝ, ℝ) I (γ₂ ∘ ψ) (Ioo a b) s (1 : ℝ) : E) =
        derivWithin ψ (Ioo a b) s •
          (mfderivWithin 𝓘(ℝ, ℝ) I γ₂ (Icc 0 1) (ψ s) (1 : ℝ) : E) :=
      mfderivWithin_comp_time ((h₂ _ hu).mdifferentiableWithinAt (by simp))
        (hsm.differentiableAt (by simp)).differentiableWithinAt (isOpen_Ioo.uniqueDiffWithinAt hs)
        fun s' h => Ioo_subset_Icc_self (hψI s' (Ioo_subset_Icc_self h))
    rw [mfderivWithin_congr (f := γ₁) (f₁ := γ₂ ∘ ψ) (fun s' h => hψeq s' (Ioo_subset_Icc_self h))
      (hψeq s hs'),
      derivWithin_of_isOpen isOpen_Ioo hs,
      mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs),
      ← mfderivWithin_of_mem_nhds (hnhds s hs)] at hcomp
    exact (smul_left_injective ℝ (hreg _ hu) ((hvel s hs').symm.trans hcomp)).symm
  refine ⟨ψ, hψc, strictMonoOn_of_deriv_pos (convex_Icc a b) hψc fun s hs => ?_,
    fun s hs => ⟨hψI s hs, hψeq s hs⟩,
    fun s hs => ⟨(hψs s hs).1, (hψs s hs).2 ▸ hx s (Ioo_subset_Icc_self hs)⟩⟩
  rw [interior_Icc] at hs
  exact (hψs s hs).2 ▸ hx s (Ioo_subset_Icc_self hs)

/-- **The changes of time which join two curves.** If the second curve runs through the points of
a piece `[a, b]` of the first with positive multiples of its velocities, then a multiple of the
time and an increasing change of time `q` up to the end of the second give one point on a common
interval. -/
theorem exists_joinTime {γ₁ γ₂ : ℝ → M} (h₁ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₁ (Icc 0 1))
    (h₂ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₂ (Icc 0 1)) (hinj : InjOn γ₂ (Icc 0 1))
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ, ℝ) I γ₂ (Icc 0 1) u (1 : ℝ) : E) ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hov : ∀ s ∈ Icc a b, ∃ u ∈ Ioo (0 : ℝ) 1, γ₂ u = γ₁ s ∧ ∃ x > (0 : ℝ),
      (mfderivWithin 𝓘(ℝ, ℝ) I γ₁ (Icc 0 1) s (1 : ℝ) : E) =
        x • (mfderivWithin 𝓘(ℝ, ℝ) I γ₂ (Icc 0 1) u (1 : ℝ) : E)) :
    ∃ (L c₀ c₁ : ℝ) (q : ℝ → ℝ), 0 < L ∧ 0 < c₀ ∧ c₀ < c₁ ∧ c₁ < 1 ∧ a < L * c₀ ∧ L * c₁ < b ∧
      ContDiffOn ℝ ∞ q (Icc c₀ 1) ∧ (∀ τ ∈ Icc c₀ 1, 0 < derivWithin q (Icc c₀ 1) τ) ∧
      0 < q c₀ ∧ q 1 = 1 ∧ ∀ τ ∈ Icc c₀ c₁, γ₂ (q τ) = γ₁ (L * τ) := by
  obtain ⟨ψ, hψc, hψmono, hψIeq, hψs⟩ := exists_time h₁ h₂ hinj hreg ha hab hb hov
  -- beyond the point `d` the time is affine
  obtain ⟨c₀', c, d, hac₀, hc₀c, hcd, hdb⟩ : ∃ c₀ c d : ℝ, a < c₀ ∧ c₀ < c ∧ c < d ∧ d < b :=
    ⟨a + (b - a) / 4, a + (b - a) / 2, a + 3 * (b - a) / 4, by linarith, by linarith, by linarith,
      by linarith⟩
  have hd1 : ψ d < 1 := (hψIeq d ⟨by linarith, hdb.le⟩).1.2
  set k := (1 - ψ d) / (2 * (d - c)) with hk
  have hk0 : 0 < k := div_pos (by linarith) (by linarith)
  set ℓ : ℝ → ℝ := fun s => ψ d + k * (s - c) with hℓdef
  set χ : ℝ → ℝ := fun s => smoothTransition ((s - c) / (d - c)) with hχdef
  set F : ℝ → ℝ := fun s => if s < d then (1 - χ s) * ψ s + χ s * ℓ s else ℓ s with hFdef
  have hFg : ∀ s, s < b → F s = (1 - χ s) * ψ s + χ s * ℓ s := fun s _ => by
    by_cases h : s < d
    · simp [hFdef, h]
    · have : χ s = 1 := smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).2 (by linarith [not_lt.1 h]))
      simp [hFdef, h, this]
  have hℓd : ∀ s, HasDerivAt ℓ k s := fun s => by
    simpa [hℓdef] using (((hasDerivAt_id s).sub_const c).const_mul k).const_add (ψ d)
  have hℓs : ContDiff ℝ ∞ ℓ := by fun_prop
  have hχs : ContDiff ℝ ∞ χ := smoothTransition.contDiff.comp (by fun_prop)
  have hχmono : Monotone χ := fun s s' h =>
    smoothTransition.monotone ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))
  have hF : ∀ s, a < s → ContDiffAt ℝ ∞ F s ∧ 0 < deriv F s := by
    intro s has
    rcases lt_or_ge s b with hsb | hsb
    · obtain ⟨hsm, hder⟩ := hψs s ⟨has, hsb⟩
      have hev : F =ᶠ[𝓝 s] fun s => (1 - χ s) * ψ s + χ s * ℓ s :=
        mem_of_superset (Iio_mem_nhds hsb) fun s' h => hFg s' h
      refine ⟨ContDiffAt.congr_of_eventuallyEq (((contDiffAt_const.sub hχs.contDiffAt).mul hsm).add
        (hχs.contDiffAt.mul hℓs.contDiffAt)) hev, ?_⟩
      rw [hev.deriv_eq]
      have hχd : HasDerivAt χ (deriv χ s) s := (hχs.differentiable (by simp) s).hasDerivAt
      have hψd := (hsm.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasDerivAt
      rw [(((hχd.const_sub 1).fun_mul hψd).fun_add (hχd.fun_mul (hℓd s))).deriv]
      have hχ0 : 0 ≤ deriv χ s := hχmono.deriv_nonneg
      have h01 : 0 ≤ χ s ∧ χ s ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      have hmix : 0 < (1 - χ s) * deriv ψ s + χ s * k := by
        rcases eq_or_lt_of_le h01.2 with h | h
        · rw [h]; linarith
        · nlinarith [mul_pos (sub_pos.2 h) hder, mul_nonneg h01.1 hk0.le]
      have hgap : 0 ≤ deriv χ s * (ℓ s - ψ s) := by
        rcases lt_or_ge s c with h | h
        · have h0 : χ =ᶠ[𝓝 s] fun _ => 0 := mem_of_superset (Iio_mem_nhds h) fun s' h' =>
            smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (mem_Iio.1 h').le) (by linarith))
          simp [h0.deriv_eq]
        · rcases le_or_gt s d with h' | h'
          · refine mul_nonneg hχ0 (sub_nonneg.2 ?_)
            calc ψ s ≤ ψ d := hψmono.monotoneOn ⟨has.le, hsb.le⟩ ⟨by linarith, hdb.le⟩ h'
              _ ≤ ℓ s := le_add_of_nonneg_right (mul_nonneg hk0.le (sub_nonneg.2 h))
          · have h1 : χ =ᶠ[𝓝 s] fun _ => 1 := mem_of_superset (Ioi_mem_nhds h') fun s' h'' =>
              smoothTransition.one_of_one_le
                ((one_le_div (by linarith)).2 (by linarith [mem_Ioi.1 h'']))
            simp [h1.deriv_eq]
      linarith
    · have hev : F =ᶠ[𝓝 s] ℓ := mem_of_superset (Ioi_mem_nhds (hdb.trans_le hsb))
        fun s' h => by simp [hFdef, not_lt.2 (le_of_lt (mem_Ioi.1 h))]
      exact ⟨hℓs.contDiffAt.congr_of_eventuallyEq hev, by rw [hev.deriv_eq, (hℓd s).deriv]; exact hk0⟩
  -- the whole time is stretched to length one
  set L := c + 2 * (d - c) with hL
  have hL0 : 0 < L := by linarith
  have hτ : ∀ τ, c₀' / L ≤ τ → a < L * τ := fun τ h => by
    have := (div_le_iff₀' hL0).1 h
    linarith
  have hq : ∀ τ, c₀' / L ≤ τ → ContDiffAt ℝ ∞ (fun τ => F (L * τ)) τ ∧
      0 < deriv (fun τ => F (L * τ)) τ := fun τ h => by
    obtain ⟨h1, h2⟩ := hF _ (hτ τ h)
    refine ⟨h1.comp τ (by fun_prop), ?_⟩
    rw [deriv_comp_mul_left, smul_eq_mul]
    exact mul_pos hL0 h2
  have hc₁ : c / L < 1 := (div_lt_one hL0).2 (by linarith)
  have hc01 : c₀' / L < c / L := (div_lt_div_iff_of_pos_right hL0).2 hc₀c
  refine ⟨L, c₀' / L, c / L, fun τ => F (L * τ), hL0, div_pos (by linarith) hL0, hc01, hc₁, ?_, ?_,
    fun τ h => (hq τ h.1).1.contDiffWithinAt, fun τ h => ?_, ?_, ?_, fun τ h => ?_⟩
  · rwa [mul_div_cancel₀ _ hL0.ne']
  · rw [mul_div_cancel₀ _ hL0.ne']; linarith
  · rw [((hq τ h.1).1.differentiableAt (by simp)).derivWithin
      (uniqueDiffOn_Icc (hc01.trans hc₁) τ h)]
    exact (hq τ h.1).2
  · have : χ c₀' = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    show 0 < F (L * (c₀' / L))
    rw [mul_div_cancel₀ _ hL0.ne', hFg _ (by linarith), this]
    simpa using (hψIeq c₀' ⟨hac₀.le, by linarith⟩).1.1
  · have hnd : ¬ L * 1 < d := by linarith
    show F (L * 1) = 1
    simp only [hFdef]
    rw [if_neg hnd, mul_one]
    show ψ d + k * (L - c) = 1
    rw [hk, show L - c = 2 * (d - c) by rw [hL]; ring, div_mul_cancel₀ _ (by linarith)]
    ring
  · have h1 : L * τ ≤ c := by
      have := (le_div_iff₀' hL0).1 h.2
      linarith
    have : χ (L * τ) = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    show γ₂ (F (L * τ)) = _
    rw [hFg _ (by linarith), this]
    simpa using (hψIeq (L * τ) ⟨(hτ τ h.1).le, by linarith⟩).2

end DefectTQFT.FRS

end
