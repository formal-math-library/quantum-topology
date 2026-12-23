/-
The zero set near a regular zero of index one as an oriented curve.
-/
import Canon.Lemmas.FloerAnalysis.SS.RegularLevel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Oriented level curves

Near a zero at which the derivative is onto with a kernel of dimension one, the zeros of a map
between Banach spaces form a curve.  A field of functionals which does not vanish on the kernel
orients it.

## Main results

* `OrientedZeroCount.exists_levelCurve`: the oriented parametrisation and its coordinate.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace OrientedZeroCount

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **The oriented curve of zeros.**  If the derivative of `F` at the zero `z` is onto, its
kernel has dimension one and `Ω z` is non-zero there, the zeros near `z` are `γ s` for small
`s`, with `Ω (γ s)` positive on the velocity; `c` is a coordinate with `c (γ s) = s`. -/
theorem exists_levelCurve {U : Set X} (hU : IsOpen U) {F : X → Y} (hF : ContDiffOn ℝ 1 F U)
    {z : X} (hz : z ∈ U) (hz0 : F z = 0) (hsurj : Function.Surjective (fderiv ℝ F z))
    (hker : finrank ℝ (fderiv ℝ F z).ker = 1) {Ω : X → X →L[ℝ] ℝ} (hΩ : ContinuousAt Ω z)
    (hΩker : ∀ k, fderiv ℝ F z k = 0 → k ≠ 0 → Ω z k ≠ 0) :
    ∃ (γ : ℝ → X) (c : X → ℝ) (δ : ℝ) (V : Set X), 0 < δ ∧ IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      γ 0 = z ∧ ContDiffOn ℝ 1 γ (Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 c V ∧
      (∀ s ∈ Ioo (-δ) δ, γ s ∈ V ∧ F (γ s) = 0 ∧ c (γ s) = s ∧ 0 < Ω (γ s) (deriv γ s) ∧
        fderiv ℝ F (γ s) (deriv γ s) = 0) ∧
      ∀ y ∈ V, F y = 0 → c y ∈ Ioo (-δ) δ ∧ γ (c y) = y := by
  have : FiniteDimensional ℝ (fderiv ℝ F z).ker := Module.finite_of_finrank_eq_succ hker
  obtain ⟨Φ, hzΦ, hΦU, hΦz, hΦ, hΦs, -, hlevel, -⟩ := FloerAnalysis.exists_levelChart
    (one_ne_zero) hU hF hz hsurj (Submodule.ClosedComplemented.of_finiteDimensional _)
  set L := fderiv ℝ F z with hL
  have hS : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm 0) 0 :=
    ((hΦs.contDiffAt (Φ.open_target.mem_nhds (hΦz ▸ Φ.map_source hzΦ))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    ((hΦ.contDiffAt (Φ.open_source.mem_nhds hzΦ)).differentiableAt one_ne_zero).hasFDerivAt
  have hsz : Φ.symm 0 = z := by rw [← hΦz, Φ.left_inv hzΦ]
  have hFd : ∀ y ∈ U, HasFDerivAt F (fderiv ℝ F y) y := fun y hy =>
    ((hF.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  -- velocities of the slice lie in the kernel
  have hvel : ∀ k ∈ L.ker, ∀ s : ℝ, s • k ∈ Φ.target →
      fderiv ℝ F (Φ.symm (s • k)) (fderiv ℝ Φ.symm (s • k) k) = 0 := by
    intro k hk s hs
    have h1 : HasDerivAt (fun u : ℝ => Φ.symm (u • k)) (fderiv ℝ Φ.symm (s • k) k) s :=
      ((hΦs.contDiffAt (Φ.open_target.mem_nhds hs)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s (by simpa using (hasDerivAt_id s).smul_const k)
    have h2 := (hFd _ (hΦU (Φ.map_target hs))).comp_hasDerivAt s h1
    refine h2.unique ((hasDerivAt_const s (0 : Y)).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds hs)] with u hu
    have hu' := Φ.map_target hu
    exact ((hlevel _ hu').2 (by
      rw [Φ.right_inv hu]
      exact Submodule.smul_mem _ u hk)).trans hz0
  -- the velocity at the centre is not zero
  have hinj : ∀ k, fderiv ℝ Φ.symm 0 k = 0 → k = 0 := by
    intro k hk
    have h : HasFDerivAt (Φ ∘ Φ.symm) ((fderiv ℝ Φ z).comp (fderiv ℝ Φ.symm 0)) 0 := by
      rw [← hsz] at hΦ' ⊢
      exact hΦ'.comp 0 hS
    have h' := h.unique ((hasFDerivAt_id (0 : X)).congr_of_eventuallyEq (by
      filter_upwards [Φ.open_target.mem_nhds (hΦz ▸ Φ.map_source hzΦ)] with q hq
      exact Φ.right_inv hq))
    have h'' := congrArg (fun A : X →L[ℝ] X => A k) h'
    simp only [ContinuousLinearMap.comp_apply, hk, map_zero, ContinuousLinearMap.id_apply] at h''
    exact h''.symm
  obtain ⟨⟨k₁, hk₁⟩, hk₁0, hspan⟩ := finrank_eq_one_iff'.1 hker
  replace hk₁0 : k₁ ≠ 0 := fun h => hk₁0 (Subtype.ext h)
  have hΩ1 : Ω z (fderiv ℝ Φ.symm 0 k₁) ≠ 0 := hΩker _ (by
    simpa [hsz] using hvel k₁ hk₁ 0 (by simpa using hΦz ▸ Φ.map_source hzΦ))
    fun h => hk₁0 (hinj _ h)
  obtain ⟨k, hk, hk0, hspan', hpos⟩ : ∃ k ∈ L.ker, k ≠ 0 ∧
      (∀ w ∈ L.ker, ∃ t : ℝ, t • k = w) ∧ 0 < Ω z (fderiv ℝ Φ.symm 0 k) := by
    have hsp : ∀ w ∈ L.ker, ∃ t : ℝ, t • k₁ = w := fun w hw => by
      obtain ⟨t, ht⟩ := hspan ⟨w, hw⟩
      exact ⟨t, congrArg Subtype.val ht⟩
    rcases lt_or_gt_of_ne hΩ1 with h | h
    · refine ⟨-k₁, neg_mem hk₁, neg_ne_zero.2 hk₁0, fun w hw => ?_, ?_⟩
      · obtain ⟨t, ht⟩ := hsp w hw
        exact ⟨-t, by rwa [neg_smul_neg]⟩
      · rw [map_neg, map_neg]
        linarith
    · exact ⟨k₁, hk₁, hk₁0, hsp, h⟩
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hk0
  set γ : ℝ → X := fun s => Φ.symm (s • k) with hγ
  set O : Set ℝ := (fun s : ℝ => s • k) ⁻¹' Φ.target
  have hO : IsOpen O := Φ.open_target.preimage (by fun_prop)
  have h0O : (0 : ℝ) ∈ O := by
    simp only [O, mem_preimage, zero_smul]
    exact hΦz ▸ Φ.map_source hzΦ
  have hγd : ∀ s ∈ O, HasDerivAt γ (fderiv ℝ Φ.symm (s • k) k) s := fun s hs =>
    ((hΦs.contDiffAt (Φ.open_target.mem_nhds hs)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt s (by simpa using (hasDerivAt_id s).smul_const k)
  have hγc : ContinuousAt γ 0 := (hγd 0 h0O).continuousAt
  have hγ0 : γ 0 = z := by simp [hγ, hsz]
  have hposn : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < Ω (γ s) (fderiv ℝ Φ.symm (s • k) k) := by
    have hD : ContinuousAt (fun s : ℝ => fderiv ℝ Φ.symm (s • k) k) 0 :=
      ((hΦs.continuousOn_fderiv_of_isOpen Φ.open_target le_rfl).continuousAt
        (Φ.open_target.mem_nhds h0O)).comp_of_eq (f := fun s : ℝ => s • k) (by fun_prop) rfl
        |>.clm_apply continuousAt_const
    have hT : Tendsto (fun s => Ω (γ s) (fderiv ℝ Φ.symm (s • k) k)) (𝓝 0)
        (𝓝 (Ω z (fderiv ℝ Φ.symm 0 k))) := by
      have h := ((hΩ.comp_of_eq hγc hγ0).clm_apply hD).tendsto
      simpa [hγ0] using h
    exact hT.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hO.mem_nhds h0O) hposn)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  refine ⟨γ, ℓ ∘ Φ, δ, Φ.source ∩ Φ ⁻¹' (ℓ ⁻¹' Ioo (-δ) δ), hδ,
    Φ.isOpen_inter_preimage (isOpen_Ioo.preimage ℓ.continuous),
    ⟨hzΦ, by simp [hΦz, hδ]⟩, inter_subset_left.trans hΦU, hγ0,
    fun s hs => ?_, (ℓ.contDiff.comp_contDiffOn hΦ).mono inter_subset_left, fun s hs => ?_, ?_⟩
  · exact ((hΦs.contDiffAt (Φ.open_target.mem_nhds (hball hs).1)).comp s
      (contDiff_id.smul contDiff_const).contDiffAt).contDiffWithinAt
  · obtain ⟨hsO, hs'⟩ := hball hs
    have hc : ℓ (Φ (γ s)) = s := by
      simp only [hγ, Φ.right_inv hsO, map_smul, hℓ, smul_eq_mul, mul_one]
    refine ⟨⟨Φ.map_target hsO, by simp only [mem_preimage, hc]; exact hs⟩, ?_, hc, ?_, ?_⟩
    · exact ((hlevel _ (Φ.map_target hsO)).2 (by
        rw [Φ.right_inv hsO]
        exact Submodule.smul_mem _ s hk)).trans hz0
    · rw [(hγd s hsO).deriv]
      exact hs'
    · rw [(hγd s hsO).deriv]
      exact hvel k hk s hsO
  · rintro y ⟨hy, hyc⟩ hy0
    obtain ⟨t, ht⟩ := hspan' _ ((hlevel y hy).1 (hy0.trans hz0.symm))
    have hct : ℓ (Φ y) = t := by rw [← ht, map_smul, hℓ, smul_eq_mul, mul_one]
    refine ⟨hyc, ?_⟩
    simp only [hγ, Function.comp_apply, hct, ht, Φ.left_inv hy]

end OrientedZeroCount
