import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# A disc near its rim as a graph over a vertical annulus

A disc that crosses a level transversally along a circle is, near the rim, parametrised by the
angle and the height: these two coordinates, put together as a point of the plane, are injective
with bijective differential near the rim.

## Main results

* `Canon.exists_rimCoords`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A tangent vector killed by the polar combination of a height and a unit vector is killed by
both. -/
theorem fderiv_eq_zero_of_fderiv_polar {u : ℂ → ℂ} {t : ℂ → ℝ} {T : ℝ} {w X : ℂ}
    (hu : DifferentiableAt ℝ u w) (ht : DifferentiableAt ℝ t w) (hn : ∀ᶠ y in 𝓝 w, ‖u y‖ = 1)
    (h : fderiv ℝ (fun y => Real.exp (t y - T) • u y) w X = 0) :
    fderiv ℝ t w X = 0 ∧ fderiv ℝ u w X = 0 := by
  have hq : HasFDerivAt (fun y => Real.exp (t y - T) • u y) _ w :=
    (ht.hasFDerivAt.sub_const T).exp.smul hu.hasFDerivAt
  rw [hq.fderiv] at h
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul] at h
  have h1 : inner ℝ (u w) (fderiv ℝ u w X) = 0 := by
    have e : fderiv ℝ (fun y => ‖u y‖ ^ 2) w = 0 := by
      rw [(show (fun y => ‖u y‖ ^ 2) =ᶠ[𝓝 w] fun _ => (1 : ℝ) from
        hn.mono fun y hy => by simp [hy]).fderiv_eq]
      simp
    rw [hu.hasFDerivAt.norm_sq.fderiv] at e
    have e' : 2 • inner ℝ (u w) (fderiv ℝ u w X) = 0 := DFunLike.congr_fun e X
    rw [nsmul_eq_mul] at e'
    exact (mul_eq_zero.1 e').resolve_left (by norm_num)
  have hE : (0 : ℝ) < Real.exp (t w - T) := Real.exp_pos _
  have h2 := congrArg (fun y => inner ℝ (u w) y) h
  simp only [inner_add_right, inner_smul_right, h1, mul_zero, zero_add, inner_zero_right] at h2
  rw [real_inner_self_eq_norm_sq, hn.self_of_nhds] at h2
  have ht0 : fderiv ℝ t w X = 0 := by nlinarith
  refine ⟨ht0, ?_⟩
  rw [ht0, mul_zero, zero_smul, add_zero] at h
  exact (smul_eq_zero.1 h).resolve_left hE.ne'

variable {U : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) U]

/-- Angle and height as coordinates of a disc near its transversal rim. -/
theorem exists_rimCoords {Θ : ℂ × ℝ → U} {Ξ : U → ℂ × ℝ}
    (hΘ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1})
    (hΞ : ∀ q ∈ {q : ℂ × ℝ | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1}, Ξ (Θ q) = q ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Θ q) ∧
      map Θ (𝓝 q) = 𝓝 (Θ q) ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Ξ (Θ q))
    {f : ℂ → U} {O : Set ℂ} (hO : IsOpen O) (hOs : sphere (0 : ℂ) 1 ⊆ O)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f O)
    (hfi : ∀ w ∈ sphere (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f w))
    (hfinj : InjOn f (sphere 0 1)) {h : U → ℝ} {T β : ℝ} (hβ : 0 < β)
    (hD : ∀ (z : ℂ) (r : ℝ), |‖z‖ - 1| < β → |r - T| < β → z ≠ 0 ∧ r ∈ Ioo (0 : ℝ) 1)
    (hh : ∀ (z : ℂ) (r : ℝ), |‖z‖ - 1| < β → |r - T| < β → h (Θ (z, r)) = T - r)
    (hrim : f '' sphere 0 1 = (fun z => Θ (z, T)) '' sphere 0 1)
    (htrans : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ (fun y => h (f y)) w w ≠ 0) :
    ∃ (V : Set ℂ) (v : ℂ → ℂ) (t : ℂ → ℝ) (η : ℝ), 0 < η ∧ IsOpen V ∧ sphere 0 1 ⊆ V ∧ V ⊆ O ∧
      (∀ w ∈ V, ContDiffAt ℝ ∞ v w ∧ ContDiffAt ℝ ∞ t w ∧ |‖v w‖ - 1| < β ∧ |t w - T| < β ∧
        f w = Θ (v w, t w)) ∧
      InjOn (fun w => Real.exp (t w - T) • (‖v w‖⁻¹ • v w)) V ∧
      (∀ w ∈ V, Injective (fderiv ℝ (fun w => Real.exp (t w - T) • (‖v w‖⁻¹ • v w)) w)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ r, |r - T| < η →
        ∃ w ∈ V, t w = r ∧ ‖v w‖⁻¹ • v w = z := by
  set B : Set (ℂ × ℝ) := {q | |‖q.1‖ - 1| < β ∧ |q.2 - T| < β}
  have hB : IsOpen B :=
    (isOpen_lt (f := fun q : ℂ × ℝ => |‖q.1‖ - 1|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun q : ℂ × ℝ => |q.2 - T|) (by fun_prop) continuous_const)
  have hBD : ∀ q ∈ B, q.1 ≠ 0 ∧ q.2 ∈ Ioo (0 : ℝ) 1 := fun q hq => hD _ _ hq.1 hq.2
  have hΘB : IsOpen (Θ '' B) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (hΞ q (hBD q hq)).2.2.1]
    exact image_mem_map (hB.mem_nhds hq)
  set V₀ : Set ℂ := O ∩ f ⁻¹' (Θ '' B)
  have hV₀ : IsOpen V₀ := hf.continuousOn.isOpen_inter_preimage hO hΘB
  let ξ : ℂ → ℂ × ℝ := fun w => Ξ (f w)
  have hξ : ∀ w ∈ V₀, ξ w ∈ B ∧ f w = Θ (ξ w) ∧ ContDiffAt ℝ ∞ ξ w := fun w hw => by
    obtain ⟨q, hq, hqw⟩ := hw.2
    have e : ξ w = q := by
      show Ξ (f w) = q
      rw [← hqw, (hΞ q (hBD q hq)).1]
    refine ⟨e ▸ hq, e ▸ hqw.symm, ?_⟩
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp w (hqw ▸ (hΞ q (hBD q hq)).2.2.2)
      (hf.contMDiffAt (hO.mem_nhds hw.1)))
  let v : ℂ → ℂ := fun w => (ξ w).1
  let t : ℂ → ℝ := fun w => (ξ w).2
  let u : ℂ → ℂ := fun w => ‖v w‖⁻¹ • v w
  let q : ℂ → ℂ := fun w => Real.exp (t w - T) • u w
  have hvt : ∀ w ∈ V₀, ContDiffAt ℝ ∞ v w ∧ ContDiffAt ℝ ∞ t w := fun w hw =>
    ⟨(hξ w hw).2.2.fst, (hξ w hw).2.2.snd⟩
  have hu : ∀ w ∈ V₀, ContDiffAt ℝ ∞ u w ∧ ‖u w‖ = 1 := fun w hw => by
    have hv0 : v w ≠ 0 := (hBD _ (hξ w hw).1).1
    exact ⟨((((hvt w hw).1).norm ℝ hv0).inv (norm_ne_zero_iff.2 hv0)).smul (hvt w hw).1,
      norm_smul_inv_norm hv0⟩
  have hq : ∀ w ∈ V₀, ContDiffAt ℝ ∞ q w := fun w hw =>
    ((hvt w hw).2.sub contDiffAt_const).exp.smul (hu w hw).1
  -- on the rim the height is `T` and the plane coordinate is the unit vector
  have hS : ∀ w ∈ sphere (0 : ℂ) 1, w ∈ V₀ ∧ t w = T ∧ ‖v w‖ = 1 := fun w hw => by
    obtain ⟨z, hz, hzw⟩ := hrim.subset (mem_image_of_mem f hw)
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hzB : ((z, T) : ℂ × ℝ) ∈ B := by simp [B, hz1, hβ]
    have hw0 : w ∈ V₀ := ⟨hOs hw, (z, T), hzB, hzw⟩
    have e : ξ w = (z, T) := by
      show Ξ (f w) = _
      rw [← hzw]
      exact (hΞ _ (hBD _ hzB)).1
    exact ⟨hw0, by simp [t, e], by simp [v, e, hz1]⟩
  have hqS : ∀ w ∈ sphere (0 : ℂ) 1, q w = v w := fun w hw => by
    simp [q, u, (hS w hw).2.1, (hS w hw).2.2]
  have hqi : ∀ w ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ q w) := fun w hw => by
    obtain ⟨hw0, htT, -⟩ := hS w hw
    refine (injective_iff_map_eq_zero _).2 fun X hX => ?_
    obtain ⟨htX, huX⟩ := fderiv_eq_zero_of_fderiv_polar ((hu w hw0).1.differentiableAt (by simp))
      ((hvt w hw0).2.differentiableAt (by simp))
      ((hV₀.eventually_mem hw0).mono fun y hy => (hu y hy).2) hX
    -- the height gives the radial part
    have hev : (fun y => h (f y)) =ᶠ[𝓝 w] fun y => T - t y := by
      filter_upwards [hV₀.eventually_mem hw0] with y hy
      obtain ⟨hyB, hyf, -⟩ := hξ y hy
      rw [hyf]
      exact hh _ _ hyB.1 hyB.2
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have hcurve : HasDerivAt (fun s => w * circleMap 0 1 s) (w * Complex.I) 0 := by
      simpa [circleMap] using (hasDerivAt_circleMap (0 : ℂ) 1 0).const_mul w
    have hon : ∀ s, w * circleMap 0 1 s ∈ sphere (0 : ℂ) 1 := fun s => by simp [hw1]
    have htI : fderiv ℝ t w (w * Complex.I) = 0 := by
      have h2 : HasDerivAt (fun s => t (w * circleMap 0 1 s)) (fderiv ℝ t w (w * Complex.I)) 0 :=
        ((hvt w hw0).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve
          (by simp [circleMap])
      rw [show (fun s => t (w * circleMap 0 1 s)) = fun _ => T from
        funext fun s => (hS _ (hon s)).2.1] at h2
      exact h2.unique (hasDerivAt_const _ _)
    have huI : fderiv ℝ u w (w * Complex.I) = fderiv ℝ v w (w * Complex.I) := by
      have h2 : HasDerivAt (fun s => u (w * circleMap 0 1 s)) (fderiv ℝ u w (w * Complex.I)) 0 :=
        ((hu w hw0).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve
          (by simp [circleMap])
      rw [show (fun s => u (w * circleMap 0 1 s)) = fun s => v (w * circleMap 0 1 s) from
        funext fun s => by simp [u, (hS _ (hon s)).2.2]] at h2
      exact h2.unique (((hvt w hw0).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hcurve (by simp [circleMap]))
    have hX' : X = (X / w).re • w + (X / w).im • (w * Complex.I) := by
      have hw' : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero)
      calc X = X / w * w := (div_mul_cancel₀ X hw').symm
        _ = ((X / w).re + (X / w).im * Complex.I) * w := by rw [Complex.re_add_im]
        _ = _ := by simp only [Complex.real_smul]; ring
    have hre : (X / w).re = 0 := by
      have hne : fderiv ℝ t w w ≠ 0 := fun h0 => htrans w hw <| by
        rw [hev.fderiv_eq, fderiv_const_sub]
        simp [h0]
      have h3 := htX
      rw [hX', map_add, map_smul, map_smul, htI, smul_zero, add_zero] at h3
      exact (smul_eq_zero.1 h3).resolve_right hne
    rw [hre, zero_smul, zero_add] at hX'
    have hvX : fderiv ℝ v w X = 0 := by
      rw [hX', map_smul, ← huI, ← map_smul, ← hX', huX]
    have hξX : fderiv ℝ ξ w X = 0 := by
      have hd := (hξ w hw0).2.2.differentiableAt (by simp)
      exact Prod.ext ((DFunLike.congr_fun hd.hasFDerivAt.fst.fderiv X).symm.trans hvX)
        ((DFunLike.congr_fun hd.hasFDerivAt.snd.fderiv X).symm.trans htX)
    refine hfi w hw (?_ : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f w X = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f w 0)
    have hev' : f =ᶠ[𝓝 w] Θ ∘ ξ :=
      (hV₀.eventually_mem hw0).mono fun y hy => (hξ y hy).2.1
    have hD0 : IsOpen {q : ℂ × ℝ | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1} :=
      (isOpen_ne.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)
    rw [map_zero, hev'.mfderiv_eq, mfderiv_comp w
      ((hΘ.contMDiffAt (hD0.mem_nhds (hBD _ (hξ w hw0).1))).mdifferentiableAt (by simp))
      ((hξ w hw0).2.2.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
    show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Θ (ξ w) (fderiv ℝ ξ w X) = 0
    rw [hξX]
    exact map_zero (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Θ (ξ w))
  -- a neighbourhood of the rim
  have hqinj : InjOn q (sphere 0 1) := fun w hw w' hw' he => by
    rw [hqS w hw, hqS w' hw'] at he
    refine hfinj hw hw' ?_
    rw [(hξ w (hS w hw).1).2.1, (hξ w' (hS w' hw').1).2.1,
      show ξ w = ξ w' from Prod.ext he ((hS w hw).2.1.trans (hS w' hw').2.1.symm)]
  have hloc : ∀ w ∈ V₀, Injective (fderiv ℝ q w) →
      ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt q (L : ℂ →L[ℝ] ℂ) w := fun w hw hi =>
    ⟨(LinearEquiv.ofBijective (fderiv ℝ q w).toLinearMap
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩).toContinuousLinearEquiv,
      ((hq w hw).hasStrictFDerivAt (by simp))⟩
  obtain ⟨V₁, hV₁, hV₁S, hV₁i⟩ := hqinj.exists_isOpen_superset (isCompact_sphere 0 1)
    (fun w hw => (hq w (hS w hw).1).continuousAt) fun w hw => by
      obtain ⟨L, hL⟩ := hloc w (hS w hw).1 (hqi w hw)
      exact ⟨_, (hL.toOpenPartialHomeomorph q).open_source.mem_nhds
        hL.mem_toOpenPartialHomeomorph_source, (hL.toOpenPartialHomeomorph q).injOn⟩
  have hder : ContinuousOn (fderiv ℝ q) V₀ := fun w hw =>
    (((hq w hw).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  set V : Set ℂ := V₀ ∩ fderiv ℝ q ⁻¹' {L | Injective L} ∩ V₁
  have hV : IsOpen V := (hder.isOpen_inter_preimage hV₀ ContinuousLinearMap.isOpen_injective).inter
    hV₁
  have hSV : sphere (0 : ℂ) 1 ⊆ V := fun w hw => ⟨⟨(hS w hw).1, hqi w hw⟩, hV₁S hw⟩
  have hqV : IsOpen (q '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨L, hL⟩ := hloc w hw.1.1 hw.1.2
    rw [← hL.map_nhds_eq_of_equiv]
    exact image_mem_map (hV.mem_nhds hw)
  have hSq : sphere (0 : ℂ) 1 ⊆ q '' V := fun z hz => by
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    obtain ⟨w, hw, hwz⟩ := hrim.superset
      (mem_image_of_mem (fun z => Θ (z, T)) hz)
    refine ⟨w, hSV hw, ?_⟩
    rw [hqS w hw]
    show (Ξ (f w)).1 = z
    rw [hwz, (hΞ (z, T) (hBD _ (by simp [B, hz1, hβ]))).1]
  obtain ⟨δ, hδ, hδq⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hqV hSq
  obtain ⟨η, hη, hηδ⟩ := Metric.continuousAt_iff.1
    ((Real.continuous_exp.comp (continuous_id.sub (continuous_const (y := T)))).continuousAt
      (x := T)) δ hδ
  refine ⟨V, v, t, η, hη, hV, hSV, fun w hw => hw.1.1.1, fun w hw => ?_, hV₁i.mono fun w hw => hw.2,
    fun w hw => hw.1.2, fun z hz r hr => ?_⟩
  · obtain ⟨hwB, hwf, -⟩ := hξ w hw.1.1
    exact ⟨(hvt w hw.1.1).1, (hvt w hw.1.1).2, hwB.1, hwB.2, hwf⟩
  · have hd : dist (Real.exp (r - T) • z) z < δ := by
      have := hηδ (show dist r T < η by rwa [Real.dist_eq])
      simp only [comp_apply, Pi.sub_apply, id, sub_self, Real.exp_zero] at this
      rw [dist_eq_norm, show Real.exp (r - T) • z - z = (Real.exp (r - T) - 1) • z by
        rw [sub_smul, one_smul], norm_smul, mem_sphere_zero_iff_norm.1 hz, mul_one]
      rwa [← dist_eq_norm]
    obtain ⟨w, hw, hwz⟩ := hδq (mem_thickening_iff.2 ⟨z, hz, hd⟩)
    have hn := congrArg norm hwz
    simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), (hu w hw.1.1).2,
      mem_sphere_zero_iff_norm.1 hz, mul_one] at hn
    have ht : t w = r := by linarith [Real.exp_injective hn]
    refine ⟨w, hw, ht, smul_right_injective ℂ (Real.exp_pos (r - T)).ne' ?_⟩
    show Real.exp (r - T) • (‖v w‖⁻¹ • v w) = Real.exp (r - T) • z
    rw [← hwz, ← ht]

end Canon

end
