/-
Integrable bounds on a slice of a scaling from bounds respecting linear scales.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.LinearScales
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounds on a slice

On `B × (ℝ × U)` the second factor is scaled, the slice is `(b, (1, u))` and the scaled slice
`(b, (r, r u))`.  Given forms of codimension one which are bounded on the vectors respecting linear
scales and in the limit vanish on the scaling vector, the limits of their values on a frame of the
slice are bounded by a function of `(b, u)` which is integrable over all `u` and bounded `b`: the
wedge with a functional which is one on the scaling vector has top degree, and the bound of such
forms is averaged over the scalings which bring `u` to size one.

* `BVBFV.exists_sliceBound`: the bound.
-/

open MeasureTheory Module Set Filter
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {B U : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup U]
  [NormedSpace ℝ U]

/-- The point of the slice at `(b, u)` scaled by `r`. -/
def scaledSlice (b : B) (u : U) (r : ℝ) : B × ℝ × U :=
  (b, r, r • u)

/-- The vectors along the slice scaled by `r`. -/
def sliceFrame (r : ℝ) : B × U →L[ℝ] B × ℝ × U :=
  (ContinuousLinearMap.fst ℝ B U).prod
    ((0 : B × U →L[ℝ] ℝ).prod (r • ContinuousLinearMap.snd ℝ B U))

theorem sliceFrame_apply (r : ℝ) (x : B × U) : sliceFrame r x = (x.1, 0, r • x.2) :=
  rfl

/-- The basis of `B × (ℝ × U)` of the scale and a basis of the slice. -/
def sliceBasis {N : ℕ} (e : Basis (Fin N) ℝ (B × U)) : Basis (Fin (N + 1)) ℝ (B × ℝ × U) :=
  Basis.ofEquivFun
    { toFun := fun x => Fin.cons x.2.1 (e.equivFun (x.1, x.2.2))
      map_add' := fun x y => by
        rw [show ((x + y).1, (x + y).2.2) = (x.1, x.2.2) + (y.1, y.2.2) from rfl, map_add]
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c x => by
        rw [show ((c • x).1, (c • x).2.2) = c • (x.1, x.2.2) from rfl, map_smul]
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      invFun := fun f => ((e.equivFun.symm (Fin.tail f)).1, f 0, (e.equivFun.symm (Fin.tail f)).2)
      left_inv := fun x => by
        simp only [Fin.tail_cons, LinearEquiv.symm_apply_apply, Fin.cons_zero]
      right_inv := fun f => by
        show Fin.cons (f 0) (e.equivFun (e.equivFun.symm (Fin.tail f))) = f
        rw [LinearEquiv.apply_symm_apply, Fin.cons_self_tail] }

theorem sliceBasis_zero {N : ℕ} (e : Basis (Fin N) ℝ (B × U)) :
    sliceBasis e 0 = (0, 1, 0) := by
  have h : Fin.tail (Pi.single 0 1 : Fin (N + 1) → ℝ) = 0 :=
    funext fun j => by simp [Fin.tail, Fin.succ_ne_zero]
  simp [sliceBasis, h]

theorem sliceBasis_succ {N : ℕ} (e : Basis (Fin N) ℝ (B × U)) (i : Fin N) :
    sliceBasis e i.succ = sliceFrame 1 (e i) := by
  have h : Fin.tail (Pi.single i.succ 1 : Fin (N + 1) → ℝ) = Pi.single i 1 :=
    funext fun j => by simp [Fin.tail, Pi.single_apply]
  simp [sliceBasis, h, sliceFrame_apply]

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ U] in
/-- A shear has determinant one. -/
theorem det_shear (u : U) :
    LinearMap.det ((LinearMap.fst ℝ ℝ U).prod
      ((LinearMap.fst ℝ ℝ U).smulRight u + LinearMap.snd ℝ ℝ U)) = 1 := by
  set S : U → (ℝ × U) →ₗ[ℝ] ℝ × U := fun v => (LinearMap.fst ℝ ℝ U).prod
    ((LinearMap.fst ℝ ℝ U).smulRight v + LinearMap.snd ℝ ℝ U)
  have hadd : ∀ v w, LinearMap.det (S v) * LinearMap.det (S w) = LinearMap.det (S (v + w)) := by
    intro v w
    rw [← LinearMap.det_comp]
    congr 1
    refine LinearMap.ext fun x => Prod.ext rfl ?_
    simp [S]
    module
  have h0 : LinearMap.det (S 0) = 1 := by
    rw [show S 0 = LinearMap.id from LinearMap.ext fun x => Prod.ext rfl (by simp [S]),
      LinearMap.det_id]
  let T : (ℝ × U) ≃ₗ[ℝ] ℝ × U :=
    (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) two_ne_zero))
  have hconj : (T : (ℝ × U) →ₗ[ℝ] ℝ × U).comp ((S u).comp (T.symm : (ℝ × U) →ₗ[ℝ] ℝ × U)) =
      S (u + u) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := T.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    refine Prod.ext rfl ?_
    simp [S, T, LinearEquiv.smulOfUnit, two_smul]
  have h1 : LinearMap.det (S (u + u)) = LinearMap.det (S u) := by
    rw [← hconj]
    exact LinearMap.det_conj (S u) T
  have h2 := hadd u (-u)
  rw [add_neg_cancel, h0] at h2
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2)
    ((hadd u u).trans (h1.trans (mul_one _).symm))

/-- The derivative of the scaled slice in `(b, (r, u))`. -/
theorem det_scaledSlice_deriv (r : ℝ) (u : U) :
    LinearMap.det ((LinearMap.fst ℝ B (ℝ × U)).prod
      (((LinearMap.fst ℝ ℝ U).prod
        ((LinearMap.fst ℝ ℝ U).smulRight u + r • LinearMap.snd ℝ ℝ U)).comp
        (LinearMap.snd ℝ B (ℝ × U)))) = r ^ finrank ℝ U := by
  have h : (LinearMap.fst ℝ B (ℝ × U)).prod
      (((LinearMap.fst ℝ ℝ U).prod
        ((LinearMap.fst ℝ ℝ U).smulRight u + r • LinearMap.snd ℝ ℝ U)).comp
        (LinearMap.snd ℝ B (ℝ × U))) =
      (LinearMap.id : B →ₗ[ℝ] B).prodMap
        (((LinearMap.fst ℝ ℝ U).prod ((LinearMap.fst ℝ ℝ U).smulRight u + LinearMap.snd ℝ ℝ U)).comp
          ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (r • LinearMap.id : U →ₗ[ℝ] U))) := by
    refine LinearMap.ext fun x => Prod.ext rfl (Prod.ext rfl ?_)
    simp
  rw [h, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_comp, det_shear, one_mul,
    LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id, mul_one]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace U] [BorelSpace U] {n N : ℕ}
  {J K : Type*} [Fintype J] [Fintype K] (H : J → B × ℝ × U →L[ℝ] ℝ)
  (D : K → B × ℝ × U →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))

/-- **The bound on a slice.** -/
theorem exists_sliceBound (μB : Measure B) [μB.IsAddHaarMeasure] (μU : Measure U)
    [μU.IsAddHaarMeasure] (e : Basis (Fin N) ℝ (B × U)) :
    ∃ (C : ℝ) (g : B × U → ℝ),
      (∀ S : Set B, Bornology.IsBounded S → IntegrableOn g (S ×ˢ univ) (μB.prod μU)) ∧
      ∀ b u, (∀ r : ℝ, 0 < r →
          (∀ j, 0 < H j (scaledSlice b u r)) ∧ ∀ a, D a (scaledSlice b u r) ≠ 0) →
        ∀ (ψ : ℝ → ℝ → (B × ℝ × U) [⋀^Fin N]→ₗ[ℝ] ℝ) (R L : ℝ),
          (∀ r > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Fin N → B × ℝ × U,
            (∀ i, IsLinearScaleTame H D C (scaledSlice b u r) (x i)) → |ψ r t x| ≤ R) →
          (∀ r > 0, ∀ x : Fin N → B × ℝ × U, (∃ i, x i = scaledSlice 0 u r) →
            Tendsto (fun t => ψ r t x) (𝓝[>] 0) (𝓝 0)) →
          (∀ r > 0, Tendsto (fun t => ψ r t (sliceFrame r ∘ e)) (𝓝[>] 0) (𝓝 L)) →
          |L| ≤ R * g (b, u) := by
  classical
  let μ : Measure (B × ℝ × U) := μB.prod ((volume : Measure ℝ).prod μU)
  have : μ.IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure μB ((volume : Measure ℝ).prod μU)
  obtain ⟨C, g₀, hg₀, hbound⟩ := exists_linearScaleBound H D μ (sliceBasis e)
  let G : B × ℝ × U → ℝ := fun z => |g₀ z|
  let K₀ : ℝ := (N + 1 : ℕ) * max C 0
  let d := finrank ℝ U
  let ν : U → ℝ := fun u => max 1 ‖u‖
  let I : U → Set ℝ := fun u => Icc (ν u)⁻¹ (2 * (ν u)⁻¹)
  let h : B × U → ℝ → ℝ := fun p r => r ^ d * G (scaledSlice p.1 p.2 r)
  let g : B × U → ℝ := fun p => if IntegrableOn (h p) (I p.2) then 2 * K₀ * ∫ r in I p.2, h p r
    else K₀ * ((ν p.2)⁻¹ ^ (d + 1) * G (scaledSlice p.1 p.2 (ν p.2)⁻¹))
  have hν : ∀ u, 0 < ν u := fun u => lt_max_of_lt_left one_pos
  refine ⟨C, g, fun S hS => ?_, fun b u hpos ψ R L hψ hrad hlim => ?_⟩
  · obtain ⟨ρ, hρ⟩ := hS.subset_closedBall 0
    refine IntegrableOn.mono_set ?_ (prod_mono hρ subset_rfl)
    set Bρ : Set B := Metric.closedBall 0 ρ
    let A : Set (B × ℝ × U) := {z | z.1 ∈ Bρ ∧ z.2.1 ∈ I z.2.2}
    have hνc : Continuous fun z : B × ℝ × U => (ν z.2.2)⁻¹ :=
      ((continuous_const.max (continuous_norm.comp (continuous_snd.comp continuous_snd))).inv₀
        fun z => (hν z.2.2).ne')
    have hAm : MeasurableSet A :=
      ((Metric.isClosed_closedBall.preimage continuous_fst).inter
        ((isClosed_le hνc (continuous_fst.comp continuous_snd)).inter
          (isClosed_le (continuous_fst.comp continuous_snd)
            (continuous_const.mul hνc)))).measurableSet
    have hr : ∀ z ∈ A, 0 < z.2.1 := fun z hz => (inv_pos.2 (hν z.2.2)).trans_le hz.2.1
    let Ψ : B × ℝ × U → B × ℝ × U := fun z => scaledSlice z.1 z.2.2 z.2.1
    let dΨ : B × ℝ × U → (B × ℝ × U →L[ℝ] B × ℝ × U) := fun z => LinearMap.toContinuousLinearMap
      ((LinearMap.fst ℝ B (ℝ × U)).prod (((LinearMap.fst ℝ ℝ U).prod
        ((LinearMap.fst ℝ ℝ U).smulRight z.2.2 + z.2.1 • LinearMap.snd ℝ ℝ U)).comp
          (LinearMap.snd ℝ B (ℝ × U))))
    have hderiv : ∀ z ∈ A, HasFDerivWithinAt Ψ (dΨ z) A z := fun z _ => by
      have e1 : HasFDerivAt (fun w : B × ℝ × U => w.1)
          (ContinuousLinearMap.fst ℝ B (ℝ × U)) z := hasFDerivAt_fst
      have hid : HasFDerivAt (fun w : B × ℝ × U => w) (ContinuousLinearMap.id ℝ _) z :=
        hasFDerivAt_id z
      have h1 := e1.prodMk (hid.snd.fst.prodMk (hid.snd.fst.smul hid.snd.snd))
      refine (h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)).hasFDerivWithinAt
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp [dΨ, add_comm]
    have hinj : InjOn Ψ A := fun z hz z' hz' hzz => by
      simp only [Ψ, scaledSlice, Prod.mk.injEq] at hzz
      obtain ⟨h1, h2, h3⟩ := hzz
      rw [h2] at h3
      exact Prod.ext h1 (Prod.ext h2 (smul_right_injective U (hr z' hz').ne' h3))
    have himg : Bornology.IsBounded (Ψ '' A) := by
      refine (Metric.isBounded_closedBall (x := (0 : B × ℝ × U)) (r := max ρ 2)).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 : z.2.1 * ν z.2.2 ≤ 2 := (le_div_iff₀ (hν _)).1 (hz.2.2.trans_eq (by ring))
      rw [mem_closedBall_zero_iff]
      refine max_le ((mem_closedBall_zero_iff.1 hz.1).trans (le_max_left _ _))
        (max_le (le_trans ?_ (le_max_right _ _)) (le_trans ?_ (le_max_right _ _)))
      · show |z.2.1| ≤ 2
        rw [abs_of_pos (hr z hz)]
        exact (le_mul_of_one_le_right (hr z hz).le (le_max_left _ _)).trans h1
      · show ‖z.2.1 • z.2.2‖ ≤ 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr z hz)]
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hr z hz).le).trans h1
    have hGI : IntegrableOn G (Ψ '' A) μ := (hg₀ _ himg).abs
    have hA := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hAm hderiv hinj G).1 hGI
    have hA' : IntegrableOn (fun z : B × ℝ × U => h (z.1, z.2.2) z.2.1) A μ :=
      hA.congr_fun (fun z hz => by
        show |LinearMap.det (dΨ z).toLinearMap| • G (Ψ z) = h (z.1, z.2.2) z.2.1
        simp only [dΨ, LinearMap.coe_toContinuousLinearMap, det_scaledSlice_deriv]
        rw [abs_of_pos (pow_pos (hr z hz) d), smul_eq_mul]) hAm
    let F : B × ℝ × U → ℝ := A.indicator fun z => h (z.1, z.2.2) z.2.1
    have hF : Integrable F μ := hA'.integrable_indicator hAm
    have hmp : MeasurePreserving (fun q : (B × U) × ℝ => (q.1.1, q.2, q.1.2))
        ((μB.prod μU).prod volume) μ :=
      ((MeasurePreserving.id μB).prod (Measure.measurePreserving_swap (μ := μU)
        (ν := (volume : Measure ℝ)))).comp (measurePreserving_prodAssoc μB μU volume)
    have hF' : Integrable (fun q : (B × U) × ℝ => F (q.1.1, q.2, q.1.2))
        ((μB.prod μU).prod volume) :=
      (hmp.integrable_comp hF.aestronglyMeasurable).2 hF
    have h1 := hF'.integral_prod_left
    have h2 := hF'.prod_right_ae
    have hsec : ∀ p : B × U, p ∈ Bρ ×ˢ (univ : Set U) →
        (fun r => F (p.1, r, p.2)) = (I p.2).indicator (h p) := fun p hp => funext fun r => by
      by_cases hrI : r ∈ I p.2
      · rw [show F (p.1, r, p.2) = h p r from
          indicator_of_mem (show (p.1, r, p.2) ∈ A from ⟨hp.1, hrI⟩) _, indicator_of_mem hrI]
      · rw [show F (p.1, r, p.2) = 0 from
          indicator_of_notMem (show (p.1, r, p.2) ∉ A from fun h' => hrI h'.2) _,
          indicator_of_notMem hrI]
    refine ((h1.const_mul (2 * K₀)).integrableOn).congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem
      (measurableSet_closedBall.prod MeasurableSet.univ)] with p hp2 hp
    have hI : IntegrableOn (h p) (I p.2) := by
      rw [hsec p hp, integrable_indicator_iff measurableSet_Icc] at hp2
      exact hp2
    simp only [g, if_pos hI]
    rw [hsec p hp, integral_indicator measurableSet_Icc]
  have key : ∀ r ∈ I u, |L| ≤ K₀ * R * (r * h (b, u) r) := by
    intro r hrI
    have hr0 : 0 < r := (inv_pos.2 (hν u)).trans_le hrI.1
    have hs1 : 1 ≤ ‖((r, r • u) : ℝ × U)‖ := by
      have h1 := mul_le_mul_of_nonneg_right hrI.1 (hν u).le
      rw [inv_mul_cancel₀ (hν u).ne'] at h1
      refine h1.trans ?_
      simp only [ν, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      rw [mul_max_of_nonneg _ _ hr0.le, mul_one]
    have hs0 : ‖((r, r • u) : ℝ × U)‖ ≠ 0 := (one_pos.trans_le hs1).ne'
    obtain ⟨f, hf1, hfs⟩ := exists_dual_vector ℝ ((r, r • u) : ℝ × U) hs0
    let β : B × ℝ × U →ₗ[ℝ] ℝ :=
      ‖((r, r • u) : ℝ × U)‖⁻¹ • (f.toLinearMap.comp (LinearMap.snd ℝ B (ℝ × U)))
    have hβ : ∀ x, |β x| ≤ ‖x‖ := fun x => by
      simp only [β, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.2 (one_pos.trans_le hs1))]
      calc ‖((r, r • u) : ℝ × U)‖⁻¹ * |f x.2| ≤ 1 * ‖x.2‖ := by
            refine mul_le_mul (inv_le_one_of_one_le₀ hs1) ?_ (abs_nonneg _) zero_le_one
            simpa [hf1, ← Real.norm_eq_abs] using f.le_opNorm x.2
        _ ≤ ‖x‖ := by rw [one_mul]; exact norm_snd_le x
    have hβE : β (scaledSlice 0 u r) = 1 := by
      simp only [β, scaledSlice, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      show _ * f ((r, r • u) : ℝ × U) = 1
      rw [hfs]
      exact inv_mul_cancel₀ hs0
    let Ω : ℝ → (B × ℝ × U) [⋀^Fin (N + 1)]→ₗ[ℝ] ℝ := fun t =>
      AlternatingMap.alternatizeUncurryFin (β.smulRight (ψ r t))
    have hΩ : ∀ t v, Ω t v =
        ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) • (β (v i) * ψ r t (Fin.removeNth i v)) :=
      fun t v => by
        rw [AlternatingMap.alternatizeUncurryFin_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [LinearMap.smulRight_apply]
    -- the bound of the wedge at a small scale
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |Ω t (sliceBasis e)| ≤ K₀ * R * G (scaledSlice b u r) := by
      filter_upwards [hψ r hr0] with t ht
      have hb : ∀ x : Fin (N + 1) → B × ℝ × U,
          (∀ i, IsLinearScaleTame H D C (scaledSlice b u r) (x i)) → |Ω t x| ≤ K₀ * R := by
        intro x hx
        rw [hΩ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin (N + 1), |(-1 : ℤ) ^ (i : ℕ) • (β (x i) * ψ r t (Fin.removeNth i x))|
            ≤ ∑ _i : Fin (N + 1), max C 0 * R := Finset.sum_le_sum fun i _ => by
              rw [zsmul_eq_mul, abs_mul, Int.cast_pow, abs_pow, Int.cast_neg, Int.cast_one,
                abs_neg, abs_one, one_pow, one_mul, abs_mul]
              exact mul_le_mul (((hβ _).trans (hx i).1).trans (le_max_left _ _))
                (ht _ fun l => hx _) (abs_nonneg _) (le_max_right _ _)
          _ = K₀ * R := by
              simp [K₀]
              ring
      refine (hbound (scaledSlice b u r) (hpos r hr0).1 (hpos r hr0).2 (Ω t) (K₀ * R) hb).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) ?_)
      rcases le_total C 0 with hC | hC
      · simp [K₀, max_eq_right hC]
      refine (abs_nonneg _).trans (hb (fun _ => 0) fun _ => ⟨by simpa using hC, 0, 0, le_rfl,
        by simpa using hC, fun j => ⟨fun h => absurd h ((hpos r hr0).1 j).not_ge, fun h => ?_⟩,
        fun a => ⟨fun h => absurd h (coordinateNorm_pos ((hpos r hr0).2 a)).not_ge, fun h => ?_⟩⟩)
      · simp [mul_nonneg hC h.le]
      · refine ⟨coordinateNorm_le fun i => ?_, ?_⟩ <;> simp [mul_nonneg hC h.le]
    have hscale : ∀ t, Ω t (Matrix.vecCons (scaledSlice 0 u r) (sliceFrame r ∘ e)) =
        r ^ (d + 1) * Ω t (sliceBasis e) := by
      intro t
      let ω := (Ω t).curryLeft
      have hspan : ω (sliceFrame r (0, u)) (sliceFrame r ∘ e) = 0 := by
        let ev : (B × ℝ × U) [⋀^Fin N]→ₗ[ℝ] ℝ →+ ℝ :=
          { toFun := fun ν => ν (sliceFrame r ∘ e)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        show ev (ω (sliceFrame r (0, u))) = 0
        rw [← e.sum_repr (0, u)]
        simp only [map_sum, map_smul]
        refine Finset.sum_eq_zero fun i _ => ?_
        show _ * ω (sliceFrame r (e i)) (sliceFrame r ∘ e) = 0
        rw [show ω (sliceFrame r (e i)) (sliceFrame r ∘ e) = 0 from ?_, mul_zero]
        exact (Ω t).map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp)
          (Fin.succ_ne_zero i).symm
      have hE : scaledSlice 0 u r = r • ((0, 1, 0) : B × ℝ × U) + sliceFrame r (0, u) := by
        simp [scaledSlice, sliceFrame_apply]
      rw [← AlternatingMap.curryLeft_apply_apply, hE, map_add, map_smul, AlternatingMap.add_apply,
        AlternatingMap.smul_apply, hspan, add_zero, smul_eq_mul, pow_succ', mul_assoc]
      congr 1
      let g₁ : (B × U) [⋀^Fin N]→ₗ[ℝ] ℝ :=
        (ω (0, 1, 0)).compLinearMap (sliceFrame (B := B) (U := U) 1).toLinearMap
      let T : B × U →ₗ[ℝ] B × U := (LinearMap.id : B →ₗ[ℝ] B).prodMap (r • LinearMap.id)
      have h1 : ω (0, 1, 0) (sliceFrame r ∘ e) = g₁ (T ∘ e) := by
        rw [AlternatingMap.compLinearMap_apply]
        refine congrArg _ (funext fun i => ?_)
        simp [sliceFrame_apply, T]
      have h2 : g₁ (T ∘ e) = LinearMap.det T * g₁ e := by
        rw [g₁.eq_smul_basis_det e, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
          e.det_comp, e.det_self, mul_one, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      rw [h1, h2, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
        LinearMap.det_id, mul_one]
      congr 1
      rw [AlternatingMap.compLinearMap_apply]
      show Ω t _ = _
      refine congrArg (Ω t) (funext fun i => ?_)
      refine Fin.cases ?_ (fun l => ?_) i
      · simp [sliceBasis_zero]
      · simp [sliceBasis_succ]
    have htend : Tendsto (fun t => Ω t (Matrix.vecCons (scaledSlice 0 u r) (sliceFrame r ∘ e)))
        (𝓝[>] 0) (𝓝 L) := by
      simp only [hΩ, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, hβE, one_mul]
      rw [show L = L + ∑ _i : Fin N, (0 : ℝ) by simp]
      refine (hlim r hr0).add (tendsto_finsetSum _ fun i _ => ?_)
      have h0 : Tendsto (fun t => ψ r t (Fin.removeNth i.succ
          (Matrix.vecCons (scaledSlice 0 u r) (sliceFrame r ∘ e)))) (𝓝[>] 0) (𝓝 0) := by
        refine hrad r hr0 _ ?_
        cases N with
        | zero => exact i.elim0
        | succ N => exact ⟨0, by simp [Fin.removeNth]⟩
      simpa using (h0.const_mul (β ((sliceFrame r ∘ e) i))).const_smul ((-1 : ℤ) ^ (i.succ : ℕ))
    refine le_of_tendsto htend.abs ?_
    filter_upwards [hev] with t ht
    rw [hscale, abs_mul, abs_of_pos (pow_pos hr0 _)]
    refine (mul_le_mul_of_nonneg_left ht (pow_nonneg hr0.le _)).trans (le_of_eq ?_)
    simp only [h]
    ring
  have hI0 : (ν u)⁻¹ ∈ I u := left_mem_Icc.2 (by linarith [inv_pos.2 (hν u)])
  simp only [g]
  split
  · rename_i hI
    have hlen : (0 : ℝ) < (ν u)⁻¹ := inv_pos.2 (hν u)
    have hle : ∀ r ∈ I u, |L| ≤ 2 * (ν u)⁻¹ * (K₀ * R * h (b, u) r) := fun r hr => by
      have hr0 : 0 < r := hlen.trans_le hr.1
      have h1 := key r hr
      have hnn : 0 ≤ K₀ * R * h (b, u) r :=
        nonneg_of_mul_nonneg_right (by linarith [abs_nonneg L] : 0 ≤ r * (K₀ * R * h (b, u) r)) hr0
      calc |L| ≤ r * (K₀ * R * h (b, u) r) := by linarith
        _ ≤ 2 * (ν u)⁻¹ * (K₀ * R * h (b, u) r) := mul_le_mul_of_nonneg_right hr.2 hnn
    have hint := setIntegral_mono_on (f := fun _ => |L|)
      (g := fun r => 2 * (ν u)⁻¹ * (K₀ * R * h (b, u) r))
      (integrableOn_const measure_Icc_lt_top.ne) ((hI.const_mul (K₀ * R)).const_mul _)
      measurableSet_Icc hle
    rw [setIntegral_const, integral_const_mul, integral_const_mul, measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hint
    have h3 : (ν u)⁻¹ * |L| ≤ (ν u)⁻¹ * (R * (2 * K₀ * ∫ r in I u, h (b, u) r)) := by linarith
    exact le_of_mul_le_mul_left h3 hlen
  · refine (key _ hI0).trans (le_of_eq ?_)
    simp only [h]
    ring

end BVBFV
