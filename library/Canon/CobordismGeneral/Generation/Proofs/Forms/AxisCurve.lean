import Canon.CobordismGeneral.Generation.Proofs.Analysis.AxisZoom
import Canon.CobordismGeneral.Generation.Proofs.Analysis.Line
import Canon.Lemmas.CobordismGeneral.FramedFunctions.TieCalculus
import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The curve of an axis

At a critical point let the Hessian be negative on the coordinates before an index `p`, positive on
those after it and have a kernel vector rising in the coordinate `p`.  The points at which the
derivative across this coordinate vanishes form a curve over it, and in the coordinates sheared
along the curve the function has its derivative across this axis zero along it.

## Main results

* `CobordismGeneral.Sites.iteratedDeriv_three_comp_curve`: the cubic term is read by every curve
  with velocity in the kernel.
* `CobordismGeneral.Sites.exists_axisCurve`: the curve.
* `CobordismGeneral.Sites.fderiv_comp_shear`: derivatives across in the sheared coordinates.
-/

open Set Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Sites

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- A function along a line. -/
theorem hasDerivAt_comp_add_smul {x v : E} {t : ℝ} (h : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f (x + t • v) v) t :=
  h.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul x v t)

/-- The derivative in a direction along a line. -/
theorem hasDerivAt_fderiv_comp_add_smul {x v w : E} {t : ℝ} (h : ContDiffAt ℝ 2 f (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • v) w)
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v w) t :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t
    (((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_add_smul x v t))

/-- **The cubic term along the kernel.** At a critical point the third derivative along a curve
whose velocity is in the kernel of the Hessian is the cubic term on the velocity. -/
theorem iteratedDeriv_three_comp_curve {c : ℝ → E} {w : E} {r : ℝ} (hf : ContDiffAt ℝ 3 f (c r))
    (hc : ContDiffAt ℝ 3 c r) (hw : deriv c r = w) (hcrit : fderiv ℝ f (c r) = 0)
    (hker : fderiv ℝ (fderiv ℝ f) (c r) w = 0) :
    iteratedDeriv 3 (f ∘ c) r = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (c r) w w w := by
  rw [FramedFunctions.iteratedDeriv_three_comp hf hc, hw, hcrit, hker]
  simp

end Calculus

variable {N : ℕ} (p : Fin N)

/-- A form positive on a closed set of vectors stable under scaling is there bounded below by a
positive multiple of the square of the norm. -/
theorem exists_pos_mul_sq_le {K : Set (Fin N → ℝ)} (hK : IsClosed K)
    (hs : ∀ (r : ℝ), ∀ v ∈ K, r • v ∈ K) (B : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ)
    (hB : ∀ v ∈ K, v ≠ 0 → 0 < B v v) : ∃ c > 0, ∀ v ∈ K, c * ‖v‖ ^ 2 ≤ B v v := by
  have hcpt : IsCompact (sphere (0 : Fin N → ℝ) 1 ∩ K) := (isCompact_sphere _ _).inter_right hK
  obtain ⟨c, hc, hmin⟩ := hcpt.exists_forall_le' (f := fun v ↦ B v v) (a := (0 : ℝ))
    (by fun_prop) fun v hv ↦ hB v hv.2 (ne_zero_of_mem_unit_sphere ⟨v, hv.1⟩)
  refine ⟨c, hc, fun v hv ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have := hmin (‖v‖⁻¹ • v) ⟨by simp [norm_smul, hn.ne'], hs _ v hv⟩
  simp only [map_smul, smul_apply, smul_eq_mul] at this
  rw [← mul_le_mul_iff_of_pos_left (show (0 : ℝ) < ‖v‖⁻¹ * ‖v‖⁻¹ by positivity)]
  calc ‖v‖⁻¹ * ‖v‖⁻¹ * (c * ‖v‖ ^ 2) = c := by field_simp
    _ ≤ _ := this.trans_eq (by ring)

/-- The signs of a form on the coordinates before an index and on those after it. -/
def IsAxisSigned (B : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ) : Prop :=
  (∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → B v v < 0) ∧
    ∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < B v v

variable {p}

/-- A symmetric form with the signs is nondegenerate across the axis. -/
theorem IsAxisSigned.eq_zero {B : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ}
    (hB : IsAxisSigned p B) (hsym : ∀ u w, B u w = B w u) {v : Fin N → ℝ} (hv : v p = 0)
    (hker : ∀ w, w p = 0 → B v w = 0) : v = 0 := by
  set u : Fin N → ℝ := fun i ↦ if i < p then v i else 0 with hu
  set w : Fin N → ℝ := fun i ↦ if p < i then v i else 0 with hw
  have hsum : u + w = v := before_add_after hv
  have e₁ := hker u (by simp [hu])
  have e₂ := hker w (by simp [hw])
  simp only [← hsum, map_add, add_apply, hsym w u] at e₁ e₂
  have h₁ : u ≠ 0 → B u u < 0 := fun h ↦ hB.1 u h fun i hi ↦ by simp [hu, hi.not_gt]
  have h₂ : w ≠ 0 → 0 < B w w := fun h ↦ hB.2 w h fun i hi ↦ by simp [hw, hi.not_gt]
  rcases eq_or_ne u 0 with hu₀ | hu₀
  · rcases eq_or_ne w 0 with hw₀ | hw₀
    · simp [← hsum, hu₀, hw₀]
    · simp [hu₀] at e₂
      linarith [h₂ hw₀]
  · rcases eq_or_ne w 0 with hw₀ | hw₀
    · simp [hw₀] at e₁
      linarith [h₁ hu₀]
    · linarith [h₁ hu₀, h₂ hw₀]

/-- At a critical point with signs and a kernel vector rising in the coordinate `p` this
coordinate and the derivatives across it have invertible derivative, which takes the kernel vector
to the axis. -/
theorem exists_hasFDerivAt_axisMap {f : (Fin N → ℝ) → ℝ} {y₀ w : Fin N → ℝ}
    (hfy : ContDiffAt ℝ ∞ f y₀) (hsign : IsAxisSigned p (fderiv ℝ (fderiv ℝ f) y₀))
    (hwp : w p = 1) (hker : fderiv ℝ (fderiv ℝ f) y₀ w = 0) :
    ∃ L : (Fin N → ℝ) ≃L[ℝ] Fin N → ℝ, HasFDerivAt
      (fun y i ↦ if i = p then y p else fderiv ℝ f y (Pi.single i 1))
        (L : (Fin N → ℝ) →L[ℝ] Fin N → ℝ) y₀ ∧ L w = Pi.single p 1 := by
  set H := fderiv ℝ (fderiv ℝ f) y₀ with hH
  have hsym := (hfy.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)
  let L : (Fin N → ℝ) →L[ℝ] Fin N → ℝ := ContinuousLinearMap.pi fun i ↦
    if i = p then ContinuousLinearMap.proj p
    else (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin N → ℝ)).comp H
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦ by
    have hvp : v p = 0 := by simpa [L] using congrFun hv p
    refine hsign.eq_zero hsym hvp fun u hu ↦ ?_
    rw [pi_eq_sum_univ' u, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i p with rfl | hi
    · simp [hu]
    · rw [map_smul, show H v (Pi.single i 1) = 0 by simpa [L, hi] using congrFun hv i, smul_zero]
  refine ⟨(LinearMap.linearEquivOfInjective (L : (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ) hL rfl
    ).toContinuousLinearEquiv, hasFDerivAt_pi'.2 fun i ↦ ?_, funext fun i ↦ ?_⟩
  · by_cases h : i = p
    · simp only [h, if_true]
      refine (ContinuousLinearMap.proj p : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      change v p = L v p
      simp [L]
    · simp only [h, if_false]
      refine ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin N → ℝ)).hasFDerivAt.comp y₀
        (((hfy.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
          ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      change H v (Pi.single i 1) = L v i
      simp [L, h]
  · change L w i = _
    by_cases h : i = p
    · subst h
      simp [L, hwp]
    · simp [L, h, hker, H]

/-- **The curve of the axis.** Near a critical point with signs and with the kernel vector `w`
rising in the coordinate `p` the derivative across vanishes along a smooth curve over this
coordinate with velocity `w`, here extended to all its values. -/
theorem exists_axisCurve {f : (Fin N → ℝ) → ℝ} {D : Set (Fin N → ℝ)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) {y₀ w : Fin N → ℝ} (hy : y₀ ∈ D) (hcrit : fderiv ℝ f y₀ = 0)
    (hsign : IsAxisSigned p (fderiv ℝ (fderiv ℝ f) y₀)) (hwp : w p = 1)
    (hker : fderiv ℝ (fderiv ℝ f) y₀ w = 0) :
    ∃ c : ℝ → Fin N → ℝ, ContDiff ℝ ∞ c ∧ (∀ X, c X p = 0) ∧
      Pi.single p (y₀ p) + c (y₀ p) = y₀ ∧ deriv c (y₀ p) = w - Pi.single p 1 ∧
      ∀ᶠ X in 𝓝 (y₀ p), ∀ v, v p = 0 → fderiv ℝ f (Pi.single p X + c X) v = 0 := by
  have hfy : ContDiffAt ℝ ∞ f y₀ := hf.contDiffAt (hD.mem_nhds hy)
  let Φ : (Fin N → ℝ) → Fin N → ℝ := fun y i ↦
    if i = p then y p else fderiv ℝ f y (Pi.single i 1)
  obtain ⟨L', hd, hpre⟩ := exists_hasFDerivAt_axisMap hfy hsign hwp hker
  have hΦ : ContDiffOn ℝ ∞ Φ D := contDiffOn_pi.2 fun i ↦ by
    by_cases h : i = p
    · simp only [Φ, h, if_true]
      exact (contDiff_apply ℝ ℝ p).contDiffOn
    · simp only [Φ, h, if_false]
      exact (hf.fderiv_of_isOpen hD (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hΦat : ContDiffAt ℝ ∞ Φ y₀ := hΦ.contDiffAt (hD.mem_nhds hy)
  change HasFDerivAt Φ _ _ at hd
  let Θ := hΦat.toOpenPartialHomeomorph Φ hd (by simp)
  have hΘ : (Θ : (Fin N → ℝ) → Fin N → ℝ) = Φ := rfl
  have hsrc : y₀ ∈ Θ.source := hΦat.mem_toOpenPartialHomeomorph_source hd (by simp)
  have htgt : Φ y₀ ∈ Θ.target := hΦat.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hΦ₀ : Φ y₀ = Pi.single p (y₀ p) := funext fun i ↦ by
    by_cases h : i = p
    · subst h
      simp [Φ]
    · simp [Φ, h, hcrit]
  have hinv₀ : Θ.symm (Φ y₀) = y₀ := hΘ ▸ Θ.left_inv hsrc
  have hs : ContDiffAt ℝ ∞ Θ.symm (Φ y₀) := hΦat.to_localInverse hd (by simp)
  have hnear : ∀ᶠ q in 𝓝 (Φ y₀), q ∈ Θ.target ∧ Θ.symm q ∈ D ∧ ContDiffAt ℝ ∞ Θ.symm q := by
    have hde : ∀ᶠ y in 𝓝 y₀, fderiv ℝ Φ y ∈
        range ((↑) : ((Fin N → ℝ) ≃L[ℝ] Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] Fin N → ℝ) :=
      (hΦat.continuousAt_fderiv (by simp)).preimage_mem_nhds
        (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L', hd.fderiv.symm⟩)
    have ht : Tendsto Θ.symm (𝓝 (Φ y₀)) (𝓝 y₀) := by
      simpa only [ContinuousAt, hinv₀] using hs.continuousAt
    filter_upwards [Θ.open_target.mem_nhds htgt, ht.eventually (hD.eventually_mem hy),
      ht.eventually hde] with q hq hqD ⟨e', he'⟩
    exact ⟨hq, hqD, Θ.contDiffAt_symm hq
      (hΘ ▸ he' ▸ ((hΦ.contDiffAt (hD.mem_nhds hqD)).differentiableAt (by simp)).hasFDerivAt)
      (hΘ ▸ hΦ.contDiffAt (hD.mem_nhds hqD))⟩
  have hline : Tendsto (fun X : ℝ ↦ (Pi.single p X : Fin N → ℝ)) (𝓝 (y₀ p)) (𝓝 (Φ y₀)) := by
    rw [hΦ₀]
    exact (continuous_single p).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hline.eventually hnear)
  set γ : ℝ → Fin N → ℝ := fun X ↦ Θ.symm (Pi.single p X) - Pi.single p X with hγ
  have hγp : ∀ X ∈ ball (y₀ p) δ, γ X p = 0 := fun X hX ↦ by
    have := congrFun (hΘ ▸ Θ.right_inv (hball X hX).1) p
    simp only [Φ, if_true, Pi.single_eq_same] at this
    simp [hγ, this]
  have hγc : ContDiffOn ℝ ∞ γ (ball (y₀ p) δ) := fun X hX ↦
    (((hball X hX).2.2.comp X (contDiff_single (𝕜 := ℝ) (F' := fun _ ↦ ℝ) ∞ p).contDiffAt).sub
      (contDiff_single (𝕜 := ℝ) (F' := fun _ ↦ ℝ) ∞ p).contDiffAt).contDiffWithinAt
  let χ : ContDiffBump (y₀ p) := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  have hχ : tsupport (χ : ℝ → ℝ) ⊆ ball (y₀ p) δ := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by simp [χ]; linarith)
  refine ⟨fun X ↦ χ X • γ X, contDiff_iff_contDiffAt.2 fun X ↦ ?_, fun X ↦ ?_, ?_, ?_, ?_⟩
  · by_cases hX : X ∈ ball (y₀ p) δ
    · exact χ.contDiffAt.smul (hγc.contDiffAt (isOpen_ball.mem_nhds hX))
    · refine (contDiffAt_const (c := (0 : Fin N → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hX (hχ h)] with Y hY
      simp [hY]
  · by_cases hX : X ∈ ball (y₀ p) δ
    · simp [hγp X hX]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hX (hχ h)]
  · simp [hγ, χ.eventuallyEq_one.self_of_nhds, ← hΦ₀, hinv₀]
  · have hev : (fun X ↦ χ X • γ X) =ᶠ[𝓝 (y₀ p)] γ := by
      filter_upwards [χ.eventuallyEq_one] with X hX
      simp [hX]
    rw [hev.deriv_eq]
    have hsd : HasFDerivAt Θ.symm (L'.symm : (Fin N → ℝ) →L[ℝ] Fin N → ℝ) (Pi.single p (y₀ p)) :=
      hΦ₀ ▸ ((hΦat.hasStrictFDerivAt' hd (by simp)).to_localInverse).hasFDerivAt
    refine ((hsd.comp_hasDerivAt (y₀ p) (hasDerivAt_single p (y₀ p))).sub
      (hasDerivAt_single p (y₀ p))).deriv.trans ?_
    exact congrArg (· - _) (L'.injective ((L'.apply_symm_apply _).trans hpre.symm))
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ), χ.eventuallyEq_one] with X hX hX₁ v hv
    rw [show Pi.single p X + χ X • γ X = Θ.symm (Pi.single p X) by simp [hγ, hX₁],
      pi_eq_sum_univ' v, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i p with rfl | hi
    · simp [hv]
    · have := congrFun (hΘ ▸ Θ.right_inv (hball X hX).1) i
      simp only [Φ, if_neg hi, Pi.single_eq_of_ne hi] at this
      rw [map_smul, this, smul_zero]

section Shear

variable {a : ℝ → Fin N → ℝ} (ha : ContDiff ℝ ∞ a)
include ha

/-- The shear along a curve of the axis has injective differential. -/
theorem injective_fderiv_shear (hap : ∀ X, a X p = 0) (z : Fin N → ℝ) :
    Function.Injective (fderiv ℝ (fun u ↦ u + a (u p)) z) := by
  have hs : DifferentiableAt ℝ (fun u ↦ u + a (u p)) z :=
    ((contDiff_id.add (ha.comp (contDiff_apply ℝ ℝ p))).differentiable (by simp)) z
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hvp : v p = 0 := by
    have h := (hasFDerivAt_pi'.1 hs.hasFDerivAt p).unique
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N ↦ ℝ) p).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by simp [hap]))
    simpa [hv] using (DFunLike.congr_fun h v).symm
  have h := hs.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_add_smul z v 0) (by simp)
  rw [hv] at h
  exact ((hasDerivAt_add_smul (z + a (z p)) v 0).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [hvp, add_right_comm])).unique h

variable {f : (Fin N → ℝ) → ℝ} {D : Set (Fin N → ℝ)} (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
  {z v : Fin N → ℝ} (hz : z + a (z p) ∈ D) (hv : v p = 0)
include hD hf hz hv

/-- Across the axis a function in coordinates sheared along it has the derivative of the
function. -/
theorem fderiv_comp_shear :
    fderiv ℝ (fun u ↦ f (u + a (u p))) z v = fderiv ℝ f (z + a (z p)) v := by
  have hd := (hf.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have hσ : ContDiff ℝ ∞ fun u : Fin N → ℝ ↦ u + a (u p) :=
    contDiff_id.add (ha.comp (contDiff_apply ℝ ℝ p))
  have h₁ := hasDerivAt_comp_add_smul (f := fun u ↦ f (u + a (u p))) (x := z) (v := v) (t := 0)
    (by rw [zero_smul, add_zero]
        exact hd.comp (f := fun u ↦ u + a (u p)) z (hσ.differentiable (by simp) z))
  have h₂ := hasDerivAt_comp_add_smul (f := f) (x := z + a (z p)) (v := v) (t := 0)
    (by simpa using hd)
  simp only [zero_smul, add_zero] at h₁ h₂
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [hv, add_right_comm]))

/-- Across the axis a function in coordinates sheared along it has the second derivative of the
function. -/
theorem fderiv_fderiv_comp_shear :
    fderiv ℝ (fderiv ℝ fun u ↦ f (u + a (u p))) z v v =
      fderiv ℝ (fderiv ℝ f) (z + a (z p)) v v := by
  have hσ : ContDiff ℝ ∞ fun u : Fin N → ℝ ↦ u + a (u p) :=
    contDiff_id.add (ha.comp (contDiff_apply ℝ ℝ p))
  have hd := (hf.contDiffAt (hD.mem_nhds hz)).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  have h₁ := hasDerivAt_fderiv_comp_add_smul (f := fun u ↦ f (u + a (u p))) (x := z) (v := v)
    (w := v) (t := 0)
    (by rw [zero_smul, add_zero]
        exact hd.comp (f := fun u ↦ u + a (u p)) z
          (hσ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
  have h₂ := hasDerivAt_fderiv_comp_add_smul (f := f) (x := z + a (z p)) (v := v) (w := v) (t := 0)
    (by rw [zero_smul, add_zero]; exact hd)
  simp only [zero_smul, add_zero] at h₁ h₂
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [(hasDerivAt_add_smul z v 0).continuousAt.preimage_mem_nhds
    ((hD.preimage hσ.continuous).mem_nhds (by simpa using hz))] with s hs
  rw [fderiv_comp_shear ha hD hf hs hv]
  simp [hv, add_right_comm]

end Shear

end CobordismGeneral.Sites
