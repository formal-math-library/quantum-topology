/-
The quadratic part of a function on a tube.
-/
import Canon.Lemmas.EmbeddedContact.Flat.CutDisc
import Canon.Lemmas.EmbeddedContact.Flat.Narrowed
import Canon.Lemmas.EmbeddedContact.Flat.TubeFrame

/-!
# The quadratic part of a function on a tube

A function on a tube that vanishes on the axis to the second order is changed in narrow tubes to its
quadratic part.  The difference vanishes on the axis to the third order.  So the second derivatives
of the changed functions in the planes are near those on the axis, uniformly in the tube.

## Main results

* `EmbeddedContact.Flat.iteratedFDeriv_sub_quadraticPart`: the difference.
* `EmbeddedContact.Flat.exists_norm_fderiv_fibreGradient_sub_le`: the second derivatives.
-/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {T : ℝ} {H : ℝ × ℂ → ℝ}

theorem periodic_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℂ → V}
    (hp : ∀ t z, f (t + T, z) = f (t, z)) (t : ℝ) (z : ℂ) :
    fderiv ℝ f (t + T, z) = fderiv ℝ f (t, z) := by
  have h1 : (fun p => f (p + (T, 0))) = f := funext fun p => by
    rw [← hp p.1 p.2]
    exact congrArg f (Prod.ext rfl (add_zero p.2))
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (t, z)) (T, (0 : ℂ))
  rw [h1, Prod.mk_add_mk, add_zero] at h2
  exact h2.symm

theorem quadraticPart_axis (H : ℝ × ℂ → ℝ) (t : ℝ) : quadraticPart H (t, 0) = 0 := by
  simp [quadraticPart_eq_fibreDeriv]

theorem quadraticPart_add_period (hp : ∀ t z, H (t + T, z) = H (t, z)) (t : ℝ) (z : ℂ) :
    quadraticPart H (t + T, z) = quadraticPart H (t, z) := by
  simp only [quadraticPart, hp]

section

variable (hH : ContDiff ℝ ∞ H)
include hH

theorem contDiff_quadraticPart : ContDiff ℝ ∞ (quadraticPart H) := by
  rw [funext (quadraticPart_eq hH)]
  exact contDiff_quadratic (contDiff_hessian hH)

theorem fderiv_quadraticPart (t : ℝ) : fderiv ℝ (quadraticPart H) (t, 0) = 0 := by
  rw [funext (quadraticPart_eq hH)]
  exact fderiv_quadratic (contDiff_hessian hH) t

theorem hessian_quadraticPart (t : ℝ) : hessian (quadraticPart H) t = hessian H t := by
  have h1 := (hasFDerivAt_gradient (contDiff_quadraticPart hH) (fderiv_quadraticPart hH) t).comp
    (0 : ℂ) (hasFDerivAt_prodMk_right t (0 : ℂ))
  have h2 : (fun p : ℝ × ℂ => gradient (fun w => quadraticPart H (p.1, w)) p.2) ∘
      (fun z => (t, z)) = hessian H t := funext fun z => gradient_quadraticPart hH t z
  rw [h2] at h1
  exact ContinuousLinearMap.ext fun z => congrArg (· z) (h1.unique (hessian H t).hasFDerivAt)

/-- Far from the axis nothing is changed. -/
theorem fderiv_flattened_eq {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℂ} (hp : 2 * δ ≤ ‖p.2‖) :
    fderiv ℝ (flattened δ H) p = fderiv ℝ H p := by
  have h1 : EqOn (fderiv ℝ (flattened δ H)) (fderiv ℝ H) {q | 2 * δ < ‖q.2‖} := fun q hq => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hq] with x hx
    exact flattened_eq hδ (le_of_lt hx)
  refine h1.closure ((contDiff_flattened hH δ).continuous_fderiv (by simp))
    (hH.continuous_fderiv (by simp)) ?_
  have h2 : {q : ℝ × ℂ | 2 * δ < ‖q.2‖} = Prod.snd ⁻¹' (Metric.closedBall (0 : ℂ) (2 * δ))ᶜ := by
    ext q
    simp
  rw [h2, ← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd, closure_compl,
    interior_closedBall _ (by positivity)]
  simpa using hp

/-- The second derivatives on the axis. -/
theorem fderiv_fderiv_axis (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) (t : ℝ) (u w : ℝ × ℂ) :
    fderiv ℝ (fderiv ℝ H) (t, 0) u w = ⟪hessian H t u.2, w.2⟫ := by
  have h2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (t, 0)) (t, 0) :=
    ((hH.fderiv_right (m := ∞) le_rfl).differentiable (by simp) _).hasFDerivAt
  have h3 : fderiv ℝ (fderiv ℝ H) (t, 0) (1, 0) = 0 :=
    (h2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall h1))
  have h4 (u : ℝ × ℂ) : u = u.1 • (1, 0) + (0, u.2) := Prod.ext (by simp) (by simp)
  have h5 : fderiv ℝ (fderiv ℝ H) (t, 0) (0, u.2) (1, 0) = 0 := by
    have h5 := (hH.contDiffAt (x := (t, 0)).isSymmSndFDerivAt
      (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq (0, u.2) (1, 0)
    rw [h5, h3]
    rfl
  rw [inner_hessian]
  conv_lhs => rw [h4 u, map_add, map_smul, h3, smul_zero, zero_add, h4 w, map_add, map_smul, h5,
    smul_zero, zero_add]

/-- A function minus its quadratic part vanishes on the axis to the third order. -/
theorem iteratedFDeriv_sub_quadraticPart (h0 : ∀ t, H (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) : ∀ j < 3, ∀ t,
      iteratedFDeriv ℝ j (fun q => H q - quadraticPart H q) (t, 0) = 0 := by
  have hQ := contDiff_quadraticPart hH
  have hd : fderiv ℝ (fun q => H q - quadraticPart H q) =
      fun p => fderiv ℝ H p - fderiv ℝ (quadraticPart H) p := funext fun p =>
    fderiv_fun_sub (hH.differentiable (by simp) _) (hQ.differentiable (by simp) _)
  intro j hj t
  rw [← norm_eq_zero]
  interval_cases j
  · rw [norm_iteratedFDeriv_zero, h0, quadraticPart_axis, sub_self, norm_zero]
  · rw [norm_iteratedFDeriv_one, congrFun hd, h1, fderiv_quadraticPart hH, sub_self, norm_zero]
  · have h2 : fderiv ℝ (fderiv ℝ fun q => H q - quadraticPart H q) (t, 0) = 0 := by
      rw [hd, fderiv_fun_sub ((hH.fderiv_right (m := ∞) le_rfl).differentiable (by simp) _)
        ((hQ.fderiv_right (m := ∞) le_rfl).differentiable (by simp) _)]
      refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
      rw [_root_.sub_apply, _root_.sub_apply, fderiv_fderiv_axis hH h1,
        fderiv_fderiv_axis hQ (fderiv_quadraticPart hH), hessian_quadraticPart hH, sub_self]
      rfl
    rw [← norm_fderiv_fderiv, h2]
    exact ContinuousLinearMap.opNorm_zero

/-- **The second derivatives** of the changed functions in the planes are near those on the axis. -/
theorem exists_norm_fderiv_fibreGradient_sub_le (hT : 0 < T)
    (hp : ∀ t z, H (t + T, z) = H (t, z)) (h0 : ∀ t, H (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) (c : ℝ) :
    ∃ C, 0 < C ∧ ∀ δ, 0 < δ → δ ≤ 1 → c * δ ≤ 1 → ∀ p : ℝ × ℂ, ‖p.2‖ ≤ c * δ → ∀ w : ℂ,
      ‖fderiv ℝ (fun q => fibreGradient (fderiv ℝ (flattened δ H) q)) p (0, w) - hessian H p.1 w‖ ≤
        C * δ * ‖w‖ := by
  have hQ := contDiff_quadraticPart hH
  obtain ⟨C, hC, h2⟩ := exists_norm_iteratedFDeriv_smul_le (contDiff_cutoff 1) hT (hH.sub hQ)
    (fun t z => by rw [hp, quadraticPart_add_period hp]) (iteratedFDeriv_sub_quadraticPart hH h0 h1)
    c 2
  refine ⟨(‖fibreGradient‖ + 1) * C, by positivity, fun δ hδ hδ1 hδc p hpc w => ?_⟩
  have h3 := h2 δ hδ hδ1 hδc p hpc
  set θ := fun q : ℝ × ℂ => cutoff 1 (δ⁻¹ • q.2) • (H q - quadraticPart H q)
  have hθ : ContDiff ℝ ∞ θ := ((contDiff_cutoff 1).comp (by fun_prop)).smul (hH.sub hQ)
  have h4 : flattened δ H = fun q => quadraticPart H q + θ q := funext fun q => by
    change _ = _ + cutoff 1 (δ⁻¹ • q.2) * _
    rw [← cutoff_eq_cutoff_one hδ]
    rfl
  have h5 (q : ℝ × ℂ) : fibreGradient (fderiv ℝ (flattened δ H) q) =
      hessian H q.1 q.2 + fibreGradient (fderiv ℝ θ q) := by
    rw [h4, fderiv_fun_add (hQ.differentiable (by simp) _) (hθ.differentiable (by simp) _), map_add,
      ← gradient_eq_fibreGradient hQ, gradient_quadraticPart hH]
  have h6 := ((hθ.fderiv_right (m := ∞) le_rfl).differentiable (by simp) p).hasFDerivAt
  have h7 : HasFDerivAt (fun q : ℝ × ℂ => hessian H q.1 q.2) _ p :=
    (((contDiff_hessian hH).comp contDiff_fst).clm_apply contDiff_snd).differentiable (by simp) p
      |>.hasFDerivAt
  have h8 : fderiv ℝ (fun q : ℝ × ℂ => hessian H q.1 q.2) p (0, w) = hessian H p.1 w := by
    have h8 := HasFDerivAt.comp (f := fun z => (p.1, z)) p.2 h7 (hasFDerivAt_prodMk_right p.1 p.2)
    exact congrArg (· w) (h8.unique (hessian H p.1).hasFDerivAt)
  have h9 : HasFDerivAt (fun q => fibreGradient (fderiv ℝ θ q))
      (fibreGradient.comp (fderiv ℝ (fderiv ℝ θ) p)) p := fibreGradient.hasFDerivAt.comp p h6
  rw [funext h5, (h7.fun_add h9).fderiv, _root_.add_apply, h7.fderiv.symm, h8, add_sub_cancel_left]
  have h10 : ‖fderiv ℝ (fderiv ℝ θ) p‖ ≤ C * δ := by
    rw [norm_fderiv_fderiv]
    exact le_of_mul_le_mul_right (h3.trans_eq (by ring)) (by positivity : 0 < δ ^ 2)
  change ‖fibreGradient (fderiv ℝ (fderiv ℝ θ) p (0, w))‖ ≤ _
  calc _ ≤ ‖fibreGradient‖ * (‖fderiv ℝ (fderiv ℝ θ) p‖ * ‖((0 : ℝ), w)‖) :=
        (fibreGradient.le_opNorm _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (‖fibreGradient‖ + 1) * (C * δ * ‖w‖) := by
        gcongr
        · linarith
        · simp
    _ = _ := by ring

end

end EmbeddedContact.Flat
