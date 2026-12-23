/-
The limit of the normal operator of a curve at an end, in a tube about the orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Linearised
import Canon.Lemmas.EmbeddedContact.Nearby.CoreDistance
import Canon.Lemmas.EmbeddedContact.Nearby.FramedLoop
import Canon.Lemmas.FloerApplications.Taubes.Frames.Potential
import Canon.Lemmas.FloerApplications.Taubes.Surface.Persistence
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The limit of the normal operator in a contact tube

At a puncture the normal operator of a holomorphic curve tends to a linear operator over the closed
orbit.  We compute it in a contact tube about this orbit whose discs are complex along the axis.  It
is given by the linearised equation of the tube in a frame of norm one, which turns with the normal
frame of the curve.

## Main results

* `EmbeddedContact.Flat.IsContactTube.exists_axisField`: sections of the contact planes along the
  axis of a tube.
* `EmbeddedContact.asymptoticPotential_eq_framedLoop`: the operator of an orbit in a frame.
* `EmbeddedContact.exists_eq_framedLoop`: the limit of the normal operator at an end.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {τ ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {b : ℝ → ℂ}

/-- Sections of the contact planes along the axis of a tube. -/
theorem Flat.IsContactTube.exists_axisField (h : IsContactTube α τ ρ Ψ H) (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) : ∃ b : ℝ → ℂ, ContDiff ℝ ∞ b ∧ Function.Periodic b τ ∧
      ∀ t, modelDeriv Ψ (t, 0) (0, b t) = ψ (Ψ (t, 0)) := by
  have hi (t : ℝ) : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (modelDeriv Ψ (t, 0))
      (LinearMap.ker_eq_bot.2 (h.bijective_modelDeriv hα t).1)
      (LinearMap.range_eq_top.2 (h.bijective_modelDeriv hα t).2), rfl⟩
  let W : ℝ × ℂ → ℝ × ℂ := VectorField.mpullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ ψ
  have hW (t : ℝ) : modelDeriv Ψ (t, 0) (W (t, 0)) = ψ (Ψ (t, 0)) := (hi t).self_apply_inverse _
  have hW0 (t : ℝ) : W (t, 0) = (0, (W (t, 0)).2) := by
    refine Prod.ext ?_ rfl
    have h1 := h.form_apply (t, 0) (W (t, 0)) (h.norm_axis_lt t)
    have h2 := hψα (Ψ (t, 0))
    rw [← hW] at h2
    simpa [h.apply_zero] using h1.symm.trans h2
  have hb (t : ℝ) : modelDeriv Ψ (t, 0) (0, (W (t, 0)).2) = ψ (Ψ (t, 0)) := by rw [← hW0, hW]
  refine ⟨fun t => (W (t, 0)).2, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, hb⟩
  · have h1 : ContDiffAt ℝ ∞ W (t, 0) := contMDiffAt_vectorSpace_iff_contDiffAt.1
      (ContMDiffAt.mpullback_vectorField_preimage (hψ _) (h.contMDiffAt (h.norm_axis_lt t)) (hi t)
        (by simp))
    exact (h1.comp t (contDiffAt_id.prodMk contDiffAt_const)).snd
  · have h1 : Ψ (t + τ, 0) = Ψ (t, 0) :=
      ((h.eq_iff (t, 0) (t + τ, 0) (h.norm_axis_lt _) (h.norm_axis_lt _)).2 ⟨rfl, 1, by simp⟩).symm
    have h2 := h.modelDeriv_add_mul (t := t) (h.norm_axis_lt t) 1
    have h3 := hb (t + τ)
    rw [Int.cast_one, one_mul] at h2
    rw [h1, ← hb t, h2] at h3
    have h4 : ((0 : ℝ), (W (t + τ, 0)).2) = (0, (W (t, 0)).2) := (h.bijective_modelDeriv hα t).1 h3
    exact (Prod.ext_iff.1 h4).2

section Axis

variable (h : IsContactTube α τ ρ Ψ H)
  (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w))
  {t : ℝ} (hb : modelDeriv Ψ (t, 0) (0, b t) = ψ (Ψ (t, 0)))
include hΨJ hb

omit [IsManifold (𝓡 3) ∞ M] in
/-- The frame given by a section, in the coordinates of the tube. -/
theorem frameVector_axis (z : ℂ) :
    frameVector J ψ (Ψ (t, 0)) z = modelDeriv Ψ (t, 0) (0, b t * z) := by
  have h1 : ((0 : ℝ), b t * z) = z.re • (0, b t) + z.im • (0, I * b t) := by
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, real_smul]
    linear_combination b t * (re_add_im z).symm
  rw [h1, map_add, map_smul, map_smul, hb]
  have h2 : J (Ψ (t, 0)) (ψ (Ψ (t, 0))) = modelDeriv Ψ (t, 0) (0, I * b t) := by
    rw [← hb]
    exact hΨJ t (b t)
  rw [← h2]
  rfl

include h in
private theorem norm_axisField (hα : IsContactForm o α)
    (h1 : Manifold.extDeriv (𝓡 3) α (Ψ (t, 0)) ![ψ (Ψ (t, 0)), J (Ψ (t, 0)) (ψ (Ψ (t, 0)))] = 1) :
    ‖b t‖ = 1 := by
  have h2 : J (Ψ (t, 0)) (ψ (Ψ (t, 0))) = modelDeriv Ψ (t, 0) (0, I * b t) := by
    rw [← hb]
    exact hΨJ t (b t)
  have h3 := h.extDeriv_apply (h.norm_axis_lt t) (hα.1.differentiableWithinAt _) (0, b t)
    (0, I * b t)
  have h4 : (1 : ℝ) = ⟪I * b t, I * b t⟫ := by
    rw [← h1, h2, ← hb]
    exact h3.trans (by simp)
  rw [real_inner_self_eq_norm_sq, norm_mul, norm_I, one_mul] at h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4.symm

end Axis

/-- **The potential of the operator of an end** in a contact tube. -/
theorem asymptoticPotential_eq_framedLoop [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (h : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ)
    (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w))
    (hb : ContDiff ℝ ∞ b) (hbψ : ∀ t, modelDeriv Ψ (t, 0) (0, b t) = ψ (Ψ (t, 0)))
    (hb1 : ∀ t, ‖b t‖ = 1) (hψ : IsFrameOn α ψ (range fun t => Ψ (t, 0))) {φ : ℝ → M → M}
    (hφ : IsReebFlow α φ) (c t : ℝ) :
    asymptoticPotential α J ψ φ (Ψ (0, 0)) c t =
      framedLoop c 0 (fun t => b (c * t)) (hessian H) t := by
  obtain ⟨Φ, hΦ0, hΦd⟩ := Ends.exists_linearFlow (contDiff_hessian h.contDiff).continuous
  have hΦ (t : ℝ) (v : ℂ) : HasDerivAt (fun s => Φ s v)
      (I * gradient (fun w => quadraticPart H (t, w)) (Φ t v)) t := by
    rw [gradient_quadraticPart h.contDiff]
    simpa using (hΦd t).clm_apply (hasDerivAt_const t v)
  have hx (t : ℝ) : φ t (Ψ (0, 0)) = Ψ (t, 0) := h.flow_apply hα hφ t
  have hbb (t : ℝ) : conj (b t) * b t = 1 := by
    rw [conj_mul', hb1]
    simp
  have hF (s : ℝ) (z : ℂ) :
      framedFlow α J ψ φ (Ψ (0, 0)) s z = conj (b s) * Φ s (b 0 * z) := by
    have h1 : flowDifferential φ s (Ψ (0, 0)) (frameVector J ψ (Ψ (0, 0)) z) =
        frameVector J ψ (Ψ (s, 0)) (conj (b s) * Φ s (b 0 * z)) := by
      rw [frameVector_axis hΨJ (hbψ 0), frameVector_axis hΨJ (hbψ s),
        h.flowDifferential_eq hα hφ hτ.ne' hΦ0 hΦ, ← mul_assoc, mul_comm (b s), hbb, one_mul]
    rw [framedFlow_apply, h1, hx]
    exact frameCoord_frameVector hα hJ hψ (mem_range_self s) _
  have hF' (t : ℝ) : framedFlow α J ψ φ (Ψ (0, 0)) (c * t) =
      conj (b (c * t)) • (Φ (c * t)).comp (b 0 • ContinuousLinearMap.id ℝ ℂ) :=
    ContinuousLinearMap.ext fun z => by simp [hF]
  have hs : HasDerivAt (fun t => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
  have hbd := (hb.differentiable (by simp) (c * t)).hasDerivAt
  obtain ⟨D, hD, h1⟩ : ∃ D : ℂ →L[ℝ] ℂ, (∀ w, D w = c * (conj (deriv b (c * t)) *
      Φ (c * t) (b 0 * w) + conj (b (c * t)) * (I * hessian H (c * t) (Φ (c * t) (b 0 * w))))) ∧
        HasDerivAt (fun t => framedFlow α J ψ φ (Ψ (0, 0)) (c * t)) D t := by
    rw [funext hF']
    refine ⟨_, fun w => ?_, ((conjCLE.hasFDerivAt.comp_hasDerivAt (c * t) hbd).scomp t hs).smul
      (((hΦd (c * t)).scomp t hs).clm_comp
        (hasDerivAt_const t (b 0 • ContinuousLinearMap.id ℝ ℂ)))⟩
    simp
    ring
  have h2 := injective_framedFlow hα hJ hφ hψ (x := Ψ (0, 0))
    (fun t => (hx t).symm ▸ mem_range_self (f := fun t => Ψ (t, 0)) t) (c * t)
  have h3 : (framedFlow α J ψ φ (Ψ (0, 0)) (c * t)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h2)
      (LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective h2)), rfl⟩
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := h3.bijective.2 z
  have h4 : conj (deriv b (c * t)) * b (c * t) + conj (b (c * t)) * deriv b (c * t) = 0 := by
    have h2 := ((conjCLE.hasFDerivAt.comp_hasDerivAt _ hbd).fun_mul hbd).unique
      ((hasDerivAt_const _ (1 : ℂ)).congr_of_eventuallyEq (.of_forall hbb))
    simpa using h2
  have h5 : deriv (fun t => b (c * t)) t = c * deriv b (c * t) := (hbd.scomp t hs).deriv
  have h6 := hbb (c * t)
  rw [asymptoticPotential, h1.deriv, framedLoop_apply, h5, add_zero]
  rw [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h3.inverse_apply_self, hD, hF]
  set x := Φ (c * t) (b 0 * w)
  have h7 : mulI = I • ContinuousLinearMap.id ℝ ℂ := rfl
  have h8 : b (c * t) * (conj (b (c * t)) * x) = x := by linear_combination x * h6
  rw [h7, h8, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  linear_combination (-I * c * x * conj (b (c * t))) * h4 +
    (I * c * conj (deriv b (c * t)) * x) * h6 -
      c * conj (b (c * t)) * hessian H (c * t) x * I_mul_I

/-- A linear equation in a frame that turns more often. -/
private theorem turnedLoop_framedLoop (k : ℤ) {c θ θ' : ℝ} (hθ : c * θ' = θ)
    (hb : Differentiable ℝ b) (hb1 : ∀ t, ‖b t‖ = 1) (B : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) :
    turnedLoop k (fun t => framedLoop c 0 (fun t => b (c * t)) B (t + θ')) t =
      framedLoop c θ (fun t => b (c * t + θ) * exp (2 * Real.pi * k * t * I)) B t := by
  have h0 : c * (t + θ') = c * t + θ := by rw [← hθ]; exact mul_add _ _ _
  have hd (s : ℝ) : HasDerivAt (fun t => b (c * t)) (c * deriv b (c * s)) s :=
    (hb (c * s)).hasDerivAt.scomp s (by simpa using (hasDerivAt_id s).const_mul c)
  have hd' : HasDerivAt (fun t => b (c * t + θ)) (c * deriv b (c * t + θ)) t :=
    (hb (c * t + θ)).hasDerivAt.scomp t
      (by simpa using ((hasDerivAt_id t).const_mul c).add_const θ)
  have he : HasDerivAt (fun t : ℝ => exp (2 * Real.pi * k * t * I))
      (2 * Real.pi * k * I * exp (2 * Real.pi * k * t * I)) t :=
    ((((hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi * k : ℂ)).mul_const
      I).cexp).congr_deriv (by simp; exact mul_comm _ _)
  have h1 : conj (exp (2 * Real.pi * k * t * I)) = exp (-(2 * Real.pi * k * t * I)) := by
    rw [← exp_conj]
    simp [conj_ofNat]
  have h2 : exp (-(2 * Real.pi * k * t * I)) * exp (2 * Real.pi * k * t * I) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have h3 : conj (b (c * t + θ)) * b (c * t + θ) = 1 := by
    rw [conj_mul', hb1]
    simp
  refine ContinuousLinearMap.ext fun z => ?_
  rw [turnedLoop_apply, framedLoop_apply, framedLoop_apply, (hd _).deriv, (hd'.fun_mul he).deriv,
    h0, map_mul (starRingEnd ℂ), h1, add_zero]
  set E := exp (2 * Real.pi * k * t * I)
  set E' := exp (-(2 * Real.pi * k * t * I))
  rw [mul_assoc (b _) E z]
  push_cast
  linear_combination (-(2 * Real.pi * k * z)) * (I_mul_I +
    I * I * (conj (b (c * t + θ)) * b (c * t + θ)) * h2 + I * I * h3)

variable {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l k : v.Domain → ℤ}
  {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T T' : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- The potential of a framed curve is determined by the normal operator. -/
private theorem potential_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : IsFramedCurve α J v σ l e Y T A)
    (h : ∀ f : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior →
      normalOperator α J (fun _ : Unit => v) 0 (frameSection α J v e f) =
        frameForm α J v e Y (surfaceOperator v Y T' f)) {z : v.Domain} (hz : z ∈ v.interior) :
    T' z = T z := by
  obtain ⟨ψ, k, -, hframe⟩ := hv.exists_isLineFrame
  refine ContinuousLinearMap.ext fun c => ?_
  have h1 := congrFun (congrFun ((h (fun _ => c) contMDiffOn_const).symm.trans
    (hv.normalOperator_eq (fun _ => c) contMDiffOn_const)) ()) z
  have h2 (S : v.Domain → ℂ →L[ℝ] ℂ) : surfaceOperator v Y S (fun _ => c) z = S z c := by
    obtain ⟨D, hD, h5⟩ := surfaceOperator_of_mem (X := Y) (T := S) (f := fun _ => c) hz
    have h6 : D = 0 := hD.trans mfderiv_const
    rw [h5, h6]
    simp
  have h3 (S : v.Domain → ℂ →L[ℝ] ℂ) : quotientMap α J (v.map z).2 (e z)
      (frameForm α J v e Y (surfaceOperator v Y S fun _ => c) () z (Y z)) = S z c := by
    have h7 : (Y z)⁻¹ * Y z = 1 := inv_mul_cancel₀ (hv.isSurfaceField.ne_zero _ hz)
    refine (congrArg (fun a => quotientMap α J (v.map z).2 (e z)
      (complexLine α J (v.map z).2 (e z) a)) (?_ : _ = S z c)).trans ?_
    · change surfaceOperator v Y S (fun _ => c) z * conj ((Y z)⁻¹ * Y z) = _
      rw [h7, map_one, mul_one, h2]
    · rw [quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ (hframe.ne_zero _ hz), mul_one]
  rw [← h3 T', ← h3 T, h1]

/-- **The limit of the normal operator at an end** in a contact tube about the orbit. -/
theorem exists_eq_framedLoop [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : IsFramedCurve α J v σ l e Y T A) (h : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ)
    (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w))
    (hψ : IsEndFrame α J v σ ψ) (hframe : IsLineFrame α J ψ v (normalPart α J v) σ k e)
    (hb : ContDiff ℝ ∞ b) (hbψ : ∀ t, modelDeriv Ψ (t, 0) (0, b t) = ψ (Ψ (t, 0)))
    {p : v.Domain} (hp : p ∈ v.punctures) {m : ℕ}
    (hi : v.IsEnd α p (σ p) (range fun t => Ψ (t, 0)) m) : ∃ θ : ℝ, (∀ t, ‖b t‖ = 1) ∧
      (∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((v.map (v.endPoint p (σ p) (r, t))).2, Ψ (m * τ * t + θ, 0)) ∈ W) ∧
      A p = framedLoop (m * τ) θ (fun t => b (m * τ * t + θ) * exp (2 * Real.pi * k p * t * I))
        (hessian H) := by
  have hT1 : T2Space v.Domain := hv.isCurve.2.1
  have : Nonempty M := ⟨Ψ 0⟩
  obtain ⟨φ, hφ, -⟩ := id hn
  choose! C m' hC using hψ.exists_isEnd
  obtain ⟨hm, γ, T', c₀, hγ, hγr, -, hW⟩ := id hi
  obtain ⟨rfl, d, hd⟩ := exists_shift hα (h.isReebOrbit hτ) hγ hγr
  have hc : 0 < m * T' := mul_pos (Nat.cast_pos.2 hm) hτ
  have hCp : C p = range fun t => Ψ (t, 0) := ((hC p hp).1.unique hi).2.1
  have hb1 (t : ℝ) : ‖b t‖ = 1 :=
    norm_axisField h hΨJ (hbψ t) hα ((hC p hp).2 _ (hCp ▸ mem_range_self t))
  have hψ0 : IsFrameOn α ψ (range fun t => Ψ (t, 0)) := by
    rintro _ ⟨t, rfl⟩
    refine ⟨hψ.contact_apply _, fun h0 => zero_ne_one (α := ℝ) ?_⟩
    rw [← (hC p hp).2 _ (hCp ▸ mem_range_self t)]
    exact ((Manifold.extDeriv (𝓡 3) α (Ψ (t, 0))).map_coord_zero 0 h0).symm
  have hx (p' : v.Domain) (hp' : p' ∈ v.punctures) : ∃ (x : M) (s θ : ℝ), (0 < s ∧ φ s x = x ∧
      ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((v.map (v.endPoint p' (σ p') (r, t))).2, φ (s * (t + θ)) x) ∈ W) ∧
      (p' = p → x = Ψ (0, 0) ∧ s = m * T' ∧ m * T' * θ = c₀ + d) := by
    by_cases hpp : p' = p
    · subst hpp
      have h1 : m * T' * ((c₀ + d) / (m * T')) = c₀ + d := mul_div_cancel₀ _ hc.ne'
      refine ⟨Ψ (0, 0), m * T', (c₀ + d) / (m * T'), ⟨hc, ?_, fun W hWd => (hW W hWd).mono
        fun r hr t => ?_⟩, fun _ => ⟨rfl, rfl, h1⟩⟩
      · rw [h.flow_apply hα hφ]
        exact ((h.eq_iff (0, 0) (m * T', 0) (h.norm_axis_lt _) (h.norm_axis_lt _)).2
          ⟨rfl, m, by simp⟩).symm
      · have h2 := hr t
        rw [hd] at h2
        rw [h.flow_apply hα hφ, mul_add, h1]
        convert h2 using 4
        ring
    · obtain ⟨⟨hm', γ', s, c', hγ', -, -, hW'⟩, -⟩ := hC p' hp'
      have hs : 0 < m' p' * s := mul_pos (Nat.cast_pos.2 hm') hγ'.1
      refine ⟨γ' 0, m' p' * s, c' / (m' p' * s), ⟨hs, ?_, fun W hWd => (hW' W hWd).mono
        fun r hr t => ?_⟩, fun h => (hpp h).elim⟩
      · rw [flow_trajectory hα hφ hγ'.2.1, add_zero]
        exact (hγ'.2.2.1.nat_mul (m' p')).eq
      · rw [flow_trajectory hα hφ hγ'.2.1, add_zero, mul_add, mul_div_cancel₀ _ hs.ne', add_comm]
        exact hr t
  choose! x s θ' hx hxp using hx
  obtain ⟨h1, h2, h3⟩ := hxp p hp rfl
  obtain ⟨T₁, hT₁, hop⟩ := exists_isSurfacePotential_normalOperator hα hn hJ hv.isCurve
    hv.injective_curveDeriv hC hψ.contMDiff hψ.contact_apply hframe hv.isSurfaceField hφ hx
  refine ⟨c₀ + d, hb1, fun W hWd => (hW W hWd).mono fun r hr t => ?_, ?_⟩
  · have h4 := hr t
    rw [hd] at h4
    convert h4 using 4
    ring
  · have h4 (z : v.Domain) (hz : z ∈ v.interior) : T₁ z = T z :=
      potential_eq hα hJ hv (fun f hf => by
        refine (hop 0 f hf).trans (congrArg (fun S => frameForm α J v e Y
          (surfaceOperator v Y S f)) (funext fun z => ?_))
        rw [Pi.zero_apply, zero_div]
        exact (congrArg (T₁ z - ·) (zero_smul ℝ _)).trans (sub_zero _)) hz
    funext t
    have h5 := hv.isSurfacePotential.norm_limit_sub_le hT₁ (c := 0)
      (fun z hz => by rw [h4 z hz, sub_self, norm_zero]) hp t
    rw [← sub_eq_zero.1 (norm_le_zero_iff.1 h5), ← turnedLoop_framedLoop (k p) h3
      (hb.differentiable (by simp)) hb1]
    refine congrFun (congrArg (turnedLoop (k p)) (funext fun t => ?_)) t
    rw [h1, h2]
    exact asymptoticPotential_eq_framedLoop hα hJ h hτ hΨJ hb hbψ hb1 hψ0 hφ _ _

end EmbeddedContact
