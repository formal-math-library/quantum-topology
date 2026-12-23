/-
The logarithm of the length of the covector along a disc.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.ContactCurves.ConormalDGA.BoundaryTangent
import Canon.Lemmas.ContactCurves.ConormalDGA.ReebComponents
import Canon.Lemmas.KnotContact.StripMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The level of a disc in the symplectisation

For a disc `u = (q, p)` the level `t = log ‖p‖` has the partial derivatives `∂t/∂x = β(∂/∂y)` and
`∂t/∂y = -β(∂/∂x)`, `β` being the pull-back of the contact form, so that its normal derivative
vanishes on the boundary and its Laplacian is not negative.

* `ContactCurves.ConormalDGA.hasDerivWithinAt_level`,
  `ContactCurves.ConormalDGA.hasDerivWithinAt_horizontal`: derivatives along paths.
* `ContactCurves.ConormalDGA.horizontal_one_eq_zero`: on the boundary `β(∂/∂x) = 0`.
* `ContactCurves.ConormalDGA.laplacian_nonneg`.
* `ContactCurves.ConormalDGA.exists_level_le`: the growth at the ends.
-/

open Set Filter
open scoped RealInnerProductSpace Topology ContDiff
open Complex (I)

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J)

/-- The level of the disc in the symplectisation. -/
def level (z : ℂ) : ℝ :=
  Real.log ‖(D.toFun z).2‖

/-- The pull-back of the contact form to the disc, on the vector `h`. -/
def horizontal (h z : ℂ) : ℝ :=
  ⟪(D.toFun z).2, (fderivWithin ℝ D.toFun upperHalf z h).1⟫ * ‖(D.toFun z).2‖⁻¹

/-- Near a point of the domain there is no puncture. -/
theorem puncturedHalf_mem_nhdsWithin {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    puncturedHalf D.puncture ∈ 𝓝[upperHalf] z := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((Set.finite_range fun i => (D.puncture i : ℂ)).isClosed.isOpen_compl.mem_nhds
      (x := z) (by rintro ⟨i, hi⟩; exact hz.2 i hi.symm))] with w hw hw'
  exact ⟨hw, fun i e => hw' ⟨i, e.symm⟩⟩

/-- The disc is smooth up to the boundary. -/
theorem contDiffWithinAt_toFun {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    ContDiffWithinAt ℝ ∞ D.toFun upperHalf z :=
  (D.contDiffOn z hz).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin D hz)

/-- Its derivative is differentiable up to the boundary. -/
theorem hasFDerivWithinAt_fderiv {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    HasFDerivWithinAt (fderivWithin ℝ D.toFun upperHalf)
      (fderivWithin ℝ (fderivWithin ℝ D.toFun upperHalf) upperHalf z) upperHalf z :=
  (((contDiffWithinAt_toFun D hz).fderivWithin_right (m := 1)
    (fun w (hw : 0 ≤ w.im) => uniqueDiffWithinAt_upper hw) (WithTop.coe_le_coe.2 le_top)
      hz.1).differentiableWithinAt one_ne_zero).hasFDerivWithinAt

/-- The second derivative is symmetric. -/
theorem fderiv_fderiv_symm {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) (a b : ℂ) :
    fderivWithin ℝ (fderivWithin ℝ D.toFun upperHalf) upperHalf z a b =
      fderivWithin ℝ (fderivWithin ℝ D.toFun upperHalf) upperHalf z b a := by
  have hc : z ∈ closure (interior upperHalf) := by
    have hconv : Convex ℝ upperHalf :=
      convex_halfSpace_ge Complex.imCLM.toLinearMap.isLinear 0
    have hne : (interior upperHalf).Nonempty :=
      ⟨I, interior_maximal (t := {w : ℂ | 0 < w.im}) (fun w (hw : 0 < w.im) => hw.le)
        (isOpen_lt continuous_const Complex.continuous_im) (by simp)⟩
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hz.1
  exact (contDiffWithinAt_toFun D hz).isSymmSndFDerivWithinAt
    (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    (fun w (hw : 0 ≤ w.im) => uniqueDiffWithinAt_upper hw) hc hz.1 a b

/-- The derivative across is `J` times that along. -/
theorem fderiv_one {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    fderivWithin ℝ D.toFun upperHalf z 1 =
      -J (D.toFun z) (fderivWithin ℝ D.toFun upperHalf z I) :=
  eq_neg_of_add_eq_zero_left (D.holomorphic z hz)

/-- `∂t/∂x` is `β(∂/∂y)`. -/
theorem radial_one {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    ⟪(D.toFun z).2, (fderivWithin ℝ D.toFun upperHalf z 1).2⟫ / ‖(D.toFun z).2‖ ^ 2 =
      horizontal D I z := by
  rw [fderiv_one D hz, Prod.snd_neg, inner_neg_right, neg_div,
    inner_apply_snd D.cylindrical (D.fibre_ne_zero z hz), neg_neg]
  rfl

/-- `∂t/∂y` is `-β(∂/∂x)`. -/
theorem radial_I {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    ⟪(D.toFun z).2, (fderivWithin ℝ D.toFun upperHalf z I).2⟫ / ‖(D.toFun z).2‖ ^ 2 =
      -horizontal D 1 z := by
  rw [horizontal, fderiv_one D hz, Prod.fst_neg, inner_neg_right, neg_mul, neg_neg,
    inner_apply_fst D.cylindrical (D.fibre_ne_zero z hz)]

variable {c : ℝ → ℂ} {c' : ℂ} {s : Set ℝ} {x : ℝ}

/-- The derivative of the level along a path of the upper half plane. -/
theorem hasDerivWithinAt_level (hc : HasDerivWithinAt c c' s x) (hs : MapsTo c s upperHalf)
    (hx : c x ∈ puncturedHalf D.puncture) :
    HasDerivWithinAt (fun t => level D (c t))
      (⟪(D.toFun (c x)).2, (fderivWithin ℝ D.toFun upperHalf (c x) c').2⟫ /
        ‖(D.toFun (c x)).2‖ ^ 2) s x := by
  have hn := norm_ne_zero_iff.2 (D.fibre_ne_zero _ hx)
  have h := (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivWithinAt x
    (((contDiffWithinAt_toFun D hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt x hc hs)
  have h2 := ((h.norm_sq).log (pow_ne_zero 2 hn)).const_mul (2⁻¹ : ℝ)
  refine (h2.congr_deriv ?_).congr (fun t _ => ?_) ?_
  · simp only [ContinuousLinearMap.coe_snd', Function.comp_apply]
    field_simp
  · simp only [level, ContinuousLinearMap.coe_snd', Function.comp_apply, Real.log_pow]
    ring
  · simp only [level, ContinuousLinearMap.coe_snd', Function.comp_apply, Real.log_pow]
    ring

/-- The derivative of `β(h)` along a path of the upper half plane. -/
theorem hasDerivWithinAt_horizontal (h : ℂ) (hc : HasDerivWithinAt c c' s x)
    (hs : MapsTo c s upperHalf) (hx : c x ∈ puncturedHalf D.puncture) :
    HasDerivWithinAt (fun t => horizontal D h (c t))
      ((⟪(fderivWithin ℝ D.toFun upperHalf (c x) c').2,
            (fderivWithin ℝ D.toFun upperHalf (c x) h).1⟫ +
          ⟪(D.toFun (c x)).2,
            (fderivWithin ℝ (fderivWithin ℝ D.toFun upperHalf) upperHalf (c x) c' h).1⟫) *
          ‖(D.toFun (c x)).2‖⁻¹ -
        horizontal D h (c x) * (⟪(D.toFun (c x)).2,
          (fderivWithin ℝ D.toFun upperHalf (c x) c').2⟫ / ‖(D.toFun (c x)).2‖ ^ 2)) s x := by
  have hn := norm_ne_zero_iff.2 (D.fibre_ne_zero _ hx)
  have hp := (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivWithinAt x
    (((contDiffWithinAt_toFun D hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt x hc hs)
  have hq := (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivWithinAt x
    (((ContinuousLinearMap.apply ℝ Phase h).hasFDerivAt.comp_hasFDerivWithinAt (c x)
      (hasFDerivWithinAt_fderiv D hx)).comp_hasDerivWithinAt x hc hs)
  have h2 := (hp.inner ℝ hq).mul
    ((hp.norm_sq.sqrt (pow_ne_zero 2 hn)).inv (by simpa [Real.sqrt_sq (norm_nonneg _)] using hn))
  refine (h2.congr_deriv ?_).congr (fun t _ => ?_) ?_
  · simp only [horizontal, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.apply_apply, Function.comp_apply,
      Real.sqrt_sq (norm_nonneg _), Pi.inv_apply]
    field_simp
    ring
  · simp [horizontal, Real.sqrt_sq (norm_nonneg _)]
  · simp [horizontal, Real.sqrt_sq (norm_nonneg _)]

/-- On the boundary `β(∂/∂x)` vanishes: the lift is Legendrian. -/
theorem horizontal_one_eq_zero {r : ℝ} (hr : (r : ℂ) ∈ puncturedHalf D.puncture) :
    horizontal D 1 r = 0 := by
  obtain ⟨-, σ, hσ, hp⟩ := D.boundary r fun i e => hr.2 i (by simp [e])
  have hγ : HasDerivWithinAt (fun t : ℝ => (D.toFun t).1)
      (fderivWithin ℝ D.toFun upperHalf r 1).1 Set.univ r :=
    (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivWithinAt r
      (((contDiffWithinAt_toFun D hr).differentiableWithinAt (by simp)).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt r (by simpa using
          ((hasDerivAt_id r).ofReal_comp).hasDerivWithinAt (s := Set.univ))
        fun t _ => by simp [upperHalf])
  have hev : ∀ᶠ t in 𝓝 r, (D.toFun (t : ℝ)).1 ∈ range (K 0) := by
    filter_upwards [(Set.finite_range D.puncture).isClosed.isOpen_compl.mem_nhds
      (x := r) (by rintro ⟨i, hi⟩; exact hr.2 i (by simp [hi]))] with t ht
    obtain ⟨-, τ, hτ, -⟩ := D.boundary t fun i e => ht ⟨i, e.symm⟩
    exact ⟨τ, hτ⟩
  rw [horizontal, inner_deriv_eq_zero K hp (γ := fun t : ℝ => (D.toFun t).1) hσ.symm
    (hasDerivWithinAt_univ.1 hγ) hev, zero_mul]

/-- The Laplacian `∂x β(∂/∂y) - ∂y β(∂/∂x)` of the level is not negative. -/
theorem laplacian_nonneg {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    0 ≤ ((⟪(fderivWithin ℝ D.toFun upperHalf z 1).2,
            (fderivWithin ℝ D.toFun upperHalf z I).1⟫ +
          ⟪(D.toFun z).2,
            (fderivWithin ℝ (fderivWithin ℝ D.toFun upperHalf) upperHalf z 1 I).1⟫) *
          ‖(D.toFun z).2‖⁻¹ -
        horizontal D I z * (⟪(D.toFun z).2,
          (fderivWithin ℝ D.toFun upperHalf z 1).2⟫ / ‖(D.toFun z).2‖ ^ 2)) -
      ((⟪(fderivWithin ℝ D.toFun upperHalf z I).2,
            (fderivWithin ℝ D.toFun upperHalf z 1).1⟫ +
          ⟪(D.toFun z).2,
            (fderivWithin ℝ (fderivWithin ℝ D.toFun upperHalf) upperHalf z I 1).1⟫) *
          ‖(D.toFun z).2‖⁻¹ -
        horizontal D 1 z * (⟪(D.toFun z).2,
          (fderivWithin ℝ D.toFun upperHalf z I).2⟫ / ‖(D.toFun z).2‖ ^ 2)) := by
  have hn := norm_pos_iff.2 (D.fibre_ne_zero z hz)
  have key := le_liouvillePairing D.cylindrical (D.fibre_ne_zero z hz)
    (fderivWithin ℝ D.toFun upperHalf z I)
  rw [← fderiv_one D hz, radial_I D hz, liouvillePairing] at key
  change ‖(D.toFun z).2‖ * ((-horizontal D 1 z) ^ 2 + horizontal D I z ^ 2) ≤ _ at key
  rw [fderiv_fderiv_symm D hz 1 I, radial_one D hz, radial_I D hz]
  have e : (‖(D.toFun z).2‖ * ((-horizontal D 1 z) ^ 2 + horizontal D I z ^ 2)) *
      ‖(D.toFun z).2‖⁻¹ = (-horizontal D 1 z) ^ 2 + horizontal D I z ^ 2 := by
    field_simp
  have := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hn.le)
  rw [e] at this
  linarith

/-- At an end over the chord `c` the level is at most `c.length / π * log |z - x|` and a
constant. -/
theorem exists_level_le {x σ : ℝ} {c : ReebChord K} 
    (h : IsAsymptoticTo D.toFun x σ c) :
    ∃ M R : ℝ, ∀ z ∈ puncturedHalf D.puncture, z ≠ x → R ≤ σ * Real.log ‖z - x‖ →
      level D z ≤ c.length / Real.pi * Real.log ‖z - x‖ + M := by
  obtain ⟨a, -, hd⟩ := h
  obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
  refine ⟨Real.log (|a| * ‖c.start.2‖ + |C| + 1), max R 0, fun z hz hx hR => ?_⟩
  have hne : z - x ≠ 0 := sub_ne_zero.2 hx
  have hw : Complex.log (z - x) ∈ endStrip := by
    rw [endStrip, Set.mem_ofPred_eq, Complex.log_im]
    exact ⟨Complex.arg_nonneg_iff.2 (by simpa using hz.1), Complex.arg_le_pi _⟩
  have hb := hC _ hw (by simpa [Complex.log_re] using (le_max_left _ _).trans hR)
  rw [norm_iteratedFDerivWithin_zero, Complex.exp_log hne, add_sub_cancel, Complex.log_re,
    Prod.norm_def] at hb
  replace hb := (le_max_right _ _).trans hb
  set p := (D.toFun z).2
  set E := Real.exp (c.length / Real.pi * Real.log ‖z - x‖)
  have hE : 0 < E := Real.exp_pos _
  have h1 : Real.exp (-δ * (σ * Real.log ‖z - x‖)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [(le_max_right R 0).trans hR])
  have h2 : ‖E⁻¹ • p - a • c.start.2‖ ≤ |C| := hb.trans <| by
    nlinarith [abs_nonneg C, le_abs_self C, Real.exp_pos (-δ * (σ * Real.log ‖z - x‖))]
  have h3 : ‖p‖ ≤ E * (|a| * ‖c.start.2‖ + |C| + 1) := by
    have := (norm_le_norm_add_norm_sub' (E⁻¹ • p) (a • c.start.2))
    rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hE.le, Real.norm_eq_abs] at this
    have h4 := mul_le_mul_of_nonneg_left this hE.le
    rw [← mul_assoc, mul_inv_cancel₀ hE.ne', one_mul] at h4
    nlinarith
  calc level D z ≤ Real.log (E * (|a| * ‖c.start.2‖ + |C| + 1)) :=
        Real.log_le_log (norm_pos_iff.2 (D.fibre_ne_zero z hz)) h3
    _ = _ := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp]

end ContactCurves.ConormalDGA

end
