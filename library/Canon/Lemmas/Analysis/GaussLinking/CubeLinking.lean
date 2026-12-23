import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# Linking of curves in a coordinate cube, seen through a chart

Two closed curves in the coordinate cube `[-3, 3]³` whose plane projections cross are compared
by their heights at the crossings of the projections.  If the first curve is above the second at
every crossing, the two curves are unlinked; if it is below at exactly one transversal crossing,
their Gauss linking integral is `∓ 4π`.  Both statements are proved for the images of the curves
under a map `Φ` that is injective on the cube, so that they apply to curves in a chart.

The proofs lift the first curve to the top face of the cube and push the second one to the
bottom face; the curves meet at most once on the way, and the jump formula
`GaussLinking.gaussLinking_jump` gives the change of the integral.  In the end the first curve
is shrunk to a point inside the top face.

## Main results

* `GaussLinking.gaussLinking_const_right`, `GaussLinking.gaussLinking_const_left`: a constant
  curve has Gauss linking integral zero with every curve.
* `GaussLinking.gaussLinking_eq_zero_of_contraction`: a curve that can be shrunk radially, off
  a second curve, is not linked with it.
* `GaussLinking.gaussLinking_comp_eq_zero_of_above`: curves one above the other are unlinked.
* `GaussLinking.gaussLinking_comp_eq_of_one_below`: the value for one crossing of the other
  kind.
-/

open MeasureTheory Set

open scoped ContDiff

namespace GaussLinking

/-- The Gauss linking integral with a constant curve vanishes. -/
theorem gaussLinking_const_right (T : ℝ) (c : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    gaussLinking T c (fun _ => p) = 0 := by
  have h : ∀ s t, gaussIntegrand (deriv c s) (deriv (fun _ : ℝ => p) t) (c s - p) = 0 := by
    intro s t
    rw [deriv_const]
    simp [gaussIntegrand, det3]
  unfold gaussLinking
  simp only [h, intervalIntegral.integral_zero]

/-- The Gauss linking integral of a constant curve with any curve vanishes. -/
theorem gaussLinking_const_left (T : ℝ) (c : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    gaussLinking T (fun _ => p) c = 0 := by
  have h : ∀ s t, gaussIntegrand (deriv (fun _ : ℝ => p) s) (deriv c t) (p - c t) = 0 := by
    intro s t
    rw [deriv_const]
    simp [gaussIntegrand, det3]
  unfold gaussLinking
  simp only [h, intervalIntegral.integral_zero]

/-- **Contraction.** A closed curve `c` is not linked with the image under `Φ` of a closed curve
`γ` that can be shrunk radially to the origin with images avoiding `c`. -/
theorem gaussLinking_eq_zero_of_contraction {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {c γ : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 2 c) (hγ : ContDiff ℝ 2 γ)
    (hpc : Function.Periodic c 1) (hpγ : Function.Periodic γ 1)
    (hne : ∀ ρ ∈ Icc (0:ℝ) 1, ∀ s t, c s ≠ Φ (ρ • γ t)) :
    gaussLinking 1 c (fun t => Φ (γ t)) = 0 ∧ gaussLinking 1 (fun t => Φ (γ t)) c = 0 := by
  have hfam : ContDiff ℝ 2 (fun p : ℝ × ℝ => Φ (p.1 • γ p.2)) :=
    hΦ.comp (contDiff_fst.smul (hγ.comp contDiff_snd))
  have hcf : ContDiff ℝ 2 (fun p : ℝ × ℝ => c p.2) := hc.comp contDiff_snd
  have hmem : ∀ v ∈ uIcc (1:ℝ) 0, v ∈ Icc (0:ℝ) 1 := fun v hv => by
    rwa [uIcc_comm, uIcc_of_le zero_le_one] at hv
  constructor
  · have key := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun _ s => c s)
      (c₂ := fun u t => Φ (u • γ t)) (T := 1) hcf hfam (fun u s => hpc s)
      (fun u t => by rw [hpγ t]) (u := 1) (u' := 0) (fun v hv s t => hne v (hmem v hv) s t)
    simp only [one_smul, zero_smul] at key
    rw [key]
    exact gaussLinking_const_right _ _ _
  · have key := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun u t => Φ (u • γ t))
      (c₂ := fun _ s => c s) (T := 1) hfam hcf (fun u t => by rw [hpγ t]) (fun u s => hpc s)
      (u := 1) (u' := 0) (fun v hv s t => (hne v (hmem v hv) t s).symm)
    simp only [one_smul, zero_smul] at key
    rw [key]
    exact gaussLinking_const_left _ _ _

/-- The closed coordinate cube of side `6` about the origin. -/
def cube : Set (ℝ × ℝ × ℝ) := {p | |p.1| ≤ 3 ∧ |p.2.1| ≤ 3 ∧ |p.2.2| ≤ 3}

/-- A point of the cube stays in the cube when its height `z` is replaced by
`(1 - u) z + 3 u` or by `(1 - u) z - 3 u`, for `u` between `0` and `1`. -/
theorem lift_mem_cube {p : ℝ × ℝ × ℝ} (hp : p ∈ cube) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (p.1, p.2.1, (1 - u) * p.2.2 + 3 * u) ∈ cube ∧
      (p.1, p.2.1, (1 - u) * p.2.2 - 3 * u) ∈ cube := by
  obtain ⟨h1, h2, h3⟩ := hp
  have h3' := abs_le.1 h3
  refine ⟨⟨h1, h2, abs_le.2 ⟨?_, ?_⟩⟩, ⟨h1, h2, abs_le.2 ⟨?_, ?_⟩⟩⟩
  · nlinarith [hu.1, hu.2, h3'.1, h3'.2]
  · nlinarith [hu.1, hu.2, h3'.1, h3'.2]
  · nlinarith [hu.1, hu.2, h3'.1, h3'.2]
  · nlinarith [hu.1, hu.2, h3'.1, h3'.2]

/-- The family of curves obtained from a curve by replacing its height `z` by
`(1 - u) z + σ u` is twice continuously differentiable in the parameter and the point. -/
theorem contDiff_lift {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 2 c) (σ U : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      (((c p.2).1, (c p.2).2.1, (1 - (p.1 + U)) * (c p.2).2.2 + σ * (p.1 + U)) : ℝ × ℝ × ℝ)) := by
  have h : ContDiff ℝ 2 (fun p : ℝ × ℝ => c p.2) := hc.comp contDiff_snd
  have hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 + U) := contDiff_fst.add contDiff_const
  exact h.fst.prodMk (h.snd.fst.prodMk
    (((contDiff_const.sub hu).mul h.snd.snd).add (contDiff_const.mul hu)))

/-- A curve in the top face of the cube and a curve in the bottom face are unlinked, also after
applying a map which is injective on the cube: the first one shrinks to a point inside the top
face. -/
theorem gaussLinking_comp_top_bottom {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hinj : InjOn Φ cube) {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : Function.Periodic c₁ 1) (hp₂ : Function.Periodic c₂ 1)
    (hm₁ : ∀ s, c₁ s ∈ cube) (hm₂ : ∀ t, c₂ t ∈ cube) :
    gaussLinking 1 (fun s => Φ ((c₁ s).1, (c₁ s).2.1, 3))
      (fun t => Φ ((c₂ t).1, (c₂ t).2.1, -3)) = 0 := by
  have hc₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.2) := h₁.comp contDiff_snd
  have hc₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.2) := h₂.comp contDiff_snd
  have hv : ContDiff ℝ 2 (fun p : ℝ × ℝ => 1 - p.1) := contDiff_const.sub contDiff_fst
  have hF₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      Φ ((1 - p.1) * (c₁ p.2).1, (1 - p.1) * (c₁ p.2).2.1, 3)) :=
    hΦ.comp ((hv.mul hc₁.fst).prodMk ((hv.mul hc₁.snd.fst).prodMk contDiff_const))
  have hF₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => Φ ((c₂ p.2).1, (c₂ p.2).2.1, -3)) :=
    hΦ.comp (hc₂.fst.prodMk (hc₂.snd.fst.prodMk contDiff_const))
  have key := gaussLinking_eq_of_disjoint_on_uIcc
    (c₁ := fun v s => Φ ((1 - v) * (c₁ s).1, (1 - v) * (c₁ s).2.1, 3))
    (c₂ := fun _ t => Φ ((c₂ t).1, (c₂ t).2.1, -3)) (T := 1) hF₁ hF₂
    (fun v s => by rw [hp₁ s]) (fun v t => by rw [hp₂ t]) (u := 0) (u' := 1) ?_
  · simp only [sub_zero, one_mul, sub_self, zero_mul] at key
    rw [key]
    exact gaussLinking_const_left _ _ _
  · intro v hv s t heq
    rw [uIcc_of_le zero_le_one] at hv
    have hv1 : |1 - v| ≤ 1 := abs_le.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hmem₁ : ((1 - v) * (c₁ s).1, (1 - v) * (c₁ s).2.1, (3:ℝ)) ∈ cube := by
      refine ⟨?_, ?_, by norm_num⟩
      · rw [abs_mul]
        nlinarith [(hm₁ s).1, abs_nonneg (c₁ s).1, abs_nonneg (1 - v)]
      · rw [abs_mul]
        nlinarith [(hm₁ s).2.1, abs_nonneg (c₁ s).2.1, abs_nonneg (1 - v)]
    have hmem₂ : ((c₂ t).1, (c₂ t).2.1, (-3:ℝ)) ∈ cube :=
      ⟨(hm₂ t).1, (hm₂ t).2.1, by norm_num⟩
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hinj hmem₁ hmem₂ heq)
    norm_num at h3

/-- **Curves of a coordinate cube, one above the other wherever their plane projections meet, are
unlinked**, also after applying a map `Φ` which is injective on the cube. -/
theorem gaussLinking_comp_eq_zero_of_above {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hinj : InjOn Φ cube) {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : Function.Periodic c₁ 1) (hp₂ : Function.Periodic c₂ 1)
    (hm₁ : ∀ s, c₁ s ∈ cube) (hm₂ : ∀ t, c₂ t ∈ cube)
    (habove : ∀ s t, (c₁ s).1 = (c₂ t).1 → (c₁ s).2.1 = (c₂ t).2.1 → (c₂ t).2.2 < (c₁ s).2.2) :
    gaussLinking 1 (fun s => Φ (c₁ s)) (fun t => Φ (c₂ t)) = 0 := by
  have hF₁ := hΦ.comp (contDiff_lift h₁ 3 0)
  have hF₂ := hΦ.comp (contDiff_lift h₂ (-3) 0)
  have key := gaussLinking_eq_of_disjoint_on_uIcc
    (c₁ := fun u s => Φ ((c₁ s).1, (c₁ s).2.1, (1 - (u + 0)) * (c₁ s).2.2 + 3 * (u + 0)))
    (c₂ := fun u t => Φ ((c₂ t).1, (c₂ t).2.1, (1 - (u + 0)) * (c₂ t).2.2 + -3 * (u + 0)))
    (T := 1) hF₁ hF₂ (fun u s => by rw [hp₁ s]) (fun u t => by rw [hp₂ t]) (u := 0) (u' := 1) ?_
  · simp only [add_zero, sub_zero, one_mul, mul_zero, sub_self, zero_mul, zero_add, mul_one,
      Prod.mk.eta] at key
    rw [key]
    exact gaussLinking_comp_top_bottom hΦ hinj h₁ h₂ hp₁ hp₂ hm₁ hm₂
  · intro u hu s t heq
    rw [uIcc_of_le zero_le_one] at hu
    have hmem₁ := (lift_mem_cube (hm₁ s) hu).1
    have hmem₂ := (lift_mem_cube (hm₂ t) hu).2
    rw [add_zero] at heq
    have heq' := hinj hmem₁ (by
      have e : (1 - u) * (c₂ t).2.2 + -3 * u = (1 - u) * (c₂ t).2.2 - 3 * u := by ring
      rw [e]
      exact hmem₂) heq
    have e1 : (c₁ s).1 = (c₂ t).1 := (Prod.mk.inj heq').1
    have e2 : (c₁ s).2.1 = (c₂ t).2.1 := (Prod.mk.inj (Prod.mk.inj heq').2).1
    have e3 : (1 - u) * (c₁ s).2.2 + 3 * u = (1 - u) * (c₂ t).2.2 + -3 * u :=
      (Prod.mk.inj (Prod.mk.inj heq').2).2
    have hlt := habove s t e1 e2
    nlinarith [hu.1, hu.2, mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hlt).le]

/-- The determinant of the images of three vectors under a linear map is the determinant of the
map times the determinant of the vectors. -/
theorem det3_map (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (a b c : ℝ × ℝ × ℝ) :
    det3 (L a) (L b) (L c) =
      det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) * det3 a b c := by
  have key : ∀ v : ℝ × ℝ × ℝ,
      L v = v.1 • L (1, 0, 0) + v.2.1 • L (0, 1, 0) + v.2.2 • L (0, 0, 1) := by
    intro v
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  rw [key a, key b, key c]
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The velocity of a curve whose height `z` is replaced by `(1 - u) z + σ`. -/
theorem hasDerivAt_lift {c : ℝ → ℝ × ℝ × ℝ} {c' : ℝ × ℝ × ℝ} {s : ℝ} (hc : HasDerivAt c c' s)
    (u σ : ℝ) :
    HasDerivAt (fun s => (((c s).1, (c s).2.1, (1 - u) * (c s).2.2 + σ) : ℝ × ℝ × ℝ))
      (c'.1, c'.2.1, (1 - u) * c'.2.2) s := by
  have h1 : HasDerivAt (fun s => (c s).1) c'.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hc
  have h2 : HasDerivAt (fun s => (c s).2) c'.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hc
  have h21 : HasDerivAt (fun s => (c s).2.1) c'.2.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
  have h22 : HasDerivAt (fun s => (c s).2.2) c'.2.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
  exact h1.prodMk (h21.prodMk ((h22.const_mul (1 - u)).add_const σ))

/-- The velocity of a point whose height `z` is replaced by `(1 - (v + U)) z + σ (v + U)`, as
`v` varies. -/
theorem hasDerivAt_lift_param (x y z σ U : ℝ) :
    HasDerivAt (fun v : ℝ => ((x, y, (1 - (v + U)) * z + σ * (v + U)) : ℝ × ℝ × ℝ))
      (0, 0, -z + σ) 0 := by
  have h1 : HasDerivAt (fun v : ℝ => v + U) 1 0 := (hasDerivAt_id 0).add_const U
  have h2 : HasDerivAt (fun v : ℝ => (1 - (v + U)) * z + σ * (v + U)) (-z + σ) 0 := by
    have h3 : HasDerivAt (fun v : ℝ => (1 - (v + U)) * z + σ * (v + U)) (-1 * z + σ * 1) 0 :=
      ((h1.const_sub 1).mul_const z).add (h1.const_mul σ)
    have e : -1 * z + σ * 1 = -z + σ := by ring
    rw [e] at h3
    exact h3
  exact (hasDerivAt_const 0 x).prodMk ((hasDerivAt_const 0 y).prodMk h2)

/-- **One crossing at which the first curve passes below the second.**  Let `c₁`, `c₂` be closed
curves of a coordinate cube whose plane projections meet with `c₁` strictly above `c₂`, except
at one pair of parameters `s₀`, `t₀` (unique modulo the period), where `c₁` is strictly below `c₂`
and the projections cross transversally.  Let `Φ` be injective on the cube with Jacobian
determinant of constant sign `ε`.  Then the Gauss linking integral of the image curves is
`-4π ε` times the sign of the crossing of the projections. -/
theorem gaussLinking_comp_eq_of_one_below {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hinj : InjOn Φ cube) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1)))
    {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : Function.Periodic c₁ 1) (hp₂ : Function.Periodic c₂ 1)
    (hm₁ : ∀ s, c₁ s ∈ cube) (hm₂ : ∀ t, c₂ t ∈ cube) {s₀ t₀ : ℝ}
    (h0₁ : (c₁ s₀).1 = (c₂ t₀).1) (h0₂ : (c₁ s₀).2.1 = (c₂ t₀).2.1)
    (h0₃ : (c₁ s₀).2.2 < (c₂ t₀).2.2)
    (honly : ∀ s t, (c₁ s).1 = (c₂ t).1 → (c₁ s).2.1 = (c₂ t).2.1 →
      (c₂ t).2.2 < (c₁ s).2.2 ∨ ((∃ m : ℤ, s = s₀ + m) ∧ ∃ n : ℤ, t = t₀ + n))
    (hD : (deriv c₁ s₀).1 * (deriv c₂ t₀).2.1 - (deriv c₁ s₀).2.1 * (deriv c₂ t₀).1 ≠ 0) :
    gaussLinking 1 (fun s => Φ (c₁ s)) (fun t => Φ (c₂ t)) =
      -(4 * Real.pi * Real.sign ε * Real.sign ((deriv c₁ s₀).1 * (deriv c₂ t₀).2.1 -
        (deriv c₁ s₀).2.1 * (deriv c₂ t₀).1)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (c₂ t₀).2.2 - (c₁ s₀).2.2 := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; exact sub_pos.2 h0₃
  have h6 : 0 < 6 + w := by linarith
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = w / (6 + w) := ⟨_, rfl⟩
  have hU0 : 0 < U := by rw [hU]; exact div_pos hwpos h6
  have hU1 : U < 1 := by rw [hU]; exact (div_lt_one h6).2 (by linarith)
  have hUeq : U * (6 + w) = w := by rw [hU]; exact div_mul_cancel₀ w h6.ne'
  have hF₁ := hΦ.comp (contDiff_lift h₁ 3 U)
  have hF₂ := hΦ.comp (contDiff_lift h₂ (-3) U)
  have hP : (((c₁ s₀).1, (c₁ s₀).2.1, (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U)) : ℝ × ℝ × ℝ) =
      ((c₂ t₀).1, (c₂ t₀).2.1, (1 - (0 + U)) * (c₂ t₀).2.2 + -3 * (0 + U)) := by
    refine Prod.ext h0₁ (Prod.ext h0₂ ?_)
    change (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U) = (1 - (0 + U)) * (c₂ t₀).2.2 + -3 * (0 + U)
    have h3 : (1 - U) * ((c₂ t₀).2.2 - (c₁ s₀).2.2) = 6 * U := by
      rw [← hw]
      linarith
    linarith
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hd₁ : HasDerivAt c₁ (deriv c₁ s₀) s₀ :=
    (h₁.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hd₂ : HasDerivAt c₂ (deriv c₂ t₀) t₀ :=
    (h₂.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have d1 := ((hΦd _).hasFDerivAt.comp_hasDerivAt s₀
    (hasDerivAt_lift hd₁ (0 + U) (3 * (0 + U)))).deriv
  have d2 := ((hΦd _).hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_lift hd₂ (0 + U) (-3 * (0 + U)))).deriv
  have d3 := ((hΦd _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hasDerivAt_lift_param (c₁ s₀).1 (c₁ s₀).2.1 (c₁ s₀).2.2 3 U)).deriv
  have d4 := ((hΦd _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hasDerivAt_lift_param (c₂ t₀).1 (c₂ t₀).2.1 (c₂ t₀).2.2 (-3) U)).deriv
  have hdet : det3
      (deriv (fun s => Φ ((c₁ s).1, (c₁ s).2.1, (1 - (0 + U)) * (c₁ s).2.2 + 3 * (0 + U))) s₀)
      (deriv (fun t => Φ ((c₂ t).1, (c₂ t).2.1, (1 - (0 + U)) * (c₂ t).2.2 + -3 * (0 + U))) t₀)
      (deriv (fun v => Φ ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (v + U)) * (c₁ s₀).2.2 + 3 * (v + U))) 0 -
        deriv (fun v => Φ ((c₂ t₀).1, (c₂ t₀).2.1,
          (1 - (v + U)) * (c₂ t₀).2.2 + -3 * (v + U))) 0) =
      det3
        (fderiv ℝ Φ ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U)) (1, 0, 0))
        (fderiv ℝ Φ ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U)) (0, 1, 0))
        (fderiv ℝ Φ ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U)) (0, 0, 1)) *
      ((6 + w) * ((deriv c₁ s₀).1 * (deriv c₂ t₀).2.1 - (deriv c₁ s₀).2.1 * (deriv c₂ t₀).1)) := by
    have e1 : (fun s => Φ ((c₁ s).1, (c₁ s).2.1, (1 - (0 + U)) * (c₁ s).2.2 + 3 * (0 + U))) =
        Φ ∘ fun s => ((c₁ s).1, (c₁ s).2.1, (1 - (0 + U)) * (c₁ s).2.2 + 3 * (0 + U)) := rfl
    have e2 : (fun t => Φ ((c₂ t).1, (c₂ t).2.1, (1 - (0 + U)) * (c₂ t).2.2 + -3 * (0 + U))) =
        Φ ∘ fun t => ((c₂ t).1, (c₂ t).2.1, (1 - (0 + U)) * (c₂ t).2.2 + -3 * (0 + U)) := rfl
    have e3 : (fun v => Φ ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (v + U)) * (c₁ s₀).2.2 + 3 * (v + U))) =
        Φ ∘ fun v => ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (v + U)) * (c₁ s₀).2.2 + 3 * (v + U)) := rfl
    have e4 : (fun v => Φ ((c₂ t₀).1, (c₂ t₀).2.1, (1 - (v + U)) * (c₂ t₀).2.2 + -3 * (v + U))) =
        Φ ∘ fun v => ((c₂ t₀).1, (c₂ t₀).2.1, (1 - (v + U)) * (c₂ t₀).2.2 + -3 * (v + U)) := rfl
    rw [e1, e2, e3, e4, d1, d2, d3, d4, ← hP, ← map_sub, det3_map]
    simp only [det3, Prod.fst_sub, Prod.snd_sub]
    rw [hw]
    ring
  have hJ := hε ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U))
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ, J =
      det3
        (fderiv ℝ Φ ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U)) (1, 0, 0))
        (fderiv ℝ Φ ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U)) (0, 1, 0))
        (fderiv ℝ Φ ((c₁ s₀).1, (c₁ s₀).2.1, (1 - (0 + U)) * (c₁ s₀).2.2 + 3 * (0 + U))
          (0, 0, 1)) := ⟨_, rfl⟩
  rw [← hJdef] at hJ hdet
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D =
      (deriv c₁ s₀).1 * (deriv c₂ t₀).2.1 - (deriv c₁ s₀).2.1 * (deriv c₂ t₀).1 := ⟨_, rfl⟩
  rw [← hDdef] at hdet hD ⊢
  have honly' : ∀ u ∈ Icc (-U) (1 - U), ∀ s t,
      Φ ((c₁ s).1, (c₁ s).2.1, (1 - (u + U)) * (c₁ s).2.2 + 3 * (u + U)) =
        Φ ((c₂ t).1, (c₂ t).2.1, (1 - (u + U)) * (c₂ t).2.2 + -3 * (u + U)) →
      u = 0 ∧ (∃ m : ℤ, s = s₀ + m * 1) ∧ (∃ n : ℤ, t = t₀ + n * 1) := by
    intro u hu s t heq
    have hV : u + U ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmem₁ := (lift_mem_cube (hm₁ s) hV).1
    have hmem₂ := (lift_mem_cube (hm₂ t) hV).2
    have heq' := hinj hmem₁ (by
      have e : (1 - (u + U)) * (c₂ t).2.2 + -3 * (u + U) =
          (1 - (u + U)) * (c₂ t).2.2 - 3 * (u + U) := by ring
      rw [e]
      exact hmem₂) heq
    have e1 : (c₁ s).1 = (c₂ t).1 := (Prod.mk.inj heq').1
    have e2 : (c₁ s).2.1 = (c₂ t).2.1 := (Prod.mk.inj (Prod.mk.inj heq').2).1
    have e3 : (1 - (u + U)) * (c₁ s).2.2 + 3 * (u + U) =
        (1 - (u + U)) * (c₂ t).2.2 + -3 * (u + U) := (Prod.mk.inj (Prod.mk.inj heq').2).2
    rcases honly s t e1 e2 with hlt | ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    · exfalso
      nlinarith [hV.1, hV.2, mul_nonneg (sub_nonneg.2 hV.2) (sub_pos.2 hlt).le]
    · have hs : c₁ s = c₁ s₀ := by
        rw [hm]
        have h := (hp₁.int_mul m) s₀
        rwa [mul_one] at h
      have ht : c₂ t = c₂ t₀ := by
        rw [hn]
        have h := (hp₂.int_mul n) t₀
        rwa [mul_one] at h
      rw [hs, ht] at e3
      have hVU : (u + U) * (6 + w) = w := by
        rw [hw]
        linarith
      have hVeq : u + U = U := mul_right_cancel₀ h6.ne' (hVU.trans hUeq.symm)
      exact ⟨by linarith, ⟨m, by rw [hm, mul_one]⟩, ⟨n, by rw [hn, mul_one]⟩⟩
  have hJne : J ≠ 0 := fun h => by
    rw [h, mul_zero] at hJ
    exact lt_irrefl _ hJ
  have key := gaussLinking_jump
    (c₁ := fun u s => Φ ((c₁ s).1, (c₁ s).2.1, (1 - (u + U)) * (c₁ s).2.2 + 3 * (u + U)))
    (c₂ := fun u t => Φ ((c₂ t).1, (c₂ t).2.1, (1 - (u + U)) * (c₂ t).2.2 + -3 * (u + U)))
    (T := 1) (a := -U) (b := 1 - U) (s₀ := s₀) (t₀ := t₀) one_pos (neg_lt_zero.2 hU0)
    (sub_pos.2 hU1) hF₁ hF₂ (fun u s => by rw [hp₁ s]) (fun u t => by rw [hp₂ t])
    (congrArg Φ hP) honly' (by
      rw [hdet]
      exact mul_ne_zero hJne (mul_ne_zero h6.ne' hD))
  rw [hdet] at key
  simp only [sub_add_cancel, neg_add_cancel, sub_self, zero_mul, zero_add, mul_one, sub_zero,
    one_mul, mul_zero, add_zero, Prod.mk.eta] at key
  rw [gaussLinking_comp_top_bottom hΦ hinj h₁ h₂ hp₁ hp₂ hm₁ hm₂] at key
  have hsign : Real.sign (J * ((6 + w) * D)) = Real.sign ε * Real.sign D := by
    rcases mul_pos_iff.1 hJ with ⟨hε0, hJ0⟩ | ⟨hε0, hJ0⟩
    · rcases hD.lt_or_gt with hD0 | hD0
      · rw [Real.sign_of_pos hε0, Real.sign_of_neg hD0,
          Real.sign_of_neg (mul_neg_of_pos_of_neg hJ0 (mul_neg_of_pos_of_neg h6 hD0)), one_mul]
      · rw [Real.sign_of_pos hε0, Real.sign_of_pos hD0,
          Real.sign_of_pos (mul_pos hJ0 (mul_pos h6 hD0)), one_mul]
    · rcases hD.lt_or_gt with hD0 | hD0
      · rw [Real.sign_of_neg hε0, Real.sign_of_neg hD0,
          Real.sign_of_pos (mul_pos_of_neg_of_neg hJ0 (mul_neg_of_pos_of_neg h6 hD0))]
        norm_num
      · rw [Real.sign_of_neg hε0, Real.sign_of_pos hD0,
          Real.sign_of_neg (mul_neg_of_neg_of_pos hJ0 (mul_pos h6 hD0)), mul_one]
  rw [hsign] at key
  linarith

end GaussLinking
