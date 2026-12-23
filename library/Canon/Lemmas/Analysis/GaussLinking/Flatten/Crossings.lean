/-
The Gauss linking integral of two closed curves as a signed count of the crossings of their
plane projections.
-/
import Canon.Lemmas.Analysis.GaussLinking.Flatten.Concentration
import Canon.Lemmas.Analysis.GaussLinking.Symmetry

/-!
# The Gauss linking integral by crossings

Let `c₁ c₂ : ℝ → ℝ × ℝ × ℝ` be disjoint closed curves of period `T` and of class `C²` whose
projections to the plane of the first two coordinates meet, in a period square of the parameter
plane, at finitely many parameter pairs, each time transversally.  Then

`gaussLinking T c₁ c₂ = 2π ∑ sign (z₁ - z₂) * sign (x₁' y₂' - y₁' x₂')`,

the sum over these crossings (`GaussLinking.gaussLinking_eq_sum_crossings`): each crossing counts
`2π` times its sign, so the linking number is half the signed number of crossings of the one curve
with the other.

The proof flattens the two curves towards the plane by `(x, y, z) ↦ (x, y, l z)`.  This does not
change the integral (`GaussLinking.gaussLinking_flat_eq`, an instance of the invariance along
families of disjoint curves), and as `l → 0` the integrand concentrates at the crossings, where
its mass tends to half the solid angle of the sphere, with the sign of the crossing.
-/

open MeasureTheory Set Filter Topology Real

namespace GaussLinking

/-! ### Flattening -/

/-- Scaling of the third coordinate by the factor `l`: the map `(x, y, z) ↦ (x, y, l z)`. -/
def flat (l : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, l * p.2.2)

/-- Scaling by the factor `1` is the identity. -/
theorem flat_one (p : ℝ × ℝ × ℝ) : flat 1 p = p := by
  simp [flat]

/-- Scaling the third coordinate multiplies the determinant by the factor. -/
theorem det3_flat (l : ℝ) (a b d : ℝ × ℝ × ℝ) :
    det3 (flat l a) (flat l b) (flat l d) = l * det3 a b d := by
  simp only [det3, flat]; ring

/-- The scalar square of a vector whose third coordinate is scaled. -/
theorem dot3_flat (l : ℝ) (d : ℝ × ℝ × ℝ) :
    dot3 (flat l d) (flat l d) = d.1 ^ 2 + d.2.1 ^ 2 + l ^ 2 * d.2.2 ^ 2 := by
  simp only [dot3, flat]; ring

/-- Scaling of the third coordinate commutes with subtraction. -/
theorem flat_sub (l : ℝ) (p q : ℝ × ℝ × ℝ) : flat l p - flat l q = flat l (p - q) := by
  simp only [flat, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub]
  congr 2
  ring

/-- The Gauss integrand of flattened vectors. -/
theorem gaussIntegrand_flat (l : ℝ) (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand (flat l a) (flat l b) (flat l d)
      = l * det3 a b d / Real.sqrt (d.1 ^ 2 + d.2.1 ^ 2 + l ^ 2 * d.2.2 ^ 2) ^ 3 := by
  rw [gaussIntegrand, det3_flat, dot3_flat]

/-- Scaling of the third coordinate, as a continuous linear map. -/
def flatL (l : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (l • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))

/-- The continuous linear map `flatL l` is the map `flat l`. -/
theorem flatL_apply (l : ℝ) (p : ℝ × ℝ × ℝ) : flatL l p = flat l p := by
  simp [flatL, flat]

/-- The velocity of a flattened curve is the flattened velocity. -/
theorem deriv_flat_comp {c : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hc : DifferentiableAt ℝ c s) (l : ℝ) :
    deriv (fun s => flat l (c s)) s = flat l (deriv c s) := by
  have h := (flatL l).hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt
  have e : (fun s => flat l (c s)) = (flatL l) ∘ c := by
    funext s; simp [flatL_apply]
  rw [e, h.deriv, flatL_apply]

/-- The numerator of the Gauss integrand of two curves, as a function on the parameter plane. -/
noncomputable def crossNum (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  det3 (deriv c₁ x.1) (deriv c₂ x.2) (c₁ x.1 - c₂ x.2)

/-- The squared distance of the plane projections of two points of two curves. -/
def planeDistSq (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  ((c₁ x.1).1 - (c₂ x.2).1) ^ 2 + ((c₁ x.1).2.1 - (c₂ x.2).2.1) ^ 2

/-- The difference of the heights of two points of two curves. -/
def heightDiff (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  (c₁ x.1).2.2 - (c₂ x.2).2.2

/-- The Gauss integrand of two curves flattened by the factor `l`. -/
noncomputable def flatKernel (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) (l : ℝ) (x : ℝ × ℝ) : ℝ :=
  l * crossNum c₁ c₂ x / Real.sqrt (planeDistSq c₁ c₂ x + l ^ 2 * heightDiff c₁ c₂ x ^ 2) ^ 3

/-- The Gauss linking integral of two flattened curves. -/
theorem gaussLinking_flat {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : Differentiable ℝ c₁)
    (h₂ : Differentiable ℝ c₂) (T l : ℝ) :
    gaussLinking T (fun s => flat l (c₁ s)) (fun t => flat l (c₂ t))
      = ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, flatKernel c₁ c₂ l (s, t) := by
  unfold gaussLinking
  congr 1
  funext s
  congr 1
  funext t
  rw [deriv_flat_comp (h₁ s), deriv_flat_comp (h₂ t), flat_sub, gaussIntegrand_flat]
  rfl

/-- The Gauss linking integral does not change when two disjoint closed curves are flattened. -/
theorem gaussLinking_flat_eq {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T)
    (hne : ∀ s t, c₁ s ≠ c₂ t) {l : ℝ} (hl : 0 < l) :
    gaussLinking T (fun s => flat l (c₁ s)) (fun t => flat l (c₂ t)) = gaussLinking T c₁ c₂ := by
  have hsmooth : ∀ {c : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ 2 c →
      ContDiff ℝ 2 (fun p : ℝ × ℝ => flat (Real.exp p.1) (c p.2)) := by
    intro c hc
    have hc' : ContDiff ℝ 2 (fun p : ℝ × ℝ => c p.2) := hc.comp contDiff_snd
    unfold flat
    exact hc'.fst.prodMk
      (hc'.snd.fst.prodMk ((Real.contDiff_exp.comp contDiff_fst).mul hc'.snd.snd))
  have key := gaussLinking_eq_of_smooth_family (g₁ := fun u s => flat (Real.exp u) (c₁ s))
    (g₂ := fun u t => flat (Real.exp u) (c₂ t)) (T := T) (hsmooth h₁) (hsmooth h₂)
    (fun u s => by
      show flat (Real.exp u) (c₁ (s + T)) = flat (Real.exp u) (c₁ s)
      rw [hp₁ s])
    (fun u t => by
      show flat (Real.exp u) (c₂ (t + T)) = flat (Real.exp u) (c₂ t)
      rw [hp₂ t])
    (fun u s t h => by
      apply hne s t
      simp only [flat, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      have e3' : (c₁ s).2.2 = (c₂ t).2.2 := mul_left_cancel₀ (Real.exp_pos u).ne' e3
      exact Prod.ext e1 (Prod.ext e2 e3'))
    (Real.log l) 0
  simp only [Real.exp_log hl, Real.exp_zero, flat_one] at key
  exact key


/-! ### The functions on the parameter plane -/

/-- The determinant of the plane projections of the velocities of two curves, as a function on
the parameter plane. -/
noncomputable def crossDet (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  (deriv c₁ x.1).1 * (deriv c₂ x.2).2.1 - (deriv c₁ x.1).2.1 * (deriv c₂ x.2).1

variable {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}

/-- The numerator of the Gauss integrand of two continuously differentiable curves is continuous
on the parameter plane. -/
theorem continuous_crossNum (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) :
    Continuous (crossNum c₁ c₂) := by
  have hd₁ : Continuous (deriv c₁) := h₁.continuous_deriv le_rfl
  have hd₂ : Continuous (deriv c₂) := h₂.continuous_deriv le_rfl
  have hc₁ : Continuous c₁ := h₁.continuous
  have hc₂ : Continuous c₂ := h₂.continuous
  unfold crossNum det3
  fun_prop

/-- The squared distance of the plane projections of two continuous curves is continuous on the
parameter plane. -/
theorem continuous_planeDistSq (h₁ : Continuous c₁) (h₂ : Continuous c₂) :
    Continuous (planeDistSq c₁ c₂) := by
  unfold planeDistSq
  fun_prop

/-- The difference of heights of two continuous curves is continuous on the parameter plane. -/
theorem continuous_heightDiff (h₁ : Continuous c₁) (h₂ : Continuous c₂) :
    Continuous (heightDiff c₁ c₂) := by
  unfold heightDiff
  fun_prop

/-- The squared distance of the plane projections is non-negative. -/
theorem planeDistSq_nonneg (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ) : 0 ≤ planeDistSq c₁ c₂ x := by
  unfold planeDistSq
  positivity

/-- The squared distance of the plane projections vanishes exactly at the parameter pairs of the
crossings: where the two points have the same first and the same second coordinate. -/
theorem planeDistSq_eq_zero_iff {x : ℝ × ℝ} :
    planeDistSq c₁ c₂ x = 0 ↔ (c₁ x.1).1 = (c₂ x.2).1 ∧ (c₁ x.1).2.1 = (c₂ x.2).2.1 := by
  unfold planeDistSq
  constructor
  · intro h
    have h1 : ((c₁ x.1).1 - (c₂ x.2).1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((c₁ x.1).1 - (c₂ x.2).1), sq_nonneg ((c₁ x.1).2.1 - (c₂ x.2).2.1)]
    have h2 : ((c₁ x.1).2.1 - (c₂ x.2).2.1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((c₁ x.1).1 - (c₂ x.2).1), sq_nonneg ((c₁ x.1).2.1 - (c₂ x.2).2.1)]
    exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1),
      sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- At a crossing of the projections of two points that are different, the heights differ. -/
theorem heightDiff_ne_zero {x : ℝ × ℝ} (hne : c₁ x.1 ≠ c₂ x.2) (hx : planeDistSq c₁ c₂ x = 0) :
    heightDiff c₁ c₂ x ≠ 0 := by
  intro h
  obtain ⟨e1, e2⟩ := planeDistSq_eq_zero_iff.mp hx
  exact hne (Prod.ext e1 (Prod.ext e2 (sub_eq_zero.mp h)))

/-- At a crossing the numerator of the Gauss integrand is the difference of heights times the
determinant of the projected velocities. -/
theorem crossNum_eq_mul {x : ℝ × ℝ} (hx : planeDistSq c₁ c₂ x = 0) :
    crossNum c₁ c₂ x = heightDiff c₁ c₂ x * crossDet c₁ c₂ x := by
  obtain ⟨e1, e2⟩ := planeDistSq_eq_zero_iff.mp hx
  simp only [crossNum, det3, heightDiff, crossDet, Prod.fst_sub, Prod.snd_sub, e1, e2, sub_self]
  ring

/-- For disjoint curves and a positive factor, the denominator of the flattened kernel is
positive. -/
theorem flatKernel_denom_pos (hne : ∀ s t, c₁ s ≠ c₂ t) {l : ℝ} (hl : 0 < l) (x : ℝ × ℝ) :
    0 < planeDistSq c₁ c₂ x + l ^ 2 * heightDiff c₁ c₂ x ^ 2 := by
  rcases (planeDistSq_nonneg c₁ c₂ x).eq_or_lt with h | h
  · have hZ := heightDiff_ne_zero (hne x.1 x.2) h.symm
    have : 0 < l ^ 2 * heightDiff c₁ c₂ x ^ 2 := by positivity
    linarith
  · have : 0 ≤ l ^ 2 * heightDiff c₁ c₂ x ^ 2 := by positivity
    linarith

/-- The flattened kernel of two disjoint continuously differentiable curves is continuous. -/
theorem continuous_flatKernel (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂)
    (hne : ∀ s t, c₁ s ≠ c₂ t) {l : ℝ} (hl : 0 < l) : Continuous (flatKernel c₁ c₂ l) := by
  have hN := continuous_crossNum h₁ h₂
  have hP := continuous_planeDistSq h₁.continuous h₂.continuous
  have hZ := continuous_heightDiff h₁.continuous h₂.continuous
  unfold flatKernel
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have : 0 < Real.sqrt (planeDistSq c₁ c₂ x + l ^ 2 * heightDiff c₁ c₂ x ^ 2) :=
    Real.sqrt_pos.mpr (flatKernel_denom_pos hne hl x)
  positivity

/-- The flattened kernel is periodic in the first parameter. -/
theorem flatKernel_add_left {T : ℝ} (hp₁ : Function.Periodic c₁ T) (c₂ : ℝ → ℝ × ℝ × ℝ)
    (l s t : ℝ) : flatKernel c₁ c₂ l (s + T, t) = flatKernel c₁ c₂ l (s, t) := by
  simp only [flatKernel, crossNum, planeDistSq, heightDiff, hp₁ s, periodic_deriv hp₁ s]

/-- The flattened kernel is periodic in the second parameter. -/
theorem flatKernel_add_right {T : ℝ} (c₁ : ℝ → ℝ × ℝ × ℝ) (hp₂ : Function.Periodic c₂ T)
    (l s t : ℝ) : flatKernel c₁ c₂ l (s, t + T) = flatKernel c₁ c₂ l (s, t) := by
  simp only [flatKernel, crossNum, planeDistSq, heightDiff, hp₂ t, periodic_deriv hp₂ t]

/-! ### The integral over a period square -/

/-- The iterated integral over a period square of a continuous function on the plane which is
periodic in each variable is its integral over any translate of the closed period square. -/
theorem integral_integral_eq_setIntegral_square {K : ℝ × ℝ → ℝ} (hK : Continuous K) {T : ℝ}
    (hT : 0 ≤ T) (hK₁ : ∀ s t, K (s + T, t) = K (s, t)) (hK₂ : ∀ s t, K (s, t + T) = K (s, t))
    (a b : ℝ) :
    ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, K (s, t) = ∫ x in Icc a (a + T) ×ˢ Icc b (b + T), K x := by
  have inner : ∀ s, ∫ t in (0:ℝ)..T, K (s, t) = ∫ t in b..b + T, K (s, t) := by
    intro s
    have hper : Function.Periodic (fun t => K (s, t)) T := fun t => hK₂ s t
    have := hper.intervalIntegral_add_eq 0 b
    rwa [zero_add] at this
  have outer : Function.Periodic (fun s => ∫ t in b..b + T, K (s, t)) T := by
    intro s
    simp only [hK₁]
  have hint : IntegrableOn K (Icc a (a + T) ×ˢ Icc b (b + T))
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, K (s, t)
      = ∫ s in (0:ℝ)..T, ∫ t in b..b + T, K (s, t) := by simp only [inner]
    _ = ∫ s in a..a + T, ∫ t in b..b + T, K (s, t) := by
        have := outer.intervalIntegral_add_eq 0 a
        rwa [zero_add] at this
    _ = ∫ s in Icc a (a + T), ∫ t in Icc b (b + T), K (s, t) := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    _ = ∫ x in Icc a (a + T) ×ˢ Icc b (b + T), K x := by
        rw [Measure.volume_eq_prod, setIntegral_prod _ hint]

/-- The integral of the flattened kernel of two disjoint closed curves over a period square is
their Gauss linking integral, for every positive flattening factor. -/
theorem setIntegral_flatKernel_eq {T : ℝ} (hT : 0 ≤ T) (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T)
    (hne : ∀ s t, c₁ s ≠ c₂ t) {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    ∫ x in Icc a (a + T) ×ˢ Icc b (b + T), flatKernel c₁ c₂ l x = gaussLinking T c₁ c₂ := by
  rw [← gaussLinking_flat_eq h₁ h₂ hp₁ hp₂ hne hl,
    gaussLinking_flat (h₁.differentiable (by norm_num)) (h₂.differentiable (by norm_num))]
  exact (integral_integral_eq_setIntegral_square
    (continuous_flatKernel (h₁.of_le (by norm_num)) (h₂.of_le (by norm_num)) hne hl) hT
    (flatKernel_add_left hp₁ c₂ l) (flatKernel_add_right c₁ hp₂ l) a b).symm

/-! ### The contribution of a crossing -/

/-- A non-zero real number divided by its absolute value is its sign. -/
theorem div_abs_eq_sign {x : ℝ} (hx : x ≠ 0) : x / |x| = (SignType.sign x : ℝ) := by
  rw [div_eq_iff (abs_ne_zero.mpr hx), sign_mul_abs]

/-- The limit mass of the flattened kernel at a transversal crossing: `2π` times the sign of the
difference of heights times the sign of the determinant of the projected velocities. -/
theorem integral_crossing {p : ℝ × ℝ} (hp : planeDistSq c₁ c₂ p = 0)
    (hZ : heightDiff c₁ c₂ p ≠ 0) (hD : crossDet c₁ c₂ p ≠ 0) :
    ∫ y : ℝ × ℝ, crossNum c₁ c₂ p /
        Real.sqrt (((deriv c₁ p.1).1 * y.1 - (deriv c₂ p.2).1 * y.2) ^ 2
          + ((deriv c₁ p.1).2.1 * y.1 - (deriv c₂ p.2).2.1 * y.2) ^ 2
          + heightDiff c₁ c₂ p ^ 2) ^ 3
      = 2 * π * (SignType.sign (heightDiff c₁ c₂ p) : ℝ)
          * (SignType.sign (crossDet c₁ c₂ p) : ℝ) := by
  simp only [div_eq_mul_inv]
  rw [integral_const_mul, integral_plane_linear _ _ _ _ _ hD hZ, crossNum_eq_mul hp,
    ← div_abs_eq_sign hZ, ← div_abs_eq_sign hD]
  have h1 : |heightDiff c₁ c₂ p| ≠ 0 := abs_ne_zero.mpr hZ
  have h2 : |crossDet c₁ c₂ p| ≠ 0 := abs_ne_zero.mpr hD
  have e : |(deriv c₁ p.1).1 * (deriv c₂ p.2).2.1 - (deriv c₁ p.1).2.1 * (deriv c₂ p.2).1|
      = |crossDet c₁ c₂ p| := rfl
  rw [e]
  field_simp

/-! ### The main theorem -/

/-- **The Gauss linking integral by crossings.** Let `c₁`, `c₂` be disjoint closed curves of
period `T` and class `C²` in `ℝ × ℝ × ℝ`.  Suppose that inside the open period square
`(a, a + T) × (b, b + T)` of the parameter plane the finite set `C` consists of parameter pairs
`(s, t)` at which the plane projections of `c₁ s` and `c₂ t` agree, that these are all such pairs
of the closed square, and that at each of them the projected velocities are linearly independent.
Then the Gauss linking integral is `2π` times the sum over `C` of the signs of the crossings:
the sign of the difference of heights `z₁ - z₂` times the sign of `x₁' y₂' - y₁' x₂'`. -/
theorem gaussLinking_eq_sum_crossings {T : ℝ} (hT : 0 < T) (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T)
    (hne : ∀ s t, c₁ s ≠ c₂ t) {a b : ℝ} {C : Finset (ℝ × ℝ)}
    (hC : ∀ p ∈ C, p ∈ Ioo a (a + T) ×ˢ Ioo b (b + T))
    (hCz : ∀ p ∈ C, planeDistSq c₁ c₂ p = 0)
    (hzero : ∀ p ∈ Icc a (a + T) ×ˢ Icc b (b + T), planeDistSq c₁ c₂ p = 0 → p ∈ C)
    (htrans : ∀ p ∈ C, crossDet c₁ c₂ p ≠ 0) :
    gaussLinking T c₁ c₂ = ∑ p ∈ C, 2 * π * (SignType.sign (heightDiff c₁ c₂ p) : ℝ)
      * (SignType.sign (crossDet c₁ c₂ p) : ℝ) := by
  classical
  set N := crossNum c₁ c₂ with hNdef
  set P := planeDistSq c₁ c₂ with hPdef
  set Z := heightDiff c₁ c₂ with hZdef
  have h₁' : ContDiff ℝ 1 c₁ := h₁.of_le (by norm_num)
  have h₂' : ContDiff ℝ 1 c₂ := h₂.of_le (by norm_num)
  have hN : Continuous N := continuous_crossNum h₁' h₂'
  have hP : Continuous P := continuous_planeDistSq h₁'.continuous h₂'.continuous
  have hZ : Continuous Z := continuous_heightDiff h₁'.continuous h₂'.continuous
  have hZC : ∀ p ∈ C, Z p ≠ 0 := fun p hp => heightDiff_ne_zero (hne p.1 p.2) (hCz p hp)
  set O : Set (ℝ × ℝ) := Ioo a (a + T) ×ˢ Ioo b (b + T) with hO
  set S : Set (ℝ × ℝ) := Icc a (a + T) ×ˢ Icc b (b + T) with hS
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hd₁ : ∀ s, HasDerivAt c₁ (deriv c₁ s) s := fun s =>
    (h₁.differentiable (by norm_num) s).hasDerivAt
  have hd₂ : ∀ t, HasDerivAt c₂ (deriv c₂ t) t := fun t =>
    (h₂.differentiable (by norm_num) t).hasDerivAt
  -- one radius for all crossings
  obtain ⟨ρ₁, hρ₁, H₁⟩ := exists_uniform_radius C (fun p ρ => box p ρ ⊆ O)
    (fun p ρ ρ' _ hle h => (box_subset_box p hle).trans h)
    (fun p hp => exists_box_subset (hC p hp).1 (hC p hp).2)
  obtain ⟨ρ₂, hρ₂, H₂⟩ := exists_uniform_radius C
    (fun p ρ => ∃ m > 0, ∀ x ∈ box p ρ, m * ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) ≤ P x)
    (fun p ρ ρ' _ hle ⟨m, hm, h⟩ => ⟨m, hm, fun x hx => h x (box_subset_box p hle hx)⟩)
    (fun p hp => by
      obtain ⟨e1, e2⟩ := planeDistSq_eq_zero_iff.mp (hCz p hp)
      exact exists_box_lower_bound (hasDerivAt_c1 (hd₁ p.1)) (hasDerivAt_c2 (hd₁ p.1))
        (hasDerivAt_c1 (hd₂ p.2)) (hasDerivAt_c2 (hd₂ p.2)) e1 e2 (htrans p hp))
  obtain ⟨ρ₃, hρ₃, H₃⟩ := exists_uniform_radius C (fun p ρ => ∀ x ∈ box p ρ, |Z p| / 2 ≤ |Z x|)
    (fun p ρ ρ' _ hle h x hx => h x (box_subset_box p hle hx))
    (fun p hp => exists_box_abs_ge hZ (hZC p hp))
  obtain ⟨ρ₄, hρ₄, H₄⟩ := exists_uniform_radius C
    (fun p ρ => ∀ p' ∈ C, p ≠ p' → Disjoint (box p ρ) (box p' ρ))
    (fun p ρ ρ' _ hle h p' hp' hpp' =>
      (h p' hp' hpp').mono (box_subset_box p hle) (box_subset_box p' hle))
    (fun p hp => exists_uniform_radius C (fun p' ρ => p ≠ p' → Disjoint (box p ρ) (box p' ρ))
      (fun p' ρ ρ' _ hle h hpp' => (h hpp').mono (box_subset_box p hle) (box_subset_box p' hle))
      (fun p' hp' => by
        by_cases hpp' : p = p'
        · exact ⟨1, one_pos, fun h => absurd hpp' h⟩
        · obtain ⟨ρ, hρ, hd⟩ := exists_disjoint_box (p := p) (q := p') (Ne.symm hpp')
          exact ⟨ρ, hρ, fun _ => hd ρ le_rfl⟩))
  set ρ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (lt_min hρ₃ hρ₄)
  have hle₁ : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hle₃ : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₄ : ρ ≤ ρ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have K₂ : ∀ p ∈ C, ∃ m, 0 < m ∧
      ∀ x ∈ box p ρ, m * ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) ≤ P x := by
    intro p hp
    obtain ⟨m, hm, h⟩ := H₂ p hp
    exact ⟨m, hm, fun x hx => h x (box_subset_box p hle₂ hx)⟩
  choose! m hm hmP using K₂
  -- the limit of the integrals of the flattened kernels
  have hlim := tendsto_setIntegral_of_boxes (N := N) (P := P) (Z := Z)
    (q := fun p y => ((deriv c₁ p.1).1 * y.1 - (deriv c₂ p.2).1 * y.2) ^ 2
      + ((deriv c₁ p.1).2.1 * y.1 - (deriv c₂ p.2).2.1 * y.2) ^ 2)
    hN hP hZ (planeDistSq_nonneg c₁ c₂) (S := S) (isCompact_Icc.prod isCompact_Icc) C (ρ := ρ)
    (m := m) (h₀ := fun p => |Z p| / 2) hρ hm
    (fun p hp => by have := abs_pos.mpr (hZC p hp); positivity)
    (fun p hp => ((box_subset_box p hle₁).trans (H₁ p hp)).trans hOS)
    (fun p hp p' hp' hpp' =>
      (H₄ p hp p' hp' hpp').mono (box_subset_box p hle₄) (box_subset_box p' hle₄))
    hmP (fun p hp x hx => H₃ p hp x (box_subset_box p hle₃ hx)) hzero
    (fun p hp y => by
      obtain ⟨e1, e2⟩ := planeDistSq_eq_zero_iff.mp (hCz p hp)
      exact tendsto_rescaled_sq_dist (hasDerivAt_c1 (hd₁ p.1)) (hasDerivAt_c2 (hd₁ p.1))
        (hasDerivAt_c1 (hd₂ p.2)) (hasDerivAt_c2 (hd₂ p.2)) e1 e2 y)
  have hsum : ∑ p ∈ C, ∫ y : ℝ × ℝ, N p /
        Real.sqrt (((deriv c₁ p.1).1 * y.1 - (deriv c₂ p.2).1 * y.2) ^ 2
          + ((deriv c₁ p.1).2.1 * y.1 - (deriv c₂ p.2).2.1 * y.2) ^ 2 + Z p ^ 2) ^ 3
      = ∑ p ∈ C, 2 * π * (SignType.sign (heightDiff c₁ c₂ p) : ℝ)
          * (SignType.sign (crossDet c₁ c₂ p) : ℝ) :=
    Finset.sum_congr rfl fun p hp => integral_crossing (hCz p hp) (hZC p hp) (htrans p hp)
  rw [hsum] at hlim
  have hconst : Tendsto (fun l : ℝ => ∫ x in S, l * N x / Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3)
      (𝓝[>] 0) (𝓝 (gaussLinking T c₁ c₂)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    exact (setIntegral_flatKernel_eq hT.le h₁ h₂ hp₁ hp₂ hne hl a b).symm
  exact tendsto_nhds_unique hconst hlim

end GaussLinking
