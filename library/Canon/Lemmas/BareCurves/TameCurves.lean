/-
Curves for almost complex structures near a tame one are tame maps.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.BareCurves.Tame
import Canon.Lemmas.StatementNotions.CurveArea.UniformTame

/-!
# Curves are tame maps

Let `J` be an almost complex structure that is tamed by a symplectic form.  The energy of a curve
for a structure that is near `J` along the curve is bounded by its area: with one constant in each
compact set, and on the whole resolved conifold for the structures for which curves are counted.

## Main results

* `BareCurves.exists_forall_isTameMap`: curves in a compact set are tame maps.
-/

open ConifoldTransition Filter Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The values of a two-form change sign. -/
theorem apply_two_swap (f : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) : f ![v, w] = -f ![w, v] :=
  (congrArg f (funext fun i => by fin_cases i <;> rfl)).trans
    (f.map_swap ![w, v] (i := 0) (j := 1) zero_ne_one)

/-- A two-form is additive in its second vector. -/
theorem apply_two_add (f : E [⋀^Fin 2]→L[ℝ] ℝ) (v w w' : E) :
    f ![v, w + w'] = f ![v, w] + f ![v, w'] := by
  rw [apply_two_swap f v, apply_two_swap f v w, apply_two_swap f v w', ← neg_add]
  exact congrArg Neg.neg (f.map_vecCons_add ![v] w w')

/-- The sign of the second vector. -/
theorem apply_two_neg (f : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) : f ![v, -w] = -f ![v, w] := by
  have h := apply_two_add f v w (-w)
  rw [add_neg_cancel, f.map_coord_zero (m := ![v, 0]) 1 rfl] at h
  linarith

/-- A two-form is additive in its first vector. -/
theorem add_apply_two (f : E [⋀^Fin 2]→L[ℝ] ℝ) (v v' w : E) :
    f ![v + v', w] = f ![v, w] + f ![v', w] :=
  f.map_vecCons_add ![w] v v'

/-- A two-form is homogeneous in its first vector. -/
theorem smul_apply_two (f : E [⋀^Fin 2]→L[ℝ] ℝ) (t : ℝ) (v w : E) :
    f ![t • v, w] = t * f ![v, w] :=
  f.map_vecCons_smul ![w] t v

/-- The quadratic form of a two-form and an endomorphism, on a difference. -/
theorem apply_two_sub (f : E [⋀^Fin 2]→L[ℝ] ℝ) (A : E →L[ℝ] E) (v w : E) :
    f ![v - w, A (v - w)] = f ![v, A v] - f ![v, A w] - f ![w, A v] + f ![w, A w] := by
  have h (u : E) : f ![-w, u] = -f ![w, u] := by
    rw [apply_two_swap, apply_two_neg, ← apply_two_swap]
  rw [sub_eq_add_neg, map_add, map_neg, add_apply_two, apply_two_add, apply_two_add,
    apply_two_neg, apply_two_neg, h, h]
  ring

/-- The quadratic form on the negative of a vector. -/
theorem apply_two_neg_neg (f : E [⋀^Fin 2]→L[ℝ] ℝ) (A : E →L[ℝ] E) (v : E) :
    f ![-v, A (-v)] = f ![v, A v] := by
  rw [map_neg, apply_two_neg, apply_two_swap, apply_two_neg, neg_neg, apply_two_swap, neg_neg]

/-- The parallelogram law for this form. -/
theorem apply_two_sub_le {f : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E} (h : ∀ v, 0 ≤ f ![v, A v])
    (v w : E) : f ![v - w, A (v - w)] ≤ 2 * (f ![v, A v] + f ![w, A w]) := by
  have h1 := h (v + w)
  rw [map_add, add_apply_two, apply_two_add, apply_two_add] at h1
  rw [apply_two_sub]
  linarith

/-- **The Cauchy–Schwarz inequality** for a form that is invariant under a complex structure. -/
theorem abs_apply_two_le_of_invariant {f : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E}
    (hA : ∀ v, A (A v) = -v) (h : ∀ v w, f ![A v, A w] = f ![v, w]) (h0 : ∀ v, 0 ≤ f ![v, A v])
    (v w : E) : |f ![v, w]| ≤ √(f ![v, A v]) * √(f ![w, A w]) := by
  have h1 (t : ℝ) : f ![v + t • A w, A (v + t • A w)] =
      f ![w, A w] * (t * t) + -2 * f ![v, w] * t + f ![v, A v] := by
    have h2 : f ![A w, A v] = -f ![v, w] := by rw [h, apply_two_swap]
    have h3 : f ![v, A (A w)] = -f ![v, w] := by rw [hA, apply_two_neg]
    have h4 : f ![v, t • A (A w)] = t * f ![v, A (A w)] := by
      rw [apply_two_swap, smul_apply_two, apply_two_swap f (A (A w)) v]
      ring
    have h5 : f ![A w, t • A (A w)] = t * f ![w, A w] := by
      rw [apply_two_swap, smul_apply_two, apply_two_swap f (A (A w)), h]
      ring
    rw [map_add, map_smul, apply_two_add, add_apply_two, add_apply_two, smul_apply_two,
      smul_apply_two, h2, h4, h3, h5]
    ring
  have h2 := discrim_le_zero fun t => (h0 _).trans_eq (h1 t)
  rw [← Real.sqrt_mul (h0 v)]
  refine Real.abs_le_sqrt ?_
  rw [discrim] at h2
  linarith

/-- A form that bounds the products of the lengths of a vector and of its multiple by `i` bounds the
squares of lengths. -/
theorem sq_norm_le_of_mul_norm_le {f : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E} {D : E →L[ℝ] V} {c : ℝ}
    (hc : 0 < c) (hA : ∀ v, A (A v) = -v) (h : ∀ v, c * ‖D v‖ * ‖D (A v)‖ ≤ f ![v, A v]) (v : E) :
    ‖D v‖ ^ 2 ≤ 8 / c * f ![v, A v] := by
  have h1 : f ![v + A v, A (v + A v)] = 2 * f ![v, A v] := by
    have h2 (w : E) : f ![w, w] = 0 := f.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl zero_ne_one
    rw [map_add, hA, apply_two_add, apply_two_neg, add_apply_two, add_apply_two, h2, h2,
      apply_two_swap f (A v) v]
    ring
  have h3 := (h (v + A v)).trans_eq h1
  rw [map_add, map_add, hA, map_add, map_neg] at h3
  have h4 := h v
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  generalize D v = a at *
  generalize D (A v) = b at *
  have h5 : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by simpa using norm_sub_le (a + b) b
  have h6 : ‖a‖ ≤ ‖b + -a‖ + ‖b‖ := by
    have := norm_sub_le b (b + -a)
    rw [sub_add_cancel_left, neg_neg] at this
    linarith
  rcases le_total ‖a‖ (2 * ‖b‖) with h7 | h7
  · nlinarith [mul_le_mul_of_nonneg_left h7 (mul_nonneg hc.le (norm_nonneg a)),
      mul_nonneg (mul_nonneg hc.le (norm_nonneg a)) (norm_nonneg b)]
  · have h8 : ‖a‖ / 2 * (‖a‖ / 2) ≤ ‖a + b‖ * ‖b + -a‖ :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h8 hc.le]

/-- **A structure near a tame one** on a line: the form bounds the squares of the lengths. -/
theorem sq_norm_add_sq_norm_le {f : E [⋀^Fin 2]→L[ℝ] ℝ} {D : E →L[ℝ] V} {A A' : E →L[ℝ] E}
    {M N ε : ℝ} (hA : ∀ v, A (A v) = -v)
    (hf : ∀ v v', |f ![v, v']| ≤ M * √(f ![v, A v]) * √(f ![v', A v']))
    (hD : ∀ v, ‖D v‖ ^ 2 ≤ N * f ![v, A v]) (hN : 0 ≤ N) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεM : ε * M ≤ 1 / 2) (hf0 : ∀ v, 0 ≤ f ![v, A v]) {v : E}
    (h : f ![(A' - A) v, A ((A' - A) v)] ≤ ε ^ 2 * f ![v, A v]) :
    0 ≤ f ![v, A' v] ∧ ‖D (A' v)‖ ^ 2 + ‖D v‖ ^ 2 ≤ 10 * N * f ![v, A' v] := by
  have hs : A' v = A v + (A' - A) v := by simp
  have h1 : f ![v, A' v] = f ![v, A v] + f ![v, (A' - A) v] := by rw [← apply_two_add, ← hs]
  have h2 : f ![A v, A (A v)] = f ![v, A v] := by
    rw [hA, apply_two_neg, apply_two_swap, neg_neg]
  have h3 : |f ![v, (A' - A) v]| ≤ 1 / 2 * f ![v, A v] := by
    refine (hf _ _).trans ?_
    have h4 : √(f ![(A' - A) v, A ((A' - A) v)]) ≤ ε * √(f ![v, A v]) := by
      refine (Real.sqrt_le_sqrt h).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
    calc _ ≤ M * √(f ![v, A v]) * (ε * √(f ![v, A v])) := by gcongr
      _ = ε * M * (√(f ![v, A v]) * √(f ![v, A v])) := by ring
      _ ≤ _ := by
        rw [Real.mul_self_sqrt (hf0 v)]
        exact mul_le_mul_of_nonneg_right hεM (hf0 v)
  have h5 := hf0 v
  have h6 : 1 / 2 * f ![v, A v] ≤ f ![v, A' v] := by linarith [(abs_le.1 h3).1]
  refine ⟨by linarith, ?_⟩
  have h7 : ‖D (A v)‖ ^ 2 ≤ N * f ![v, A v] := (hD (A v)).trans_eq (by rw [h2])
  have h8 : ‖D ((A' - A) v)‖ ^ 2 ≤ N * f ![v, A v] := by
    refine (hD _).trans (mul_le_mul_of_nonneg_left (h.trans ?_) hN)
    exact mul_le_of_le_one_left h5 (pow_le_one₀ hε hε1)
  have h9 : ‖D (A' v)‖ ≤ ‖D (A v)‖ + ‖D ((A' - A) v)‖ := by
    rw [hs, map_add]
    exact norm_add_le _ _
  have h10 : ‖D (A' v)‖ ^ 2 ≤ (‖D (A v)‖ + ‖D ((A' - A) v)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h9 2
  have h11 : 5 * N * f ![v, A v] ≤ 10 * N * f ![v, A' v] := by
    have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 10 * N)
    linarith
  nlinarith [hD v, sq_nonneg (‖D (A v)‖ - ‖D ((A' - A) v)‖)]

end Pointwise

/-- The value of an alternating form on two vectors. -/
theorem abs_apply_two_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : |f ![u, v]| ≤ ‖f‖ * ‖u‖ * ‖v‖ := by
  have h := f.le_opNorm ![u, v]
  rw [Fin.prod_univ_two] at h
  exact h.trans_eq (mul_assoc _ _ _).symm

/-- A quadratic form that is positive on the sphere is bounded below. -/
theorem exists_mul_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E [⋀^Fin 2]→L[ℝ] ℝ) (A : E →L[ℝ] E)
    (h : ∀ u, u ≠ 0 → 0 < f ![u, A u]) : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ f ![u, A u] := by
  have hc : Continuous fun u => f ![u, A u] := f.cont.comp (continuous_pi (Fin.forall_fin_two.2
    ⟨continuous_id, A.continuous⟩))
  have h1 : ∀ u ∈ sphere (0 : E) 1, 0 < f ![u, A u] := fun u hu =>
    h u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
  obtain ⟨c, hc0, hcu⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' hc.continuousOn h1
  refine ⟨c, hc0, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [norm_zero, map_zero]
    exact (by simp : c * (0 : ℝ) ^ 2 = 0).trans_le (f.map_coord_zero 0 rfl).ge
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have h2 := hcu (‖u‖⁻¹ • u) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    have h3 : f ![‖u‖⁻¹ • u, A (‖u‖⁻¹ • u)] = ‖u‖⁻¹ ^ 2 * f ![u, A u] := by
      have := f.map_smul_univ (fun _ => ‖u‖⁻¹) ![u, A u]
      rw [Fin.prod_univ_two, ← pow_two, smul_eq_mul] at this
      rw [← this, map_smul]
      exact congrArg f (funext fun i => by fin_cases i <;> rfl)
    rw [h3, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
    exact h2

/-- A continuous family of quadratic forms that is positive at a point is bounded on both sides near
the point. -/
theorem exists_eventually_mul_sq_le {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {y₀ : Y} {f : Y → E [⋀^Fin 2]→L[ℝ] ℝ}
    {A : Y → E →L[ℝ] E} (hf : ContinuousAt f y₀) (hA : ContinuousAt A y₀)
    (h : ∀ u, u ≠ 0 → 0 < f y₀ ![u, A y₀ u]) : ∃ c > 0, ∃ C ≥ 0, ∀ᶠ y in 𝓝 y₀, ∀ u,
      c * ‖u‖ ^ 2 ≤ f y ![u, A y u] ∧ f y ![u, A y u] ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨c, hc, hcu⟩ := exists_mul_sq_le _ _ h
  refine ⟨c / 2, half_pos hc, ‖f y₀‖ * ‖A y₀‖ + c / 2, by positivity, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 y₀, ‖f y - f y₀‖ * ‖A y‖ + ‖f y₀‖ * ‖A y - A y₀‖ < c / 2 := by
    refine (((hf.sub_const (f y₀)).norm.mul hA.norm).add
      ((hA.sub_const (A y₀)).norm.const_mul ‖f y₀‖)).eventually_lt continuousAt_const ?_
    simpa using hc
  filter_upwards [h1] with y hy u
  have h2 : f y ![u, A y u] = f y₀ ![u, A y₀ u] +
      ((f y - f y₀) ![u, A y u] + f y₀ ![u, (A y - A y₀) u]) := by
    have h3 := apply_two_add (f y₀) u (A y₀ u) ((A y - A y₀) u)
    rw [sub_apply, add_sub_cancel] at h3
    have h4 : (f y - f y₀) ![u, A y u] = f y ![u, A y u] - f y₀ ![u, A y u] := rfl
    rw [h4, sub_apply]
    linarith
  have h3 := abs_le.1 ((abs_apply_two_le (f y - f y₀) u (A y u)).trans
    (mul_le_mul_of_nonneg_left ((A y).le_opNorm _) (by positivity)))
  have h4 := abs_le.1 ((abs_apply_two_le (f y₀) u ((A y - A y₀) u)).trans
    (mul_le_mul_of_nonneg_left ((A y - A y₀).le_opNorm _) (by positivity)))
  have h5 := abs_le.1 ((abs_apply_two_le (f y₀) u (A y₀ u)).trans
    (mul_le_mul_of_nonneg_left ((A y₀).le_opNorm _) (by positivity)))
  have h6 := mul_le_mul_of_nonneg_right hy.le (sq_nonneg ‖u‖)
  rw [h2]
  exact ⟨by linarith [hcu u], by linarith⟩

section Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (σ : SymplecticForm 𝓘(ℝ, E) X)
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {w : X → V}

omit [FiniteDimensional ℝ E] in
/-- The values of a form that tames `J` on complex lines. -/
theorem apply_nonneg_of_isTamed (ht : σ.IsTamed J) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ σ.toFun x ![v, J x v] := by
  rcases eq_or_ne v 0 with h | h
  · rw [h]
    exact (ContinuousAlternatingMap.map_coord_zero _ 0 rfl).ge
  · exact (ht x v h).le

section Within

omit [FiniteDimensional ℝ E]

variable {σ} {x : X} {A B C : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ε : ℝ}

/-- For a larger bound more endomorphisms are close to each other. -/
theorem isWithin_mono (ht : σ.IsTamed J) {δ : ℝ} (h0 : 0 ≤ ε) (hδ : ε ≤ δ)
    (h : IsWithin σ J ε x A B) : IsWithin σ J δ x A B := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hδ 2)
    (apply_nonneg_of_isTamed σ ht x v))

/-- The distance of endomorphisms is symmetric. -/
theorem isWithin_symm (h : IsWithin σ J ε x A B) : IsWithin σ J ε x B A := fun v => by
  rw [show (B - A) v = -(A - B) v by simp]
  exact (apply_two_neg_neg (E := E) (σ.toFun x) (J x) ((A - B) v)).trans_le (h v)

/-- The triangle inequality, up to a factor. -/
theorem isWithin_two_mul (ht : σ.IsTamed J) (hB : IsWithin σ J ε x A B)
    (hC : IsWithin σ J ε x A C) : IsWithin σ J (2 * ε) x B C := fun v => by
  have h1 : (B - C) v = (A - C) v - (A - B) v := by simp
  have h2 := apply_two_sub_le (E := E) (f := σ.toFun x) (A := J x) (apply_nonneg_of_isTamed σ ht x)
    ((A - C) v) ((A - B) v)
  rw [h1]
  exact h2.trans ((mul_le_mul_of_nonneg_left (add_le_add (hC v) (hB v)) two_pos.le).trans_eq
    (by ring))

end Within

omit [FiniteDimensional ℝ E] in
/-- Near a point the differential of a map, a family of endomorphisms and a symplectic form are
continuous families in coordinates. -/
theorem exists_tangentCoordinates {P : Type*} [TopologicalSpace P]
    {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {t₀ : P} {x₀ : X}
    (hJ : ContinuousAt (fun q : P × X => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (J q.1 q.2)) (t₀, x₀)) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) :
    ∃ (S : X → E [⋀^Fin 2]→L[ℝ] ℝ) (D : X → E →L[ℝ] V) (A : P × X → E →L[ℝ] E)
      (T : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] E), ContinuousAt S x₀ ∧ ContinuousAt D x₀ ∧
      ContinuousAt A (t₀, x₀) ∧ (∀ v, T x₀ v = v) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ v v' : TangentSpace 𝓘(ℝ, E) x,
        σ.toFun x ![v, v'] = S x ![T x v, T x v'] ∧
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x v = D x (T x v) ∧
        ∀ t, T x (J t x v) = A (t, x) (T x v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let C : X → E →L[ℝ] E := fun x =>
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E x₀) (achart E x) x
  let C' : X → E →L[ℝ] E := fun x =>
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E x) (achart E x₀) x
  let D : X → E →L[ℝ] V := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, V) id w
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w) x₀
  let A : P × X → E →L[ℝ] E := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) Prod.snd Prod.snd
    (fun q : P × X => J q.1 q.2) (t₀, x₀)
  let S : X → E [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
    formInChartB 𝓘(ℝ, E) x₀ σ.toFun (extChartAt 𝓘(ℝ, E) x₀ x)
  have hx₀ := mem_chart_source E x₀
  have hC : ∀ x ∈ (chartAt E x₀).source, ∀ u, C x (C' x u) = u := fun x hx u =>
    ((tangentBundleCore 𝓘(ℝ, E) X).coordChange_comp (achart E x) (achart E x₀) (achart E x) x
      ⟨⟨mem_chart_source E x, hx⟩, mem_chart_source E x⟩ u).trans
      ((tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E x) x (mem_chart_source E x) u)
  have hD : ∀ x ∈ (chartAt E x₀).source, ∀ u, D x u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x (C x u) := fun x hx u => by
    refine (congrArg (fun L => L u) (inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V)) id w
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w) (x₀ := x₀) (x := x) hx (mem_univ _))).trans ?_
    rw [tangentBundleCore_coordChange_model_space]
    rfl
  have hA : ∀ t, ∀ x ∈ (chartAt E x₀).source, ∀ u : E, A (t, x) u = C' x (J t x (C x u)) :=
    fun t x hx u => congrArg (fun L => L u) (inTangentCoordinates_eq (I := 𝓘(ℝ, E))
      (I' := 𝓘(ℝ, E)) Prod.snd Prod.snd (fun q : P × X => J q.1 q.2) (x₀ := (t₀, x₀)) (x := (t, x))
      hx hx)
  have hS : ∀ x ∈ (chartAt E x₀).source, ∀ u u' : E, S x ![u, u'] =
      σ.toFun x ![C x u, C x u'] := fun x hx u u' => by
    have h1 : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x) = x :=
      (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
    have h2 : ∀ y, y = x → (show E [⋀^Fin 2]→L[ℝ] ℝ from σ.toFun y).compContinuousLinearMap
        (tangentCoordChange 𝓘(ℝ, E) x₀ y y) ![u, u'] = σ.toFun x ![C x u, C x u'] := by
      rintro y rfl
      exact congrArg (σ.toFun y) (funext fun i => by fin_cases i <;> rfl)
    exact h2 _ h1
  refine ⟨S, D, A, C', ?_, ((hw x₀).mfderiv_const (m := ∞) (by simp)).continuousAt,
    ((continuousAt_hom_bundle _ _).1 hJ).2, fun u =>
      (tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E x₀) x₀ hx₀ u, ?_⟩
  · have h1 := (StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1 x₀
    have h2 := (h1.continuousOn.continuousAt ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀)))
    exact ContinuousAt.comp h2 (continuousAt_extChartAt x₀)
  · filter_upwards [(chartAt E x₀).open_source.mem_nhds hx₀] with x hx v v'
    refine ⟨((hS x hx _ _).trans (congrArg (σ.toFun x) (congrArg₂ (fun a b : E => ![a, b])
      (hC x hx v) (hC x hx v')))).symm, ((hD x hx _).trans (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x)
      (hC x hx v))).symm, fun t => ((hA t x hx _).trans (congrArg (fun v => C' x (J t x v))
        (hC x hx v))).symm⟩

/-- On a compact set a taming form bounds itself and the squares of lengths. -/
theorem exists_forall_abs_le (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {K : Set X} (hK : IsCompact K) : ∃ M, 0 ≤ M ∧ ∀ x ∈ K,
    (∀ v v' : TangentSpace 𝓘(ℝ, E) x, |σ.toFun x ![v, v']| ≤
      M * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v'])) ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) x, ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x v)‖ ^ 2 ≤
      M * σ.toFun x ![v, J x v] := by
  have hq := apply_nonneg_of_isTamed σ ht
  refine hK.induction_on (p := fun s => ∃ M, 0 ≤ M ∧ ∀ x ∈ s,
    (∀ v v' : TangentSpace 𝓘(ℝ, E) x, |σ.toFun x ![v, v']| ≤
      M * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v'])) ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) x, ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x v)‖ ^ 2 ≤
      M * σ.toFun x ![v, J x v]) ⟨0, le_rfl, by simp⟩ (fun s t hst ⟨M, h0, h⟩ =>
        ⟨M, h0, fun x hx => h x (hst hx)⟩) ?_ ?_
  · rintro s t ⟨M, h0, h⟩ ⟨M', h0', h'⟩
    refine ⟨max M M', h0.trans (le_max_left _ _), fun x hx => ?_⟩
    obtain hx | hx := hx
    · refine ⟨fun v v' => ((h x hx).1 v v').trans ?_, fun v => ((h x hx).2 v).trans ?_⟩
      · gcongr
        exact le_max_left _ _
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hq x v)
    · refine ⟨fun v v' => ((h' x hx).1 v v').trans ?_, fun v => ((h' x hx).2 v).trans ?_⟩
      · gcongr
        exact le_max_right _ _
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hq x v)
  · intro x₀ _
    obtain ⟨S, D, A', T, hS, hD, hA', hT, hnear'⟩ := exists_tangentCoordinates σ (t₀ := ())
      (J := fun _ => J) (ContinuousAt.comp (f := Prod.snd) (x := ((), x₀))
        (hJ.contMDiff x₀).continuousAt continuousAt_snd) hw
    obtain ⟨A, hA, hnear⟩ : ∃ A : X → E →L[ℝ] E, ContinuousAt A x₀ ∧
        ∀ᶠ x in 𝓝 x₀, ∀ v v' : TangentSpace 𝓘(ℝ, E) x, σ.toFun x ![v, v'] = S x ![T x v, T x v'] ∧
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x v = D x (T x v) ∧ T x (J x v) = A x (T x v) :=
      ⟨fun x => A' ((), x), hA'.comp (f := fun x => ((), x)) (by fun_prop), hnear'.mono
        fun x hx v v' => ⟨(hx v v').1, (hx v v').2.1, (hx v v').2.2 ()⟩⟩
    obtain ⟨c, hc, _, -, hcu⟩ := exists_eventually_mul_sq_le hS hA fun u hu => by
      obtain ⟨h1, -, h3⟩ := hnear.self_of_nhds u (J x₀ u)
      have h4 : ∀ v, v = u → 0 < S x₀ ![v, A x₀ v] → 0 < S x₀ ![u, A x₀ u] := by
        rintro _ rfl h
        exact h
      exact h4 _ (hT u) ((ht x₀ u hu).trans_eq (h1.trans (by rw [h3])))
    have h2 := hS.norm.eventually_lt continuousAt_const (lt_add_one ‖S x₀‖)
    have h3 := hD.norm.eventually_lt continuousAt_const (lt_add_one ‖D x₀‖)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hnear.and (hcu.and (h2.and h3))),
      max ((‖S x₀‖ + 1) * (1 / c)) ((‖D x₀‖ + 1) ^ 2 * (1 / c)), by positivity, ?_⟩
    rintro x ⟨hx, hx1, hx2, hx3⟩
    have key' (v : TangentSpace 𝓘(ℝ, E) x) : ‖T x v‖ ^ 2 ≤ 1 / c * σ.toFun x ![v, J x v] := by
      obtain ⟨h4, -, h5⟩ := hx v (J x v)
      rw [h4, h5, div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
      exact (hx1 (T x v)).1
    refine ⟨fun v v' => ?_, fun v => ?_⟩
    · have h4 (v : TangentSpace 𝓘(ℝ, E) x) : ‖T x v‖ ≤ √(1 / c) * √(σ.toFun x ![v, J x v]) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le (key' v)
      rw [(hx v v').1]
      calc _ ≤ ‖S x‖ * ‖T x v‖ * ‖T x v'‖ := abs_apply_two_le _ _ _
        _ ≤ (‖S x₀‖ + 1) * (√(1 / c) * √(σ.toFun x ![v, J x v])) *
            (√(1 / c) * √(σ.toFun x ![v', J x v'])) := by
          gcongr
          · exact h4 v
          · exact h4 v'
        _ = (‖S x₀‖ + 1) * (√(1 / c) * √(1 / c)) * √(σ.toFun x ![v, J x v]) *
            √(σ.toFun x ![v', J x v']) := by ring
        _ ≤ _ := by
          rw [Real.mul_self_sqrt (by positivity)]
          gcongr
          exact le_max_left _ _
    · rw [(hx v v).2.1]
      calc _ ≤ (‖D x‖ * ‖T x v‖) ^ 2 := by
            gcongr
            exact (D x).le_opNorm _
        _ ≤ (‖D x₀‖ + 1) ^ 2 * ‖T x v‖ ^ 2 := by
          rw [mul_pow]
          gcongr
        _ ≤ (‖D x₀‖ + 1) ^ 2 * (1 / c * σ.toFun x ![v, J x v]) := by
          gcongr
          exact key' v
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hq x v)

omit [FiniteDimensional ℝ E] in
/-- Holomorphic curves for structures near a tame one are tame maps, where the form bounds itself
and the squares of lengths. -/
theorem isTameMap_of_isHolomorphic (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {M N ε : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hεM : ε * M ≤ 1 / 2) {L : Set X} {u : BareMap L}
    {J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : ∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p)))
    (hu : u.IsHolomorphic J')
    (hσ : ∀ p, ∀ v v' : TangentSpace 𝓘(ℝ, E) (u.toFun p), |σ.toFun (u.toFun p) ![v, v']| ≤
      M * √(σ.toFun (u.toFun p) ![v, J (u.toFun p) v]) *
        √(σ.toFun (u.toFun p) ![v', J (u.toFun p) v']))
    (hd : ∀ p, ∀ v : TangentSpace 𝓘(ℝ, E) (u.toFun p),
      ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p) v)‖ ^ 2 ≤
        N * σ.toFun (u.toFun p) ![v, J (u.toFun p) v]) : IsTameMap σ u w (10 * N) := by
  have key (p : u.carrier) : 0 ≤ areaDensity σ u p ∧
      ‖partialDeriv (w ∘ u.toFun) 0 p‖ ^ 2 + ‖partialDeriv (w ∘ u.toFun) 1 p‖ ^ 2 ≤
        10 * N * areaDensity σ u p := by
    let v : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))
    have h1 : areaDensity σ u p = σ.toFun (u.toFun p) ![v, J' p (u.toFun p) v] := by
      rw [← hu.2 p]
      exact congrArg (σ.toFun (u.toFun p)) (funext fun i => by fin_cases i <;> rfl)
    have h2 (j : Fin 2) : partialDeriv (w ∘ u.toFun) j p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single j (1 : ℝ))) :=
      DFunLike.congr_fun (mfderiv_comp p ((hw _).mdifferentiableAt (by simp))
        ((hu.1 _).mdifferentiableAt (by simp))) _
    rw [h1, h2, h2, hu.2 p]
    exact sq_norm_add_sq_norm_le (E := E) (V := V) (f := σ.toFun (u.toFun p))
      (D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p)) (A := J (u.toFun p)) (A' := J' p (u.toFun p))
      (fun v => DFunLike.congr_fun (hJ.comp_self (u.toFun p)) v) (hσ p) (hd p) hN hM hε hε1 hεM
      (apply_nonneg_of_isTamed σ ht _) (h p v)
  exact ⟨hu.1, fun p => (key p).1, fun p => (key p).2⟩

/-- **Curves are tame maps**: in a compact set this holds for all structures near a tame one. -/
theorem exists_forall_isTameMap (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {K : Set X} (hK : IsCompact K) :
    ∃ ε > 0, ∃ C, ∀ {L : Set X} (u : BareMap L)
      (J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      (∀ p, u.toFun p ∈ K) → IsTameMap σ u w C := by
  obtain ⟨M, hM, hMK⟩ := exists_forall_abs_le σ hJ ht hw hK
  refine ⟨1 / (2 * (M + 1)), by positivity, 10 * M, fun u J' h hu hK' =>
    isTameMap_of_isHolomorphic σ hJ ht hw hM hM (by positivity) ?_ ?_ h hu
      (fun p => (hMK _ (hK' p)).1) fun p => (hMK _ (hK' p)).2⟩
  · rw [div_le_one (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    linarith

end Compact

end BareCurves
