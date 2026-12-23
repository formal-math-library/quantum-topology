/-
Diagonal quadratic functions and sign changes, for examples of pseudo-gradients.
-/
import Canon.Lemmas.Manifold.Morse
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Diagonal quadratic functions and sign changes

Critical points, indices and gradient fields of `∑ wᵢ xᵢ²` on a Euclidean space, and the sign of
a real function whose derivative is positive at each of its zeros.

## Main results

* `Export.Manifold.DiagQuadratic.morseIndexB_quad`: the index is the number of negative weights;
* `Export.Manifold.DiagQuadratic.fderiv_quad_grad_pos`: the gradient increases the function;
* `Export.Manifold.DiagQuadratic.mfderiv_apply_of_eq_quad`: the derivative of a function that is
  a diagonal quadratic function in a chart;
* `Export.Manifold.hasFDerivAt_rough`, `Export.Manifold.not_contDiff_rough`: a function on the
  line without critical points which is `C¹` and not `C²`;
* `Export.Manifold.pos_of_deriv_pos_at_zeros`: such a function stays positive to the right.
-/

open Filter Set QuadraticForm
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.Manifold

namespace DiagQuadratic

variable {n : ℕ} (w : Fin n → ℝ)

/-- The bilinear form `(u, v) ↦ ∑ wᵢ uᵢ vᵢ`. -/
def form : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i, w i • (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- The function `∑ wᵢ xᵢ²`. -/
def quad (x : EuclideanSpace ℝ (Fin n)) : ℝ := form w x x

/-- The gradient `2 wᵢ xᵢ` of `∑ wᵢ xᵢ²`. -/
def grad (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => 2 * w i * x i

theorem form_apply (u v : EuclideanSpace ℝ (Fin n)) : form w u v = ∑ i, w i * (u i * v i) := by
  simp [form, EuclideanSpace.proj]

theorem quad_apply (x : EuclideanSpace ℝ (Fin n)) : quad w x = ∑ i, w i * x i ^ 2 := by
  simp [quad, form_apply, sq]

theorem contDiff_quad : ContDiff ℝ ∞ (quad w) := (form w).contDiff.clm_apply contDiff_id

theorem contMDiff_quad : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (quad w) := (contDiff_quad w).contMDiff

theorem fderiv_quad_apply (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (quad w) x v = ∑ i, 2 * w i * x i * v i := by
  rw [show quad w = fun v => form w v v from rfl, SecondDerivative.fderiv_bilin_self]
  simp only [add_apply, ContinuousLinearMap.flip_apply, form_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mfderiv_quad_apply (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (quad w) x v = ∑ i, 2 * w i * x i * v i := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_quad_apply w x v

theorem isCriticalPoint_quad_iff (hw : ∀ i, w i ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    _root_.Manifold.IsCriticalPoint (𝓡 n) (quad w) x ↔ x = 0 := by
  rw [_root_.Manifold.isCriticalPoint_iff_fderiv]
  refine ⟨fun h => ?_, fun h => ⟨(contDiff_quad w).differentiable (by simp) _, ?_⟩⟩
  · ext i
    have hi := DFunLike.congr_fun h.2 (EuclideanSpace.single i 1)
    rw [fderiv_quad_apply] at hi
    simpa [hw i] using hi
  · ext v
    simp [h, fderiv_quad_apply]

theorem isNondegenerateCriticalPointB_quad (hw : ∀ i, w i ≠ 0) :
    _root_.Manifold.IsNondegenerateCriticalPointB (𝓡 n) (quad w) 0 := by
  rw [_root_.Manifold.isNondegenerateCriticalPoint_iff_fderiv,
    ← _root_.Manifold.isCriticalPoint_iff_fderiv, isCriticalPoint_quad_iff w hw]
  refine ⟨rfl, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (by ext i; simpa using h i)
  refine ⟨EuclideanSpace.single i 1, ?_⟩
  rw [show quad w = fun v => form w v v from rfl, SecondDerivative.fderiv_fderiv_bilin_self]
  simp [form_apply, hi, hw i]

theorem morseIndexB_quad (x : EuclideanSpace ℝ (Fin n)) :
    _root_.Manifold.morseIndexB (𝓡 n) (quad w) x = {i | w i < 0}.ncard := by
  rw [show quad w = fun v => form w v v from rfl, _root_.Manifold.morseIndex_bilin_self]
  have hQ : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (form w + (form w).flip).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ fun i => 2 * w i) := by
    refine ⟨⟨WithLp.linearEquiv 2 ℝ (Fin n → ℝ), fun p => ?_⟩⟩
    simp [form_apply, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
  congr 1
  ext i
  constructor <;> intro h <;> simp only [Set.mem_ofPred_eq] at h ⊢ <;> linarith

theorem contMDiff_grad : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
    fun x => (⟨x, grad w x⟩ : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n))) := fun x =>
  contMDiffAt_vectorSpace_iff_contDiffAt.2 (contDiff_euclidean.2 fun i =>
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contDiffAt

@[simp] theorem grad_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    grad w x i = 2 * w i * x i := rfl

@[simp] theorem grad_zero : grad w 0 = 0 := by ext i; simp

theorem fderiv_quad_grad_pos (hw : ∀ i, w i ≠ 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ∑ i, 2 * w i * x i * grad w x i := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (by ext i; simpa using h i)
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [grad_apply]; exact mul_self_nonneg _
  · rw [grad_apply]; exact mul_self_pos.2 (mul_ne_zero (mul_ne_zero two_ne_zero (hw i)) hi)

/-- With weights `±1` the coordinates of the vector space are a chart at the origin in which
`∑ wᵢ xᵢ²` is itself and its gradient has the components `2 wᵢ xᵢ`. -/
theorem exists_normalForm_quad (hw : ∀ i, w i = 1 ∨ w i = -1) {p : EuclideanSpace ℝ (Fin n)}
    (hp : _root_.Manifold.IsCriticalPoint (𝓡 n) (quad w) p) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)), ∃ ε : Fin n → ℝ,
      p ∈ e.source ∧ e p = 0 ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ x ∈ e.source,
        quad w x = quad w p + ∑ i, ε i * e x i ^ 2 ∧
          mfderiv (𝓡 n) (𝓡 n) e x (grad w x) = WithLp.toLp 2 fun i => 2 * ε i * e x i := by
  obtain rfl := (isCriticalPoint_quad_iff w
    (fun i => by rcases hw i with h | h <;> simp [h]) p).1 hp
  refine ⟨chartAt _ 0, IsManifold.chart_mem_maximalAtlas _, w, ?_, ?_, hw, fun x _ => ?_⟩
  · simp [chartAt_self_eq]
  · simp [chartAt_self_eq]
  · refine ⟨by simp [quad_apply, chartAt_self_eq], ?_⟩
    rw [chartAt_self_eq]
    exact (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x => L (grad w x))
      (mfderiv_id (I := 𝓡 n) (x := x))).trans rfl

/-- If on the domain of a chart `e` a function is `c + ∑ εᵢ eᵢ²`, then its derivative along `v`
is `∑ 2 εᵢ eᵢ v'ᵢ`, where `v'` is the image of `v` under the differential of the chart. -/
theorem mfderiv_apply_of_eq_quad {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {c : ℝ}
    (hf : ∀ x ∈ e.source, f x = c + ∑ i, w i * e x i ^ 2) {x : M} (hx : x ∈ e.source)
    (v : TangentSpace (𝓡 n) x) :
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v : ℝ) =
      ∑ i, 2 * w i * e x i *
        (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e x v) i := by
  have hloc : f =ᶠ[𝓝 x] (fun y => c + quad w y) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp [hf y hy, quad_apply]
  have hde : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
    (contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)
  have hq : DifferentiableAt ℝ (fun y => c + quad w y) (e x) :=
    ((contDiff_quad w).differentiable (by simp) _).const_add c
  rw [hloc.mfderiv_eq, mfderiv_comp x hq.mdifferentiableAt hde]
  show (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => c + quad w y) (e x)
    (mfderiv (𝓡 n) (𝓡 n) e x v) : ℝ) = _
  rw [mfderiv_eq_fderiv, fderiv_const_add]
  exact fderiv_quad_apply w _ _

end DiagQuadratic

/-- The function `t + t |t|` of the coordinate `t` of the line: it increases everywhere, and it
is `C¹` but not `C²`. -/
def rough (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 + x 0 * |x 0|

/-- The derivative of `t + t |t|` is `1 + 2 |t|`. -/
theorem hasFDerivAt_rough (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt rough ((1 + 2 * |x 0|) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t + t * |t|) (1 + 2 * |x 0|) (x 0) := by
    refine (hasDerivAt_id (x 0)).add ?_
    rcases lt_trichotomy (x 0) 0 with h | h | h
    · have := (hasDerivAt_id (x 0)).mul (hasDerivAt_abs_neg h)
      simp only [id_eq, one_mul, mul_neg, mul_one] at this
      rwa [show 2 * |x 0| = |x 0| + -x 0 by rw [abs_of_neg h]; ring]
    · rw [h, hasDerivAt_iff_tendsto_slope]
      simp only [abs_zero, mul_zero]
      have habs : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine habs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [slope_def_field, mul_div_cancel_left₀ |t| (show t ≠ 0 from ht)]
    · have := (hasDerivAt_id (x 0)).mul (hasDerivAt_abs_pos h)
      simp only [id_eq, one_mul, mul_one] at this
      rwa [show 2 * |x 0| = |x 0| + x 0 by rw [abs_of_pos h]; ring]
  exact h1.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

/-- The function `t + t |t|` is not twice differentiable at zero. -/
theorem not_contDiff_rough : ¬ContDiff ℝ ∞ rough := fun h => by
  refine not_differentiableAt_abs_zero ?_
  set v := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hd : Differentiable ℝ fun t : ℝ => (fderiv ℝ rough (t • v) v - 1) / 2 := by
    have h1 : Differentiable ℝ (fderiv ℝ rough) :=
      (h.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
    exact (((h1.comp (differentiable_id.smul_const v)).clm_apply
      (differentiable_const v)).sub_const 1).div_const 2
  have he : (fun t : ℝ => (fderiv ℝ rough (t • v) v - 1) / 2) = fun t => |t| := by
    funext t
    simp [(hasFDerivAt_rough (t • v)).fderiv, v]
  have h0 := hd 0
  rw [he] at h0
  exact h0

/-- A function with positive derivative at each of its zeros which is positive at `a` is positive
at all later points. -/
theorem pos_of_deriv_pos_at_zeros {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t, g t = 0 → ∃ d, 0 < d ∧ HasDerivAt g d t) {a b : ℝ} (ha : 0 < g a) (hab : a ≤ b) :
    0 < g b := by
  by_contra! hb
  have hK : IsCompact (Icc a b ∩ {t | g t ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le hg continuous_const)
  obtain ⟨u, ⟨⟨hau, hub⟩, hu⟩, hmin⟩ := hK.exists_isLeast ⟨b, right_mem_Icc.2 hab, hb⟩
  have hau' : a < u := hau.lt_of_ne fun he => by
    subst he; exact absurd hu (not_le.2 ha)
  have hpos : ∀ᶠ t in 𝓝[<] u, 0 < g t := by
    filter_upwards [Ioo_mem_nhdsLT hau'] with t ht
    by_contra! hle
    exact absurd (hmin ⟨⟨ht.1.le, ht.2.le.trans hub⟩, hle⟩) (not_le.2 ht.2)
  have hu0 : g u = 0 :=
    le_antisymm hu (ge_of_tendsto hg.continuousWithinAt (hpos.mono fun t ht => ht.le))
  obtain ⟨d, hd, hder⟩ := h u hu0
  have hslope : ∀ᶠ t in 𝓝[<] u, 0 < slope g u t :=
    ((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono _ fun t ht => ne_of_lt ht)).eventually_const_lt hd
  obtain ⟨t, ⟨ht, hts⟩, htu⟩ := ((hpos.and hslope).and self_mem_nhdsWithin).exists
  rw [slope_def_field, hu0, sub_zero, div_pos_iff] at hts
  rcases hts with ⟨-, hc⟩ | ⟨hc, -⟩
  · exact absurd hc (not_lt.2 (sub_nonpos.2 (le_of_lt htu)))
  · exact absurd hc (not_lt.2 ht.le)

/-- A function with positive derivative at each of its zeros is negative before a zero and
positive after it. -/
theorem sign_of_deriv_pos_at_zeros {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t, g t = 0 → ∃ d, 0 < d ∧ HasDerivAt g d t) {t₀ : ℝ} (h₀ : g t₀ = 0) :
    (∀ t, t₀ < t → 0 < g t) ∧ ∀ t, t < t₀ → g t < 0 := by
  have right : ∀ s, g s = 0 → ∀ t, s < t → 0 < g t := by
    intro s hs t hst
    obtain ⟨d, hd, hder⟩ := h s hs
    have hslope : ∀ᶠ r in 𝓝[>] s, 0 < slope g s r :=
      ((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
        (nhdsWithin_mono _ fun r hr => ne_of_gt hr)).eventually_const_lt hd
    obtain ⟨r, hr, hsr, hrt⟩ := (hslope.and (Ioo_mem_nhdsGT hst)).exists
    rw [slope_def_field, hs, sub_zero] at hr
    exact pos_of_deriv_pos_at_zeros hg h ((div_pos_iff_of_pos_right (sub_pos.2 hsr)).1 hr) hrt.le
  refine ⟨right t₀ h₀, fun t ht => ?_⟩
  rcases lt_trichotomy (g t) 0 with hlt | heq | hgt
  · exact hlt
  · exact absurd (right t heq t₀ ht) (by rw [h₀]; exact lt_irrefl 0)
  · exact absurd (pos_of_deriv_pos_at_zeros hg h hgt ht.le) (by rw [h₀]; exact lt_irrefl 0)

end Export.Manifold
