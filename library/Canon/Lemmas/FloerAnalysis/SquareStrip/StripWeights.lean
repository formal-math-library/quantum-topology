/-
Products of functions on a wide strip with weights.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneFunctions
import Canon.Lemmas.FloerAnalysis.SquareStrip.TimeBounds

/-!
# Weights on a wide strip

The weight of a component is the product of a function on the plane, which is constant behind the
edges of the pages, with a function of the coordinate across the strip.

## Main result

* `FloerAnalysis.IsNearWide.abs_integral_sub_le`: **the product formula** for the operator on the
  wide strip and an operator that is near it behind the edges.
-/

open Complex Filter MeasureTheory Set Topology
open SeibergWitten.DiscSurface (IsPlaneTest planeOperator)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {K₁ : ℝ} {W : Fin d → Set ℂ}
  {A C : ℂ → EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}

/-- The operator with the coefficients `A` and `C` acts on functions with supports in the sets
`W i`. It is the operator on the wide strip over the pages, and nearly so behind their edges. -/
structure IsNearWide (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (K₁ : ℝ) (W : Fin d → Set ℂ)
    (A C : ℂ → EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) : Prop where
  mem_componentTests (a : ℂ → EuclideanSpace ℂ (Fin d)) (ha : a ∈ componentTests W) :
    planeOperator (fun _ => (-I) • .id ℝ _) A C a ∈ componentTests W
  page {z : ℂ} (hz : z.re ∈ Icc 0 1) : A z = .id ℝ _ ∧ C z = wideField S m c z
  norm_sub_le {i : Fin d} {z : ℂ} (hz : z ∈ W i) (hz' : z.re ∉ Icc 0 1)
    (b : EuclideanSpace ℂ (Fin d)) :
    ‖A z b i - b i‖ ≤ ‖b i‖ / 8 ∧ ‖C z b i - wideField S m c z b i‖ ≤ K₁ * ‖b i‖

/-- The weights with the factors `θ` and `l`. -/
def stripWeight (θ : ℂ → ℝ) (l : Fin d → ℝ → ℝ) (i : Fin d) (z : ℂ) : ℝ := θ z * l i z.re

/-- The weights with the factors `θ` and `l` have supports in the sets `W i` and in the strip. The
cut-off function `θ` changes on the pages only, and there all components have the same weight. -/
structure IsStripWeight (W : Fin d → Set ℂ) (α β : ℝ) (θ : ℂ → ℝ) (l : Fin d → ℝ → ℝ) : Prop where
  contDiff_cutoff : ContDiff ℝ ∞ θ
  hasCompactSupport : HasCompactSupport (fderiv ℝ θ)
  abs_cutoff_le (z : ℂ) : |θ z| ≤ 1
  cutoff_eq (z : ℂ) (hz : z.re ∉ Icc 0 1) : θ z = 1 ∧ fderiv ℝ θ z = 0
  contDiff (i : Fin d) : ContDiff ℝ ∞ (l i)
  eq_of_mem (x : ℝ) (hx : x ∈ Icc 0 1) (i j : Fin d) : l i x = l j x
  mem_Icc (i : Fin d) (x : ℝ) (hx : l i x ≠ 0) : x ∈ Icc α β
  tsupport_subset (i : Fin d) : tsupport (stripWeight θ l i) ⊆ W i

/-- Behind the edges each component of the potential depends on one component. -/
private theorem wideField_apply_eq {z : ℂ} (hz : z.re ∉ Icc 0 1) {a b : EuclideanSpace ℂ (Fin d)}
    {i : Fin d} {r : ℝ} (h : a i = r • b i) :
    wideField S m c z a i = r • wideField S m c z b i := by
  have h1 : wideField S m c z = FurtherProofs.InstantonKnot.wallField m c (z.re, z.im) := by
    rw [wideField, indicator_of_notMem (by exact hz), zero_add]
  rw [h1, FurtherProofs.InstantonKnot.wallField_apply, wallMap_apply, wallMap_apply, h]
  simp only [real_smul, map_mul, conj_ofReal, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  push_cast
  ring

variable {θ : ℂ → ℝ} {l : Fin d → ℝ → ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)}

/-- The derivatives of a component with a weight. -/
private theorem fderiv_cutComponents (hθ : Differentiable ℝ θ) (hl : ∀ i, Differentiable ℝ (l i))
    (ha : Differentiable ℝ a) (z v : ℂ) (i : Fin d) :
    fderiv ℝ (cutComponents (stripWeight θ l) a) z v i =
      fderiv ℝ θ z v • l i z.re • a z i + (θ z * (deriv (l i) z.re * v.re)) • a z i +
        stripWeight θ l i z • fderiv ℝ a z v i := by
  let P (i : Fin d) : EuclideanSpace ℂ (Fin d) →L[ℝ] ℂ := PiLp.proj 2 (fun _ => ℂ) i
  have h1 (i : Fin d) : HasFDerivAt (fun z => stripWeight θ l i z • a z i)
      (stripWeight θ l i z • (P i).comp (fderiv ℝ a z) + (θ z • deriv (l i) z.re • reCLM +
        l i z.re • fderiv ℝ θ z).smulRight (a z i)) z :=
    ((hθ z).hasFDerivAt.mul ((hl i z.re).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt)).smul
      ((P i).hasFDerivAt.comp z (ha z).hasFDerivAt)
  have h2 : DifferentiableAt ℝ (cutComponents (stripWeight θ l) a) z :=
    (differentiableAt_piLp 2).2 fun i => (h1 i).differentiableAt
  have h3 := congrArg (· v) (((P i).hasFDerivAt.comp z h2.hasFDerivAt).unique (h1 i))
  refine h3.trans ?_
  change stripWeight θ l i z • fderiv ℝ a z v i + (θ z * (deriv (l i) z.re * v.re) +
    l i z.re * fderiv ℝ θ z v) • a z i = _
  simp only [real_smul]
  push_cast
  ring

namespace IsStripWeight

variable {α β : ℝ} (h : IsStripWeight W α β θ l)
include h

/-- Smooth functions with a weight have supports in the sets `W i`. -/
theorem cutComponents_mem (ha : IsStripTest α β a) :
    cutComponents (stripWeight θ l) a ∈ componentTests W := fun i => by
  refine ⟨(h.contDiff_cutoff.mul ((h.contDiff i).comp reCLM.contDiff)).smul
    (((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars
      ℝ).contDiff.comp ha.contDiff), ?_,
    (tsupport_smul_subset_left _ _).trans (h.tsupport_subset i)⟩
  exact ha.hasCompactSupport.mono fun z hz h0 => hz (by simp [cutComponents, h0])

theorem exists_abs_le : ∃ b, 0 ≤ b ∧ ∀ i x, |l i x| ≤ b ∧ |deriv (l i) x| ≤ b := by
  have h1 (i : Fin d) : HasCompactSupport (l i) :=
    .of_support_subset_isCompact isCompact_Icc fun x hx => h.mem_Icc i x hx
  choose b₁ hb₁ using fun i => (h1 i).exists_bound_of_continuous (h.contDiff i).continuous
  choose b₂ hb₂ using fun i =>
    (h1 i).deriv.exists_bound_of_continuous ((h.contDiff i).continuous_deriv (by simp))
  obtain ⟨b, hb⟩ := Finite.exists_le fun i => max (b₁ i) (b₂ i)
  exact ⟨|b|, abs_nonneg b, fun i x =>
    ⟨(hb₁ i x).trans (((le_max_left _ _).trans (hb i)).trans (le_abs_self b)),
      (hb₂ i x).trans (((le_max_right _ _).trans (hb i)).trans (le_abs_self b))⟩⟩

theorem abs_cutoff_mul_le {r b : ℝ} (hr : |r| ≤ b) (z : ℂ) : |θ z * r| ≤ b := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg r) (h.abs_cutoff_le z)).trans hr

theorem mem_of_ne_zero {i : Fin d} {z : ℂ} (hz : z.re ∉ Icc 0 1) (hl : l i z.re ≠ 0) : z ∈ W i :=
  h.tsupport_subset i <| subset_tsupport _ <| by
    rw [Function.mem_support, stripWeight, (h.cutoff_eq z hz).1, one_mul]
    exact hl

end IsStripWeight

/-- **The operator for functions with weights.** -/
theorem IsNearWide.norm_sub_le_of_weight (h : IsNearWide S m c K₁ W A C) {α β : ℝ}
    (hk : IsStripWeight W α β θ l) (ha : IsStripTest α β a) (z : ℂ) (i : Fin d) :
    ‖(planeOperator (fun _ => (-I) • .id ℝ _) A C (cutComponents (stripWeight θ l) a) z -
        cutComponents (stripWeight θ l) (wideOperator S m c a) z -
        (fderiv ℝ θ z I • cutComponents (fun i z => l i z.re) a z -
          I • fderiv ℝ θ z 1 • cutComponents (fun i z => l i z.re) a z)) i‖ ≤
      |θ z * deriv (l i) z.re| * ‖a z i‖ + {z : ℂ | z.re ∉ Icc 0 1}.indicator (fun z =>
        |stripWeight θ l i z| * (‖fderiv ℝ a z I i‖ / 8 + K₁ * ‖a z i‖)) z := by
  have haW := hk.cutComponents_mem ha
  have h1 (v : ℂ) := fderiv_cutComponents (hk.contDiff_cutoff.differentiable (by simp))
    (fun i => (hk.contDiff i).differentiable (by simp)) (ha.contDiff.differentiable (by simp)) z v i
  have e1 : (planeOperator (fun _ => (-I) • .id ℝ _) A C (cutComponents (stripWeight θ l) a) z -
        cutComponents (stripWeight θ l) (wideOperator S m c a) z -
        (fderiv ℝ θ z I • cutComponents (fun i z => l i z.re) a z -
          I • fderiv ℝ θ z 1 • cutComponents (fun i z => l i z.re) a z)) i =
      -I * fderiv ℝ (cutComponents (stripWeight θ l) a) z 1 i +
        A z (fderiv ℝ (cutComponents (stripWeight θ l) a) z I) i +
        C z (cutComponents (stripWeight θ l) a z) i -
        stripWeight θ l i z * (fderiv ℝ a z I i - I * fderiv ℝ a z 1 i +
          wideField S m c z (a z) i) -
        (fderiv ℝ θ z I * (l i z.re * a z i) - I * (fderiv ℝ θ z 1 * (l i z.re * a z i))) := rfl
  by_cases hz : z.re ∈ Icc 0 1
  · -- over the pages
    have h2 : cutComponents (stripWeight θ l) a z = stripWeight θ l i z • a z := by
      ext j
      change stripWeight θ l j z • a z j = stripWeight θ l i z • a z j
      rw [stripWeight, hk.eq_of_mem _ hz j i, stripWeight]
    have h3 : stripWeight θ l i z = θ z * l i z.re := rfl
    rw [indicator_of_notMem (by simpa using hz), add_zero, e1, (h.page hz).1, (h.page hz).2, h2,
      map_smul]
    have h4 : (ContinuousLinearMap.id ℝ _ (fderiv ℝ (cutComponents (stripWeight θ l) a) z I)) i =
      fderiv ℝ (cutComponents (stripWeight θ l) a) z I i := rfl
    rw [h4, h1, h1, one_re, I_re, PiLp.smul_apply, h3]
    refine le_of_eq (Eq.trans (congrArg norm (a₂ := -I * ((θ z * deriv (l i) z.re : ℝ) * a z i)) ?_)
      ?_)
    · simp only [real_smul]
      push_cast
      ring
    · rw [norm_mul, norm_neg, norm_I, one_mul, norm_mul, norm_real, Real.norm_eq_abs]
  · -- behind the edges
    obtain ⟨h2, h3⟩ := hk.cutoff_eq z hz
    have h4 : stripWeight θ l i z = l i z.re := by rw [stripWeight, h2, one_mul]
    have h5 (v : ℂ) : fderiv ℝ (cutComponents (stripWeight θ l) a) z v i =
        (deriv (l i) z.re * v.re) • a z i + l i z.re • fderiv ℝ a z v i := by
      rw [h1, h2, h3, h4]
      simp
    rw [indicator_of_mem (by exact hz), h2, one_mul]
    by_cases hzW : z ∈ W i
    · obtain ⟨h6, -⟩ := h.norm_sub_le hzW hz (fderiv ℝ (cutComponents (stripWeight θ l) a) z I)
      obtain ⟨-, h7⟩ := h.norm_sub_le hzW hz (cutComponents (stripWeight θ l) a z)
      have h8 : cutComponents (stripWeight θ l) a z i = l i z.re • a z i := by
        rw [← h4]
        rfl
      rw [h5, I_re, mul_zero, zero_smul, zero_add] at h6
      rw [wideField_apply_eq hz h8, h8] at h7
      rw [e1, h5, one_re, mul_one, h3, h4]
      generalize A z (fderiv ℝ (cutComponents (stripWeight θ l) a) z I) i = X at *
      generalize C z (cutComponents (stripWeight θ l) a z) i = Y at *
      refine le_trans (le_of_eq (congrArg norm (a₂ := -I * ((deriv (l i) z.re : ℝ) * a z i) +
        ((X - l i z.re • fderiv ℝ a z I i) + (Y - l i z.re • wideField S m c z (a z) i))) ?_))
        ((norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans
          ((add_le_add h6 h7).trans_eq ?_))))
      · simp only [real_smul, zero_apply]
        push_cast
        ring
      · rw [norm_mul, norm_neg, norm_I, one_mul, norm_mul, norm_real, Real.norm_eq_abs]
      · rw [norm_smul, norm_smul, Real.norm_eq_abs]
        ring
    · have h6 : l i z.re = 0 := by_contra fun h6 => hzW (hk.mem_of_ne_zero hz h6)
      have h7 := image_eq_zero_of_notMem_tsupport fun h7 =>
        hzW ((h.mem_componentTests _ haW i).tsupport_subset h7)
      rw [h4, h6, abs_zero, zero_mul, add_zero]
      refine le_of_eq_of_le (norm_eq_zero.2 ?_) (by positivity)
      have h8 : cutComponents (stripWeight θ l) (wideOperator S m c a) z i = 0 := by
        change stripWeight θ l i z • _ = _
        rw [h4, h6, zero_smul]
      rw [h3, PiLp.sub_apply, PiLp.sub_apply, h7, h8]
      simp

/-- Products of components. -/
private theorem sum_norm_mul_norm_le (x y : EuclideanSpace ℂ (Fin d)) :
    ∑ i, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem integrable_inner {f g : ℂ → EuclideanSpace ℂ (Fin d)} (hf : MemLp f 2)
    (hg : MemLp g 2) : Integrable fun z => ⟪f z, g z⟫ :=
  (L2.integrable_inner (𝕜 := ℝ) hf.toLp hg.toLp).congr (by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
    rw [h1, h2])

/-- Integrals of products with weights. -/
private theorem abs_integral_sub_le_of_norm_le {τ : Type*} [Fintype τ] {k : Fin d → ℂ → ℝ}
    {p q : τ → Fin d → ℂ → ℝ} {K₁ : ℝ} {v a a' a'' X D Y : ℂ → EuclideanSpace ℂ (Fin d)}
    (hv : MemLp v 2) (hX : MemLp X 2) (hD : MemLp (cutComponents k D) 2) (hY : MemLp Y 2)
    (hkv : MemLp (cutComponents k v) 2) (hpv : ∀ j, MemLp (cutComponents (p j) v) 2)
    (hqa : ∀ j, MemLp (cutComponents (q j) a) 2) (ha' : MemLp a' 2) (ha'' : MemLp a'' 2)
    (hK₁ : 0 ≤ K₁) (h : ∀ z i, ‖(X z - cutComponents k D z - Y z) i‖ ≤
      (∑ j, |p j i z * q j i z|) * ‖a z i‖ + |k i z| * (‖a' z i‖ / 8 + K₁ * ‖a'' z i‖)) :
    |(∫ z, ⟪v z, X z⟫) - (∫ z, ⟪cutComponents k v z, D z⟫) - ∫ z, ⟪v z, Y z⟫| ≤
      ∑ j, planeMean (cutComponents (p j) v) * planeMean (cutComponents (q j) a) +
      planeMean (cutComponents k v) * (planeMean a' / 8 + K₁ * planeMean a'') := by
  have hi {f g : ℂ → EuclideanSpace ℂ (Fin d)} (hf : MemLp f 2) (hg : MemLp g 2) :
      Integrable fun z => ‖f z‖ * ‖g z‖ := hf.norm.integrable_mul hg.norm
  have h1 : (∫ z, ⟪v z, X z⟫) - (∫ z, ⟪cutComponents k v z, D z⟫) - ∫ z, ⟪v z, Y z⟫ =
      ∫ z, ⟪v z, X z - cutComponents k D z - Y z⟫ := by
    have h1 := integral_sub ((integrable_inner hv hX).sub (integrable_inner hv hD))
      (integrable_inner hv hY)
    simp only [Pi.sub_apply] at h1
    simp only [inner_cutComponents, inner_sub_right]
    rw [h1, integral_sub (integrable_inner hv hX) (integrable_inner hv hD)]
  have hi1 : Integrable fun z => ∑ j, ‖cutComponents (p j) v z‖ * ‖cutComponents (q j) a z‖ :=
    integrable_finsetSum _ fun j _ => hi (hpv j) (hqa j)
  have hi2 : Integrable fun z => ‖cutComponents k v z‖ * ‖a' z‖ / 8 +
      K₁ * (‖cutComponents k v z‖ * ‖a'' z‖) :=
    ((hi hkv ha').div_const _).add ((hi hkv ha'').const_mul _)
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi1.add hi2) (.of_forall fun z => ?_)).trans ?_
  · have h3 : ‖⟪v z, X z - cutComponents k D z - Y z⟫‖ ≤
        ∑ i, ‖v z i‖ * ‖(X z - cutComponents k D z - Y z) i‖ := by
      rw [PiLp.inner_apply]
      exact norm_sum_le_of_le _ fun i _ => norm_inner_le_norm _ _
    refine h3.trans ((Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h z i)
      (norm_nonneg _)).trans ?_)
    have h4 (k : Fin d → ℂ → ℝ) (f : ℂ → EuclideanSpace ℂ (Fin d)) (i : Fin d) :
        ‖cutComponents k f z i‖ = |k i z| * ‖f z i‖ := by
      rw [cutComponents, norm_smul, Real.norm_eq_abs]
    have h5 (j : τ) := sum_norm_mul_norm_le (cutComponents (p j) v z) (cutComponents (q j) a z)
    have h7 := sum_norm_mul_norm_le (cutComponents k v z) (a' z)
    have h8 := sum_norm_mul_norm_le (cutComponents k v z) (a'' z)
    simp only [h4] at h5 h7 h8
    have h10 := mul_le_mul_of_nonneg_left h8 hK₁
    refine (le_of_eq ?_).trans (add_le_add (Finset.sum_le_sum fun j _ => h5 j) (add_le_add
      (div_le_div_of_nonneg_right h7 (by norm_num : (0 : ℝ) ≤ 8)) h10))
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_comm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (by ring)
    rw [abs_mul]
    ring
  · refine (integral_add hi1 hi2).trans_le (add_le_add ?_ ?_)
    · rw [integral_finsetSum _ fun j _ => hi (hpv j) (hqa j)]
      exact Finset.sum_le_sum fun j _ => integral_norm_mul_norm_le (hpv j) (hqa j)
    · rw [integral_add ((hi hkv ha').div_const _) ((hi hkv ha'').const_mul _), integral_div,
        integral_const_mul, mul_add, ← mul_div_assoc, mul_left_comm _ K₁]
      exact add_le_add (div_le_div_of_nonneg_right (integral_norm_mul_norm_le hkv ha')
        (by norm_num)) (mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le hkv ha'') hK₁)

/-- **The product formula with weights.** -/
theorem IsNearWide.abs_integral_sub_le (h : IsNearWide S m c K₁ W A C) (hK₁ : 0 ≤ K₁) {α β : ℝ}
    (hk : IsStripWeight W α β θ l) (ha : IsStripTest α β a) {τ : Type*} [Fintype τ] {b : ℝ}
    {p q : τ → Fin d → ℂ → ℝ} (hp : ∀ j i, Measurable (p j i)) (hq : ∀ j i, Measurable (q j i))
    (hpb : ∀ j i z, |p j i z| ≤ b) (hqb : ∀ j i z, |q j i z| ≤ b)
    (hpq : ∀ i z, |θ z * deriv (l i) z.re| ≤ ∑ j, |p j i z * q j i z|)
    {v : ℂ → EuclideanSpace ℂ (Fin d)} (hv : MemLp v 2) :
    |(∫ z, ⟪v z, planeOperator (fun _ => (-I) • .id ℝ _) A C
          (cutComponents (stripWeight θ l) a) z⟫) -
        (∫ z, ⟪cutComponents (stripWeight θ l) v z, wideOperator S m c a z⟫) -
        ∫ z, ⟪v z, fderiv ℝ θ z I • cutComponents (fun i z => l i z.re) a z -
          I • fderiv ℝ θ z 1 • cutComponents (fun i z => l i z.re) a z⟫| ≤
      ∑ j, planeMean (cutComponents (p j) v) * planeMean (cutComponents (q j) a) +
      planeMean (cutComponents (stripWeight θ l) v) *
        (planeMean ({z : ℂ | z.re ∈ Icc α β \ Icc 0 1}.indicator fun z => fderiv ℝ a z I) / 8 +
          K₁ * planeMean ({z : ℂ | z.re ∈ Icc α β \ Icc 0 1}.indicator a)) := by
  have haW := hk.cutComponents_mem ha
  have hθ := hk.contDiff_cutoff
  obtain ⟨b', hb', hlb⟩ := hk.exists_abs_le
  obtain ⟨k, hk'⟩ : ∃ k, k = stripWeight θ l := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Set ℂ, E = {z : ℂ | z.re ∈ Icc α β \ Icc 0 1} := ⟨_, rfl⟩
  have hEm : MeasurableSet E :=
    hE ▸ (measurableSet_Icc.diff measurableSet_Icc).preimage measurable_re
  have hkm (i : Fin d) : Measurable (k i) := hk' ▸
    (hθ.continuous.mul ((hk.contDiff i).continuous.comp continuous_re)).measurable
  have hkb (i : Fin d) (z : ℂ) : |k i z| ≤ b' := hk' ▸ hk.abs_cutoff_mul_le (hlb i _).1 z
  have hac := ha.contDiff.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
    ha.hasCompactSupport
  have hdc : MemLp (fun z => fderiv ℝ a z I) 2 :=
    Continuous.memLp_of_hasCompactSupport ((ha.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const) (.comp_left (g := fun L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin d) => L I)
        (ha.hasCompactSupport.fderiv ℝ) rfl)
  have hkv := memLp_cutComponents hkm hb' hkb hv
  have hpv (j : τ) := memLp_cutComponents (hp j) (abs_nonneg b)
    (fun i z => (hpb j i z).trans (le_abs_self b)) hv
  have hqa (j : τ) := memLp_cutComponents (hq j) (abs_nonneg b)
    (fun i z => (hqb j i z).trans (le_abs_self b)) hac
  have hD : MemLp (wideOperator S m c a) 2 :=
    (ha.memLp_value S m c 1).ae_eq (.of_forall fun z => by simp only [one_smul, wideOperator])
  have hT := memLp_of_mem_componentTests (h.mem_componentTests _ haW)
  have hQ : MemLp (fun z => fderiv ℝ θ z I • cutComponents (fun i z => l i z.re) a z -
      I • fderiv ℝ θ z 1 • cutComponents (fun i z => l i z.re) a z) 2 := by
    have h1 : Continuous (cutComponents (fun i z => l i z.re) a) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ((hk.contDiff i).continuous.comp
        continuous_re).smul ((PiLp.continuous_apply 2 _ i).comp ha.contDiff.continuous))
    have h2 (v : ℂ) : Continuous fun z => fderiv ℝ θ z v :=
      (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact Continuous.memLp_of_hasCompactSupport (((h2 I).smul h1).sub
      (((h2 1).smul h1).const_smul I)) (hk.hasCompactSupport.mono fun z hz h0 => hz (by simp [h0]))
  have hdE : MemLp (E.indicator fun z => fderiv ℝ a z I) 2 := hdc.indicator hEm
  have haE : MemLp (E.indicator a) 2 := hac.indicator hEm
  have hT' (z : ℂ) := h.norm_sub_le_of_weight hk ha z
  rw [← hk', ← hE]
  rw [← hk'] at hT hT'
  refine abs_integral_sub_le_of_norm_le hv hT (memLp_cutComponents hkm hb' hkb hD) hQ hkv hpv hqa
    hdE haE hK₁ fun z i => (hT' z i).trans (add_le_add (mul_le_mul_of_nonneg_right (hpq i z)
      (norm_nonneg _)) ?_)
  have h0 : 0 ≤ |k i z| * (‖E.indicator (fun z => fderiv ℝ a z I) z i‖ / 8 +
      K₁ * ‖E.indicator a z i‖) := by positivity
  by_cases hz : z.re ∈ Icc 0 1
  · rwa [indicator_of_notMem (by simpa using hz)]
  rw [indicator_of_mem (by exact hz)]
  rcases eq_or_ne (k i z) 0 with h1 | h1
  · rw [h1, abs_zero, zero_mul, zero_mul]
  · have h2 : z ∈ E := hE ▸ ⟨hk.mem_Icc i _ (right_ne_zero_of_mul (hk' ▸ h1)), hz⟩
    rw [indicator_of_mem h2, indicator_of_mem h2]

/-- Functions with a weight are bounded together with their values. -/
theorem IsNearWide.exists_planeMean_le (h : IsNearWide S m c K₁ W A C) (hK₁ : 0 ≤ K₁) {α β : ℝ}
    (hk : IsStripWeight W α β θ l) : ∃ C₀, 0 ≤ C₀ ∧
      ∀ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a →
        let N (f : ℂ → EuclideanSpace ℂ (Fin d)) := planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator f)
        planeMean (cutComponents (stripWeight θ l) a) ≤ C₀ * N a ∧
        planeMean (planeOperator (fun _ => (-I) • .id ℝ _) A C
            (cutComponents (stripWeight θ l) a)) ≤
          C₀ * (N a + N (wideOperator S m c a) + N fun z => fderiv ℝ a z I) := by
  obtain ⟨b, hb0, hb⟩ := hk.exists_abs_le
  obtain ⟨b', hb'⟩ := hk.hasCompactSupport.exists_bound_of_continuous
    (hk.contDiff_cutoff.continuous_fderiv (by simp))
  have hb'0 : 0 ≤ b' := (norm_nonneg _).trans (hb' 0)
  obtain ⟨B, hB⟩ : ∃ B, B = b * (1 + K₁ + 2 * b') + b := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ by positivity
  refine ⟨d * B + b, by positivity, fun a ha => ?_⟩
  have haW := hk.cutComponents_mem ha
  intro N
  have hN (f : ℂ → EuclideanSpace ℂ (Fin d)) : 0 ≤ N f := planeMean_nonneg _
  have hS : MeasurableSet {z : ℂ | z.re ∈ Icc α β} := measurableSet_Icc.preimage measurable_re
  have hac := ha.contDiff.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
    ha.hasCompactSupport
  have hdc : MemLp (fun z => fderiv ℝ a z I) 2 :=
    Continuous.memLp_of_hasCompactSupport ((ha.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const) (.comp_left (g := fun L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin d) => L I)
        (ha.hasCompactSupport.fderiv ℝ) rfl)
  have hD : MemLp (wideOperator S m c a) 2 :=
    (ha.memLp_value S m c 1).ae_eq (.of_forall fun z => by simp only [one_smul, wideOperator])
  constructor
  · refine (planeMean_mono (g := b • {z : ℂ | z.re ∈ Icc α β}.indicator a)
      ((hac.indicator hS).const_smul _) fun z => ?_).trans ?_
    · by_cases hz : z.re ∈ Icc α β
      · rw [Pi.smul_apply, indicator_of_mem (by exact hz), norm_smul, Real.norm_of_nonneg hb0]
        exact norm_cutComponents_le hb0 fun i => hk.abs_cutoff_mul_le (hb i _).1 z
      · have h1 : cutComponents (stripWeight θ l) a z = 0 := PiLp.ext fun i => by
          have h2 : l i z.re = 0 := by_contra fun h2 => hz (hk.mem_Icc i _ h2)
          change stripWeight θ l i z • a z i = 0
          rw [stripWeight, h2, mul_zero, zero_smul]
        rw [h1, norm_zero]
        exact norm_nonneg _
    · rw [planeMean_smul, abs_of_nonneg hb0]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (hN a)
  · obtain ⟨T, hT⟩ : ∃ T, T = planeOperator (fun _ => (-I) • .id ℝ _) A C
        (cutComponents (stripWeight θ l) a) := ⟨_, rfl⟩
    have h1 (z : ℂ) (i : Fin d) : ‖T z i‖ ≤
        B * (‖a z‖ + ‖wideOperator S m c a z‖ + ‖fderiv ℝ a z I‖) := by
      have h2 := h.norm_sub_le_of_weight hk ha z i
      rw [← hT] at h2
      have hk' : |stripWeight θ l i z| ≤ b := hk.abs_cutoff_mul_le (hb i _).1 z
      have h3 := hk.abs_cutoff_mul_le (hb i z.re).2 z
      have h4 : {z : ℂ | z.re ∉ Icc 0 1}.indicator (fun z =>
          |stripWeight θ l i z| * (‖fderiv ℝ a z I i‖ / 8 + K₁ * ‖a z i‖)) z ≤
            b * (‖fderiv ℝ a z I‖ + K₁ * ‖a z‖) := by
        refine (indicator_le_self' (fun _ _ => by positivity) z).trans
          (mul_le_mul hk' (add_le_add ?_ (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hK₁))
            (by positivity) hb0)
        exact (div_le_self (norm_nonneg _) (by norm_num)).trans (PiLp.norm_apply_le _ _)
      have h5 : ‖cutComponents (stripWeight θ l) (wideOperator S m c a) z i‖ ≤
          b * ‖wideOperator S m c a z‖ := by
        rw [cutComponents, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hk' (PiLp.norm_apply_le _ _) (norm_nonneg _) hb0
      have h6 (v : ℂ) (hv : ‖v‖ = 1) :
          ‖(fderiv ℝ θ z v • cutComponents (fun i z => l i z.re) a z) i‖ ≤ b' * (b * ‖a z‖) := by
        rw [PiLp.smul_apply, norm_smul, cutComponents, norm_smul, Real.norm_eq_abs (l i z.re)]
        refine mul_le_mul ?_ (mul_le_mul (hb i _).1 (PiLp.norm_apply_le _ _) (norm_nonneg _) hb0)
          (by positivity) hb'0
        exact ((fderiv ℝ θ z).le_opNorm v).trans (by rw [hv, mul_one]; exact hb' z)
      have h7 := h6 I norm_I
      have h8 := h6 1 norm_one
      have h9 : T z i = (T z - cutComponents (stripWeight θ l) (wideOperator S m c a) z -
          (fderiv ℝ θ z I • cutComponents (fun i z => l i z.re) a z -
            I • fderiv ℝ θ z 1 • cutComponents (fun i z => l i z.re) a z)) i +
          cutComponents (stripWeight θ l) (wideOperator S m c a) z i +
          ((fderiv ℝ θ z I • cutComponents (fun i z => l i z.re) a z) i -
            I * (fderiv ℝ θ z 1 • cutComponents (fun i z => l i z.re) a z) i) := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h9]
      refine (norm_add₃_le).trans ?_
      have h10 := _root_.norm_sub_le ((fderiv ℝ θ z I • cutComponents (fun i z => l i z.re) a z) i)
        (I * (fderiv ℝ θ z 1 • cutComponents (fun i z => l i z.re) a z) i)
      rw [norm_mul, norm_I, one_mul] at h10
      have h11 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (a z i))
      have h12 := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (a z) i) hb0
      have h13 : 0 ≤ b * (1 + K₁ + 2 * b') * ‖wideOperator S m c a z‖ := by positivity
      have h14 : 0 ≤ b * (1 + K₁ + 2 * b') * ‖fderiv ℝ a z I‖ := by positivity
      have h15 : 0 ≤ b * ‖a z‖ := by positivity
      rw [hB]
      linarith
    have h2 (z : ℂ) : ‖T z‖ ≤ d * B * (‖a z‖ + ‖wideOperator S m c a z‖ + ‖fderiv ℝ a z I‖) := by
      have h3 : ‖T z‖ ≤ ∑ i : Fin d, ‖T z i‖ := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun i _ => norm_nonneg _)]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
      refine h3.trans ((Finset.sum_le_sum fun i _ => h1 z i).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have h3 (z : ℂ) (hz : z.re ∉ Icc α β) : T z = 0 := by
      have h4 : cutComponents (stripWeight θ l) a =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_Icc.preimage continuous_re).isOpen_compl.mem_nhds hz] with x hx
        refine PiLp.ext fun i => ?_
        have h2 : l i x.re = 0 := by_contra fun h2 => hx (hk.mem_Icc i _ h2)
        change stripWeight θ l i x • a x i = 0
        rw [stripWeight, h2, mul_zero, zero_smul]
      rw [hT, planeOperator, h4.fderiv_eq, h4.eq_of_nhds, fderiv_fun_const]
      simp
    let J : Set ℂ := {z : ℂ | z.re ∈ Icc α β}
    have h4 := (hac.indicator hS).norm
    have h5 := (hD.indicator hS).norm
    have h6 := (hdc.indicator hS).norm
    rw [← hT]
    refine (planeMean_mono (g := (d * B) • ((fun z => ‖J.indicator a z‖) +
      (fun z => ‖J.indicator (wideOperator S m c a) z‖) +
      fun z => ‖J.indicator (fun z => fderiv ℝ a z I) z‖)) (((h4.add h5).add h6).const_smul _)
        fun z => ?_).trans ?_
    · by_cases hz : z ∈ J
      · simp only [Pi.smul_apply, Pi.add_apply, indicator_of_mem hz]
        refine (h2 z).trans ((le_abs_self _).trans_eq ?_)
        rfl
      · rw [h3 z hz, norm_zero]
        exact norm_nonneg _
    · rw [planeMean_smul, abs_of_nonneg (by positivity)]
      have h7 (f : ℂ → EuclideanSpace ℂ (Fin d)) :
          planeMean (fun z => ‖J.indicator f z‖) = N f := by
        simp only [planeMean, norm_norm, N, J]
      have h8 := (planeMean_add_le (h4.add h5) h6).trans
        (add_le_add_left (planeMean_add_le h4 h5) _)
      rw [h7, h7, h7] at h8
      refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb0) ?_)
      have := hN a
      have := hN (wideOperator S m c a)
      have := hN fun z => fderiv ℝ a z I
      linarith

end FloerAnalysis
