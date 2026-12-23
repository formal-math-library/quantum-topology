/-
The Maslov index of a disc from the winding of a transverse field read along it.
-/
import Canon.Lemmas.FloerAnalysis.IND.Field
import Canon.Lemmas.HeegaardFloer.ClassMaslov

/-!
# The Maslov index and a transverse field

Let `q : S^d → X` be a quotient map of the symmetric product kind, `a` and `b` two families of
curves on the surface `S` and `V` a continuous field on `S` with values nowhere tangent to a
curve along it.  Along a disc with a trivialisation `Ψ` the square of
`det Ψ · det dq_P · ∏ V (P k)` is a function of the point of the disc alone.  On either
arc it differs from the square of the determinant of the velocities by the factors `(τ / V) ^ 2`,
whose arguments are twice the angles from `V` to the curves and never make a turn.  So the Maslov
index is the winding of this function plus a count, at the two ends, of the crossings at which
the angle from `V` to the second curve is the smaller one.

## Main results

* `FloerAnalysis.Index.fieldSq_eq`: the function is read off from any tuple over the point.
* `FloerAnalysis.Index.maslovIndex_eq_winding_add`: the index is its winding plus the count.
-/

noncomputable section

namespace FloerAnalysis

namespace Index

open Set Filter Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.ClassMaslov
  HeegaardFloer.CurveFamily HeegaardFloer.TrivializationFamily TransverseField
open scoped Manifold ContDiff Topology Real ComplexConjugate

/-! ### Angles between lines -/

/-- The upper representative of a line has a positive argument below `π`. -/
theorem lineAngle_mem_Ioo {a b : ℂ} (h : (b / a).im ≠ 0) : lineAngle a b ∈ Ioo 0 π := by
  rw [lineAngle]
  split_ifs with hp
  · refine ⟨?_, arg_lt_pi_iff.2 (Or.inr hp.ne')⟩
    rcases (arg_nonneg_iff.2 hp.le).eq_or_lt with h0 | h0
    · exact absurd ((arg_eq_zero_iff.1 h0.symm).2) hp.ne'
    · exact h0
  · have hn : 0 < (-(b / a)).im := by
      rw [neg_im, neg_pos]
      exact lt_of_le_of_ne (not_lt.1 hp) h
    refine ⟨?_, arg_lt_pi_iff.2 (Or.inr hn.ne')⟩
    rcases (arg_nonneg_iff.2 hn.le).eq_or_lt with h0 | h0
    · exact absurd ((arg_eq_zero_iff.1 h0.symm).2) hn.ne'
    · exact h0

/-- The angle of a line is unchanged by a common complex factor. -/
theorem lineAngle_mul_left {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    lineAngle (c * a) (c * b) = lineAngle a b := by
  rw [lineAngle, lineAngle, mul_div_mul_left _ _ hc]

/-- The angle between two lines depends continuously on their ratio while they differ. -/
theorem continuousAt_lineAngle {Y : Type*} [TopologicalSpace Y] {f g : Y → ℂ} {y : Y}
    (hf : ContinuousAt f y) (hg : ContinuousAt g y) (h : (g y / f y).im ≠ 0) :
    ContinuousAt (fun t => lineAngle (f t) (g t)) y := by
  have hf0 : f y ≠ 0 := fun e => h (by simp [e])
  have hr : ContinuousAt (fun t => g t / f t) y := hg.div hf hf0
  have hi : ContinuousAt (fun t => (g t / f t).im) y := continuous_im.continuousAt.comp hr
  rcases h.lt_or_gt with hn | hp
  · have hs : -(g y / f y) ∈ slitPlane :=
      mem_slitPlane_iff.2 (Or.inr (by simpa using h))
    refine (((continuousAt_arg hs).comp (f := fun t => -(g t / f t)) hr.neg)).congr ?_
    filter_upwards [hi.eventually (Iio_mem_nhds hn)] with t ht
    simp only [Function.comp_apply, lineAngle, if_neg (not_lt.2 (le_of_lt ht))]
  · refine ((continuousAt_arg (mem_slitPlane_iff.2 (Or.inr h))).comp
      (f := fun t => g t / f t) hr).congr ?_
    filter_upwards [hi.eventually (Ioi_mem_nhds hp)] with t ht
    simp only [Function.comp_apply, lineAngle, if_pos ht]

/-- The imaginary part of `conj v * w`, in terms of the ratio. -/
theorem im_conj_mul (v w : ℂ) (hv : v ≠ 0) :
    (conj v * w).im = normSq v * (w / v).im := by
  rw [div_im]
  have : normSq v ≠ 0 := (normSq_pos.2 hv).ne'
  simp only [mul_im, conj_re, conj_im]
  field_simp
  ring

/-- Around three lines `v`, `a`, `b`, pairwise different, the angle from `v` to `a` and on to `b`
exceeds that from `v` to `b` by a half turn exactly when the product of the three orientations
is negative, and by nothing otherwise. -/
theorem lineAngle_add_lineAngle_sub {v a b : ℂ} (hva : (a / v).im ≠ 0) (hvb : (b / v).im ≠ 0)
    (hab : (b / a).im ≠ 0) :
    lineAngle v a + lineAngle a b - lineAngle v b =
      if (conj a * b).im * (conj v * a).im * (conj v * b).im < 0 then π else 0 := by
  have hv : v ≠ 0 := fun e => hva (by simp [e])
  have ha : a ≠ 0 := fun e => hva (by simp [e])
  have hb : b ≠ 0 := fun e => hvb (by simp [e])
  set α := lineAngle v a with hα
  set β := lineAngle v b with hβ
  set θ := lineAngle a b with hθ
  have hα' := lineAngle_mem_Ioo hva
  have hβ' := lineAngle_mem_Ioo hvb
  have hθ' := lineAngle_mem_Ioo hab
  rw [← hα] at hα'
  rw [← hβ] at hβ'
  rw [← hθ] at hθ'
  -- the sum is a multiple of a half turn
  obtain ⟨n, hn⟩ : ∃ n : ℤ, α + θ - β = n * π := by
    have h1 : Complex.exp ((2 * (α + θ - β) : ℝ) * I) = 1 := by
      rw [show ((2 * (α + θ - β) : ℝ) : ℂ) * I = ((2 * α : ℝ) : ℂ) * I + ((2 * θ : ℝ) : ℂ) * I -
        ((2 * β : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_sub, Complex.exp_add, hα, hθ, hβ,
        exp_two_mul_lineAngle hv ha, exp_two_mul_lineAngle ha hb, exp_two_mul_lineAngle hv hb,
        ← turn_mul, show a / v * (b / a) = b / v by field_simp,
        div_self (norm_ne_zero_iff.1 (by rw [norm_turn (div_ne_zero hb hv)]; exact one_ne_zero))]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp at h2
    linarith
  have hn01 : n = 0 ∨ n = 1 := by
    have h1 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos, hα'.1, hθ'.1, hβ'.2]
    have h2 : (n : ℝ) < 2 := by nlinarith [Real.pi_pos, hα'.2, hθ'.2, hβ'.1]
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 2 := by exact_mod_cast h2
    omega
  -- the upper representatives
  obtain ⟨εa, wa, hwa, hwa0, hαw⟩ : ∃ (ε : ℝ) (w : ℂ), w = ε * (a / v) ∧ 0 < w.im ∧
      α = arg w ∧ True := by
    by_cases h : 0 < (a / v).im
    · exact ⟨1, a / v, by simp, h, by rw [hα, lineAngle, if_pos h], trivial⟩
    · exact ⟨-1, -(a / v), by simp, by
        rw [neg_im, neg_pos]; exact lt_of_le_of_ne (not_lt.1 h) hva,
        by rw [hα, lineAngle, if_neg h], trivial⟩
  obtain ⟨εb, wb, hwb, hwb0, hβw⟩ : ∃ (ε : ℝ) (w : ℂ), w = ε * (b / v) ∧ 0 < w.im ∧
      β = arg w ∧ True := by
    by_cases h : 0 < (b / v).im
    · exact ⟨1, b / v, by simp, h, by rw [hβ, lineAngle, if_pos h], trivial⟩
    · exact ⟨-1, -(b / v), by simp, by
        rw [neg_im, neg_pos]; exact lt_of_le_of_ne (not_lt.1 h) hvb,
        by rw [hβ, lineAngle, if_neg h], trivial⟩
  -- the sign of the difference of the angles
  have hsin : ‖wa‖ * ‖wb‖ * Real.sin (β - α) = (conj wa * wb).im := by
    rw [Real.sin_sub, hβw.1, hαw.1, mul_im, conj_re, conj_im, ← norm_mul_sin_arg wa,
      ← norm_mul_sin_arg wb, ← norm_mul_cos_arg wa, ← norm_mul_cos_arg wb]
    ring
  have hnv : 0 < normSq v := normSq_pos.2 hv
  have hvaim := im_conj_mul v a hv
  have hvbim := im_conj_mul v b hv
  have hwaim : wa.im = εa * (a / v).im := by rw [hwa]; simp
  have hwbim : wb.im = εb * (b / v).im := by rw [hwb]; simp
  have hprod : (conj wa * wb).im = εa * εb * (conj a * b).im / normSq v := by
    have : conj wa * wb = ((εa * εb / normSq v : ℝ) : ℂ) * (conj a * b) := by
      rw [hwa, hwb, map_mul, conj_ofReal, map_div₀]
      push_cast
      rw [normSq_eq_conj_mul_self]
      field_simp
    rw [this, im_ofReal_mul]
    ring
  have hab' : (conj a * b).im ≠ 0 := by
    rw [im_conj_mul a b ha]
    exact mul_ne_zero (normSq_pos.2 ha).ne' hab
  have hw0 : 0 < ‖wa‖ * ‖wb‖ := mul_pos (norm_pos_iff.2 fun e => by simp [e] at hwa0)
    (norm_pos_iff.2 fun e => by simp [e] at hwb0)
  have hεa : 0 < εa * (conj v * a).im := by
    rw [hvaim, mul_left_comm, ← hwaim]; exact mul_pos hnv hwa0
  have hεb : 0 < εb * (conj v * b).im := by
    rw [hvbim, mul_left_comm, ← hwbim]; exact mul_pos hnv hwb0
  rw [hn]
  rcases hn01 with rfl | rfl
  · have hlt : α < β := by
      push_cast at hn
      linarith [hθ'.1]
    have hpos : 0 < (conj wa * wb).im := by
      rw [← hsin]
      exact mul_pos hw0 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα'.1, hβ'.2]))
    rw [hprod, div_pos_iff_of_pos_right hnv] at hpos
    rw [if_neg, Int.cast_zero, zero_mul]
    intro hneg
    nlinarith [mul_pos (mul_pos hεa hεb) hpos,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (εa * εb)) hneg.le]
  · have hlt : β < α := by
      push_cast at hn
      linarith [hθ'.2]
    have hneg : (conj wa * wb).im < 0 := by
      rw [← hsin]
      refine mul_neg_of_pos_of_neg hw0 ?_
      rw [← neg_sub α β, Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα'.2, hβ'.1])
    rw [hprod, div_neg_iff] at hneg
    replace hneg : εa * εb * (conj a * b).im < 0 := by
      rcases hneg with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · exact h
    rw [if_pos, Int.cast_one, one_mul]
    by_contra hge
    nlinarith [mul_neg_of_pos_of_neg (mul_pos hεa hεb) hneg,
      mul_nonneg (sq_nonneg (εa * εb)) (not_lt.1 hge)]

/-! ### The field along a disc -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The square of `det A · det dq_P · ∏ V (P k)`. -/
def tupleFieldSq (q : (Fin d → S) → X) (V : S → ℂ) (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (P : Fin d → S) : ℂ :=
  (A.det * ((quotientDeriv q P).det * ∏ k, V (P k))) ^ 2

/-- The square of `det Ψ · det dq · ∏ V` as a function of the point of the quotient. -/
def fieldSq [Nonempty S] (q : (Fin d → S) → X) (V : S → ℂ)
    (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (u : C(closedBall (0 : ℂ) 1, X)) (z : ℂ) : ℂ :=
  tupleFieldSq q V (Ψ z) (Function.invFun q (diskExtension u z))

variable [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [Nonempty S]
  {q : (Fin d → S) → X} (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
    𝓘(ℂ, Fin d → ℂ) 1 q)
  (hqm : Topology.IsQuotientMap q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)

include hq hfib in
omit [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [Nonempty S] in
/-- The square does not depend on the order of the entries. -/
theorem tupleFieldSq_comp_perm (V : S → ℂ) (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (P : Fin d → S)
    (σ : Equiv.Perm (Fin d)) : tupleFieldSq q V A (P ∘ σ) = tupleFieldSq q V A P := by
  classical
  set L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (σ k) with hL
  have hcomp : (quotientDeriv q (P ∘ σ)).comp L = quotientDeriv q P :=
    ContinuousLinearMap.ext fun v => by
      have := quotientDeriv_comp_perm (hq.mdifferentiable one_ne_zero) hfib P σ v
      simpa [hL, Function.comp_def] using this
  have hdet : L.det ^ 2 = 1 := by
    have hm : LinearMap.toMatrix' (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = σ.permMatrix ℂ := by
      ext i j
      simp [hL, LinearMap.toMatrix'_apply, PEquiv.toMatrix_apply, Pi.single_apply, eq_comm]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', hm, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hq2 : (quotientDeriv q (P ∘ σ)).det ^ 2 = (quotientDeriv q P).det ^ 2 := by
    rw [← hcomp]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      mul_pow]
    rw [show (LinearMap.det (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) ^ 2 = 1 from hdet, mul_one]
  simp only [tupleFieldSq, Function.comp_apply, mul_pow, hq2, Equiv.prod_comp σ fun k => V (P k)]

include hq hfib hqm in
omit [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The function of the disc is given by any tuple over the point. -/
theorem fieldSq_eq (V : S → ℂ) (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (u : C(closedBall (0 : ℂ) 1, X)) {z : ℂ} {P : Fin d → S} (hP : q P = diskExtension u z) :
    fieldSq q V Ψ u z = tupleFieldSq q V (Ψ z) P := by
  obtain ⟨σ, hσ⟩ := (hfib P (Function.invFun q (diskExtension u z))).1
    (hP.trans (Function.invFun_eq (hqm.surjective _)).symm)
  rw [fieldSq, hσ, tupleFieldSq_comp_perm hq hfib]

/-! ### The count at the corners -/

open Classical in
/-- One at a crossing of the two families at which the product of the orientations of the pairs
formed by the two velocities and by the field with each of them is negative, zero elsewhere. -/
def turnTerm (a b : Fin d → Circle → S) (V : S → ℂ) (p : S) : ℤ :=
  if ∃ i s j t, a i s = p ∧ b j t = p ∧
      (conj (velocity (a i) s) * velocity (b j) t).im * (conj (V p) * velocity (a i) s).im *
        (conj (V p) * velocity (b j) t).im < 0
  then 1 else 0

/-- The angle between two lines does not change when their directions are multiplied by non-zero
real numbers. -/
theorem lineAngle_real_mul {a b : ℂ} (h : (b / a).im ≠ 0) {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    lineAngle ((r : ℂ) * a) ((r' : ℂ) * b) = lineAngle a b := by
  have hq : (r' : ℂ) * b / ((r : ℂ) * a) = ((r' / r : ℝ) : ℂ) * (b / a) := by
    push_cast
    rw [mul_div_mul_comm]
  have him : (((r' / r : ℝ) : ℂ) * (b / a)).im = r' / r * (b / a).im := im_ofReal_mul _ _
  rw [lineAngle, lineAngle, hq, him]
  rcases (div_ne_zero hr' hr).lt_or_gt with hs | hs
  · rcases h.lt_or_gt with hi | hi
    · rw [if_pos (mul_pos_of_neg_of_neg hs hi), if_neg (not_lt.2 hi.le),
        show ((r' / r : ℝ) : ℂ) * (b / a) = ((-(r' / r) : ℝ) : ℂ) * -(b / a) by push_cast; ring,
        arg_real_mul _ (neg_pos.2 hs)]
    · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos hs hi).le), if_pos hi,
        show -(((r' / r : ℝ) : ℂ) * (b / a)) = ((-(r' / r) : ℝ) : ℂ) * (b / a) by push_cast; ring,
        arg_real_mul _ (neg_pos.2 hs)]
  · rcases h.lt_or_gt with hi | hi
    · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg hs hi).le), if_neg (not_lt.2 hi.le),
        show -(((r' / r : ℝ) : ℂ) * (b / a)) = ((r' / r : ℝ) : ℂ) * -(b / a) by ring,
        arg_real_mul _ hs]
    · rw [if_pos (mul_pos hs hi), if_pos hi, arg_real_mul _ hs]

/-- A real multiple of a complex number has the same line. -/
theorem turn_real_mul {r : ℝ} (hr : r ≠ 0) (z : ℂ) : turn ((r : ℂ) * z) = turn z := by
  rw [turn_mul]
  suffices turn (r : ℂ) = 1 by rw [this, one_mul]
  rw [turn, norm_real, Real.norm_eq_abs, div_pow, ← ofReal_pow, ← ofReal_pow, sq_abs,
    div_self (by exact_mod_cast pow_ne_zero 2 hr)]

/-- The side of a field decides whether it is tangent. -/
theorem im_div_ne_zero {v w : ℂ} (h : (conj v * w).im ≠ 0) :
    (v / w).im ≠ 0 ∧ (w / v).im ≠ 0 := by
  have hv : v ≠ 0 := fun e => h (by simp [e])
  have hw : w ≠ 0 := fun e => h (by simp [e])
  have h2 : (conj w * v).im ≠ 0 := by
    have : (conj w * v).im = -(conj v * w).im := by simp [mul_im]; ring
    rw [this]
    exact neg_ne_zero.2 h
  rw [im_conj_mul _ _ hv] at h
  rw [im_conj_mul _ _ hw] at h2
  exact ⟨(mul_ne_zero_iff.1 h2).2, (mul_ne_zero_iff.1 h).2⟩

/-- The sum of the angles from the field to the curves at the parameters `σ`. -/
def angleSum (c : Fin d → Circle → S) (V : S → ℂ) (σ : Fin d → Circle) : ℝ :=
  ∑ k, lineAngle (V (c k (σ k))) (velocity (c k) (σ k))

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [Nonempty S] in
/-- The angle from a continuous field to a curve that it crosses depends continuously on the
parameter. -/
theorem continuous_lineAngle_field {c : Fin d → Circle → S} (hc : IsCurveFamily c) {V : S → ℂ}
    (hV : IsContinuousField V) (k : Fin d)
    (hVc : ∀ t, (conj (velocity (c k) t) * V (c k t)).im ≠ 0) :
    Continuous fun s => lineAngle (V (c k s)) (velocity (c k) s) := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  set x := c k s₀ with hx
  have hcc := hc.continuous k
  have hsrc : c k s₀ ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hf : ContinuousAt (fun s => component V (chartAt ℂ x) (c k s)) s₀ :=
    ((hV _ (IsManifold.chart_mem_maximalAtlas x)).continuousAt
      ((chartAt ℂ x).open_source.mem_nhds hsrc)).comp_of_eq hcc.continuousAt rfl
  have hg : ContinuousAt (coordVelocity (c k) x) s₀ :=
    continuousAt_coordVelocity (hc.contMDiff k) hsrc
  have hd : ∀ s, c k s ∈ (chartAt ℂ x).source →
      lineAngle (component V (chartAt ℂ x) (c k s)) (coordVelocity (c k) x s) =
        lineAngle (V (c k s)) (velocity (c k) s) := fun s hs => by
    rw [coordVelocity_eq (hc.contMDiff k) hs, component, component,
      lineAngle_mul_left (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ _) hs)]
  refine (continuousAt_lineAngle hf hg ?_).congr ?_
  · rw [coordVelocity_eq (hc.contMDiff k) hsrc, component, component,
      mul_div_mul_left _ _ (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ _) hsrc)]
    exact (im_div_ne_zero (hVc s₀)).1
  · filter_upwards [hcc.continuousAt.preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds hsrc)]
      with s hs using hd s hs

include hq hqm hfib in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- Along an arc on a torus the argument of the determinant of the velocities increases by as
much as that of the square of the field and twice the sum of the angles together. -/
theorem exists_arc_increase [T2Space X] {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {V : S → ℂ} (hV : IsContinuousField V)
    (hVc : ∀ k t, (conj (velocity (c k) t) * V (c k t)).im ≠ 0)
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) {ϑ θ : ℝ → ℝ}
    (hϑ : IsBoundaryAngle q (fun k => range (c k)) u Ψ t₀ t₁ ϑ)
    (hθc : ContinuousOn θ (Icc t₀ t₁))
    (hθ : ∀ t ∈ Icc t₀ t₁, Complex.exp (θ t * I) = fieldSq q V Ψ u (Complex.exp (t * I)) /
      ‖fieldSq q V Ψ u (Complex.exp (t * I))‖) :
    ∃ σ : ℝ → Fin d → Circle,
      (∀ t ∈ Icc t₀ t₁, q (fun k => c k (σ t k)) = diskExtension u (Complex.exp (t * I))) ∧
      ϑ t₁ - ϑ t₀ = θ t₁ - θ t₀ + 2 * (angleSum c V (σ t₁) - angleSum c V (σ t₀)) := by
  classical
  obtain ⟨hϑc, P, τ, D, hdata⟩ := hϑ
  set σ : ℝ → Fin d → Circle := fun t k =>
    if h : ∃ s, c k s = P t k then h.choose else 1 with hσ
  have hσP : ∀ t ∈ Icc t₀ t₁, ∀ k, c k (σ t k) = P t k := fun t ht k => by
    have h : ∃ s, c k s = P t k := ((hdata t ht).2.1 k).1
    simp only [hσ, dif_pos h]
    exact h.choose_spec
  have hσq : ∀ t ∈ Icc t₀ t₁, q (fun k => c k (σ t k)) = diskExtension u (Complex.exp (t * I)) :=
    fun t ht => by rw [funext (hσP t ht)]; exact (hdata t ht).1
  have hσc : ContinuousOn σ (Icc t₀ t₁) := by
    rw [(isClosedEmbedding_torus hq hfib hc).isInducing.continuousOn_iff]
    exact ((MultiplicityUnique.continuousOn_diskExtension u).comp
      (f := fun t : ℝ => Complex.exp (t * I)) (by fun_prop)
      fun t _ => by simp [Complex.norm_exp_ofReal_mul_I]).congr hσq
  refine ⟨σ, hσq, ?_⟩
  have hAc : ContinuousOn (fun t => angleSum c V (σ t)) (Icc t₀ t₁) :=
    continuousOn_finsetSum _ fun k _ => (continuous_lineAngle_field hc hV k (hVc k)).comp_continuousOn
      ((continuous_apply k).comp_continuousOn hσc)
  have key := sub_eq_sub_of_exp_eq h01 hϑc (hθc.add (continuousOn_const (c := (2 : ℝ)).mul hAc))
    fun t ht => ?_
  · simp only [Pi.add_apply, Pi.mul_apply] at key
    linarith
  obtain ⟨hqP, hτ, hD, hD0, hD2⟩ := hdata t ht
  set z := Complex.exp (t * I) with hz
  have hturn : Complex.exp (ϑ t * I) = turn (D t) := by
    have h := (sq_eq_norm_mul_turn hD0).symm.trans hD2
    exact (mul_left_cancel₀ (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hD0)) h).symm
  set G := (Ψ z).det * ((quotientDeriv q (P t)).det * ∏ k, V (P t k)) with hG
  have hVne : ∀ k, V (P t k) ≠ 0 := fun k e => hVc k (σ t k) (by simp [hσP t ht k, e])
  have hDG : D t = G * ∏ k, τ t k / V (P t k) := by
    rw [hD]
    change (Matrix.of fun i k : Fin d => Ψ z (quotientDeriv q (P t) (Pi.single k (τ t k))) i).det = _
    rw [MaslovUnique.det_of_apply (Ψ z), MaslovUnique.det_of_apply (quotientDeriv q (P t)), hG]
    have hd : (Matrix.of fun i k : Fin d => (Pi.single k (τ t k) : Fin d → ℂ) i) =
        Matrix.diagonal (τ t) := by
      ext i k
      by_cases h : i = k
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne h]
    rw [hd, Matrix.det_diagonal, Finset.prod_div_distrib]
    have := Finset.prod_ne_zero_iff.2 fun k (_ : k ∈ Finset.univ) => hVne k
    field_simp
  have hτr : ∀ k, ∃ r : ℝ, r ≠ 0 ∧ τ t k = r * velocity (c k) (σ t k) := fun k => by
    have h := (hτ k).2
    rw [← hσP t ht k] at h
    obtain ⟨r, hr⟩ := (isTangentVector_range_iff (hc.contMDiff k) (hc.injective k)
      (hc.velocity_ne_zero k)).1 h
    refine ⟨r, fun e => hD0 ?_, hr⟩
    rw [hDG, Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hr, e]), mul_zero]
  have hG0 : G ≠ 0 := left_ne_zero_of_mul (hDG ▸ hD0)
  have hGF : Complex.exp (θ t * I) = turn G := by
    rw [hθ t ht, fieldSq_eq hq hqm hfib V Ψ u hqP, tupleFieldSq, ← hG, turn, div_pow, norm_pow,
      ofReal_pow]
  have hang : Complex.exp (((2 * angleSum c V (σ t) : ℝ) : ℂ) * I) =
      turn (∏ k, τ t k / V (P t k)) := by
    rw [turn_prod, angleSum, Finset.mul_sum, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨r, hr0, hr⟩ := hτr k
    rw [← hσP t ht k]
    rw [exp_two_mul_lineAngle (fun e => hVc k (σ t k) (by simp [e]))
      (hc.velocity_ne_zero k _), hr, mul_div_assoc, turn_real_mul hr0]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [hturn, hDG, turn_mul, ← hGF, ← hang, ← Complex.exp_add]
  push_cast
  ring_nf

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [Nonempty S] [RiemannSurface S] in
/-- At a point of a curve of each family the term is decided by their velocities. -/
theorem turnTerm_eq {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (V : S → ℂ) {p : S} {i j : Fin d} {s t : Circle} (hs : a i s = p) (ht : b j t = p) :
    turnTerm a b V p = if (conj (velocity (a i) s) * velocity (b j) t).im *
      (conj (V p) * velocity (a i) s).im * (conj (V p) * velocity (b j) t).im < 0
    then 1 else 0 := by
  classical
  have uniq : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ {k l : Fin d} {s u : Circle},
      c k s = p → c l u = p → k = l ∧ s = u := by
    intro c hc k l s u h h'
    have hkl : k = l := by
      by_contra hne
      exact Set.disjoint_left.1 (hc.disjoint hne) ⟨s, h⟩ ⟨u, h'⟩
    subst hkl
    exact ⟨rfl, hc.injective k (h.trans h'.symm)⟩
  rw [turnTerm]
  refine if_congr ⟨?_, fun h => ⟨i, s, j, t, hs, ht, h⟩⟩ rfl rfl
  rintro ⟨i', s', j', t', hs', ht', h⟩
  obtain ⟨rfl, rfl⟩ := uniq ha hs' hs
  obtain ⟨rfl, rfl⟩ := uniq hb ht' ht
  exact h

include hfib in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [Nonempty S] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] in
/-- At a point of both tori the angle from the field to the first family and the corner angle
exceed the angle to the second family by `π` times the count. -/
theorem angleSum_add_cornerAngle {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {V : S → ℂ}
    (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0) {x : X} {Θ : ℝ}
    (hΘ : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θ)
    {σa σb : Fin d → Circle} (hσa : q (fun k => a k (σa k)) = x)
    (hσb : q (fun k => b k (σb k)) = x) {px : Fin d → S} (hpx : q px = x) :
    angleSum a V σa + Θ - angleSum b V σb = π * ∑ k, (turnTerm a b V (px k) : ℝ) := by
  classical
  obtain ⟨p, ta, tb, hp, hdata, rfl⟩ := hΘ
  have hpa : p = fun k => a k (σa k) :=
    MaslovUnique.eq_of_forall_mem (fun p p' => (hfib p p').1) (c := fun k => range (a k))
      ha.disjoint (fun k => mem_range_self _) (fun k => (hdata k).1) (hσa.trans hp.symm)
  obtain ⟨π', hπ⟩ := (hfib p fun k => b k (σb k)).1 (hp.trans hσb.symm)
  obtain ⟨ρ, hρ⟩ := (hfib p px).1 (hp.trans hpx.symm)
  have hb' : ∀ k, b (π'.symm k) (σb (π'.symm k)) = p k := fun k => by
    simpa using congrFun hπ (π'.symm k)
  have hsum : ∑ k, (turnTerm a b V (px k) : ℝ) = ∑ k, (turnTerm a b V (p k) : ℝ) := by
    rw [hρ]
    exact Equiv.sum_comp ρ fun k => (turnTerm a b V (p k) : ℝ)
  have hbsum : angleSum b V σb =
      ∑ k, lineAngle (V (p k)) (velocity (b (π'.symm k)) (σb (π'.symm k))) := by
    rw [angleSum, ← Equiv.sum_comp π'.symm]
    simp only [hb']
  rw [hsum, hbsum, Finset.mul_sum, angleSum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hak : a k (σa k) = p k := (congrFun hpa k).symm
  obtain ⟨-, hta, hta0, htb, htb0⟩ := hdata k
  rw [← hak] at hta
  obtain ⟨r, hr⟩ := (isTangentVector_range_iff (ha.contMDiff k) (ha.injective k)
    (ha.velocity_ne_zero k)).1 hta
  rw [← hb' k] at htb
  obtain ⟨r', hr'⟩ := (isTangentVector_iUnion_iff hb).1 htb
  have hr0 : r ≠ 0 := fun e => hta0 (by simp [hr, e])
  have hr0' : r' ≠ 0 := fun e => htb0 (by simp [hr', e])
  have hva : (velocity (a k) (σa k) / V (p k)).im ≠ 0 :=
    hak ▸ (im_div_ne_zero (hVa k (σa k))).1
  have hvb : (velocity (b (π'.symm k)) (σb (π'.symm k)) / V (p k)).im ≠ 0 :=
    hb' k ▸ (im_div_ne_zero (hVb (π'.symm k) (σb (π'.symm k)))).1
  have hvab : (velocity (b (π'.symm k)) (σb (π'.symm k)) / velocity (a k) (σa k)).im ≠ 0 :=
    (im_div_ne_zero (hab k _ _ _ (hak.trans (hb' k).symm))).2
  rw [hak, hr, hr', lineAngle_real_mul hvab hr0 hr0', lineAngle_add_lineAngle_sub hva hvb hvab,
    turnTerm_eq ha hb V hak (hb' k)]
  split_ifs <;> simp

include hq hqm hfib in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- **The Maslov index through a transverse field.**  A Whitney disc of index `μ` has a
trivialisation along which the square of the field winds so that `μ` is this winding, plus the
count at `y`, minus the count at `x`. -/
theorem maslovIndex_eq_winding_add [T2Space X] {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {V : S → ℂ} (hV : IsContinuousField V)
    (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0) {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      x y u)
    {μ : ℤ} (hμ : HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y u μ)
    {px py : Fin d → S} (hpx : q px = x) (hpy : q py = y) :
    ∃ Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), IsTrivialization u Ψ ∧
      ∀ n : ℤ, HasWinding (fieldSq q V Ψ u) n →
        μ = n + ∑ k, turnTerm a b V (py k) - ∑ k, turnTerm a b V (px k) := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, he⟩ := hμ
  refine ⟨Ψ, hΨ, ?_⟩
  rintro n ⟨θ₁, θ₂, c₁, c₂, h₁, h₂, hn⟩
  obtain ⟨σa, hσa, hA⟩ := exists_arc_increase hq hqm hfib ha hV hVa
    neg_pi_div_two_le_pi_div_two hα c₁ h₁
  obtain ⟨σb, hσb, hB⟩ := exists_arc_increase hq hqm hfib hb hV hVb
    pi_div_two_le_three_pi_div_two hβ c₂ h₂
  have hxu : diskExtension u (-I) = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.1 _ rfl
  have hyu : diskExtension u I = y := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.1 _ rfl
  have hxa := hσa _ (left_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hya := hσa _ (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hyb := hσb _ (left_mem_Icc.2 pi_div_two_le_three_pi_div_two)
  have hxb := hσb _ (right_mem_Icc.2 pi_div_two_le_three_pi_div_two)
  rw [HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I, hxu] at hxa
  rw [exp_pi_div_two_mul_I', hyu] at hya hyb
  rw [exp_three_pi_div_two_mul_I, hxu] at hxb
  have hCx := angleSum_add_cornerAngle hfib ha hb hab hVa hVb hx hxa hxb hpx
  have hCy := angleSum_add_cornerAngle hfib ha hb hab hVa hVb hy hya hyb hpy
  have h : 2 * π * (μ : ℝ) = 2 * π * ((n : ℝ) + ∑ k, (turnTerm a b V (py k) : ℝ) -
      ∑ k, (turnTerm a b V (px k) : ℝ)) := by linarith
  have h' := mul_left_cancel₀ (by positivity) h
  exact_mod_cast h'

end Index

end FloerAnalysis
