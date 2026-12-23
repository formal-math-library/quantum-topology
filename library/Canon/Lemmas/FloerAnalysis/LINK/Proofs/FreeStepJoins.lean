/-
A free step and the small pair in a coordinate differ by two moves.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.INV.RoundCircles
import Canon.Lemmas.FloerAnalysis.LINK.FreePieces
import Canon.Lemmas.FloerAnalysis.LINK.FurtherPoints
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The free step and the small pair

Let a coordinate lie in the region of the further point of a pair, off the circles, the
basepoints and the other further points.  A free stabilisation at that point is, up to a
diffeomorphism that matches the numbered pairs, the one in the disc of the coordinate at any small
scale, and the two circles of that disc move off the three points to those of the small pair.  So
the diagram with the small pair, the two new further points exchanged, is joined to every free
step by an isotopy and a diffeomorphism.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsFreeStep.exists_joins`: the two moves.
-/

open Set Metric Function Complex HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-! ### Maps of the plane along the imaginary axis -/

/-- The real axis carried into the imaginary one by `f`, the other direction scaled by `a`. -/
def axialMap (a : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℂ := (-(a * z.im) : ℝ) + (f z.re : ℝ) * I

/-- The parts of its values. -/
theorem axialMap_re_im (a : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    (axialMap a f z).re = -(a * z.im) ∧ (axialMap a f z).im = f z.re := by
  simp [axialMap]

/-- Its derivative has positive determinant where `a` and the derivative of `f` are positive. -/
theorem det_fderiv_axialMap {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (z : ℂ) : 0 < (fderiv ℝ (axialMap a f) z).det := by
  have h1 : HasFDerivAt (fun z : ℂ => ((-(a * z.im) : ℝ) : ℂ))
      (ofRealCLM.comp (-(a • imCLM))) z :=
    ofRealCLM.hasFDerivAt.comp z ((imCLM.hasFDerivAt.const_mul a).neg)
  have h2 : HasFDerivAt (fun z : ℂ => ((f z.re : ℝ) : ℂ) * I)
      (I • ofRealCLM.comp (deriv f z.re • reCLM)) z :=
    (ofRealCLM.hasFDerivAt.comp z
      (((hf.differentiable (by simp) z.re).hasDerivAt).comp_hasFDerivAt z reCLM.hasFDerivAt)).mul_const I
  have h3 : HasFDerivAt (axialMap a f)
      (ofRealCLM.comp (-(a • imCLM)) + I • ofRealCLM.comp (deriv f z.re • reCLM)) z := h1.add h2
  rw [h3.fderiv, det_eq_im_conj_mul]
  simpa [ofRealCLM_apply] using mul_pos (hf' z.re) ha

/-- It is injective where `a` is not zero and `f` is injective. -/
theorem injective_axialMap {a : ℝ} {f : ℝ → ℝ} (ha : a ≠ 0) (hf : Injective f) :
    Injective (axialMap a f) := fun z w h => by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [(axialMap_re_im a f z).1, (axialMap_re_im a f w).1] at hre
  rw [(axialMap_re_im a f z).2, (axialMap_re_im a f w).2] at him
  exact Complex.ext (hf him) (mul_left_cancel₀ ha (neg_injective hre))

/-- A round circle about a point of the imaginary axis is the image of the unit circle. -/
theorem axialMap_image_sphere {R : ℝ} (hR : 0 < R) (b : ℝ) :
    axialMap R (fun x => b + R * x) '' sphere 0 1 = sphere ((b : ℂ) * I) R := by
  have h : ∀ z : ℂ, axialMap R (fun x => b + R * x) z = (b : ℂ) * I + (R : ℂ) * (I * z) :=
    fun z => Complex.ext (by simp [axialMap]) (by simp [axialMap])
  ext w
  simp only [h, mem_image, mem_sphere, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp [hz, abs_of_pos hR]
  · intro hw
    have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    refine ⟨-I * (w - b * I) / R, ?_, ?_⟩
    · simp [hw, abs_of_pos hR, hR.ne']
    · field_simp
      linear_combination ((b : ℂ) * I - w) * I_sq

/-- For `0 < τ ≤ 1` the axis is carried with `0`, `1` and `-1` going to `0`, `τ` and `- 1 / τ`, not
much faster than linearly. -/
theorem exists_axialProfile {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ f 0 = 0 ∧ f 1 = τ ∧
      f (-1) = -(1 / τ) ∧ ∀ x, |f x| ≤ 2 / τ * |x| := by
  set A : ℝ := (1 / τ + τ) / 2
  set ε : ℝ := τ ^ 2 / (1 + τ ^ 2)
  set N : ℝ := Real.sqrt (ε ^ 2 + 1 ^ 2) - ε
  set C : ℝ := (1 / τ - τ) / 2 / N
  have hε : 0 < ε := by positivity
  have hε1 : 1 / (1 + τ ^ 2) = 1 - ε := by simp only [ε]; field_simp; ring
  have hN : 1 - ε ≤ N := sub_le_sub_right (Real.le_sqrt_of_sq_le (by nlinarith)) ε
  have hN0 : 0 < N := lt_of_lt_of_le (hε1 ▸ by positivity) hN
  have hA1 : A ≤ 1 / τ := by
    have := one_le_one_div hτ hτ1
    simp only [A]
    linarith
  have hB : 0 ≤ (1 / τ - τ) / 2 := by
    have := one_le_one_div hτ hτ1
    linarith
  have hC0 : 0 ≤ C := div_nonneg hB hN0.le
  have hCA : C < A := by
    rw [div_lt_iff₀ hN0]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hN (by positivity))
    rw [← hε1]
    simp only [A]
    field_simp
    nlinarith [pow_pos hτ 2, pow_pos hτ 4]
  have hpos : ∀ x : ℝ, 0 < ε ^ 2 + x ^ 2 := fun x => by positivity
  set s : ℝ → ℝ := fun x => Real.sqrt (ε ^ 2 + x ^ 2) - ε with hs
  have hcd : ContDiff ℝ ∞ fun x => A * x - C * s x :=
    (contDiff_const.mul contDiff_id).sub (contDiff_const.mul
      (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => (hpos x).ne').sub contDiff_const))
  refine ⟨fun x => A * x - C * s x, hcd, fun x => ?_, ?_, ?_, ?_, fun x => ?_⟩
  · have hd : HasDerivAt (fun x => A * x - C * s x)
        (A * 1 - C * ((2 * x) / (2 * Real.sqrt (ε ^ 2 + x ^ 2)))) x := by
      have hp : HasDerivAt (fun x => ε ^ 2 + x ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_add (ε ^ 2))
      exact ((hasDerivAt_id x).const_mul A).sub (((hp.sqrt (hpos x).ne').sub_const ε).const_mul C)
    rw [hd.deriv]
    have hx : |x| ≤ Real.sqrt (ε ^ 2 + x ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_abs x, sq_nonneg ε])
    have : C * ((2 * x) / (2 * Real.sqrt (ε ^ 2 + x ^ 2))) ≤ C := by
      refine (mul_le_mul_of_nonneg_left ?_ hC0).trans_eq (mul_one C)
      rw [div_le_one (mul_pos two_pos (Real.sqrt_pos.2 (hpos x)))]
      linarith [le_abs_self x]
    linarith
  · simp [hs, Real.sqrt_sq hε.le]
  · simp only [hs]
    rw [show C * (Real.sqrt (ε ^ 2 + 1 ^ 2) - ε) = (1 / τ - τ) / 2 from div_mul_cancel₀ _ hN0.ne']
    simp only [A]
    ring
  · simp only [hs]
    rw [show ((-1 : ℝ)) ^ 2 = 1 ^ 2 by norm_num,
      show C * (Real.sqrt (ε ^ 2 + 1 ^ 2) - ε) = (1 / τ - τ) / 2 from div_mul_cancel₀ _ hN0.ne']
    simp only [A]
    ring
  · have hs0 : 0 ≤ s x ∧ s x ≤ |x| := ⟨sub_nonneg.2 (Real.le_sqrt_of_sq_le (by nlinarith)), by
      rw [sub_le_iff_le_add, Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs x, abs_nonneg x]⟩
    have h1 : |A * x| ≤ 1 / τ * |x| := by
      rw [abs_mul, abs_of_pos (show 0 < A by positivity)]
      exact mul_le_mul_of_nonneg_right hA1 (abs_nonneg x)
    have h2 : |C * s x| ≤ 1 / τ * |x| := by
      rw [abs_of_nonneg (mul_nonneg hC0 hs0.1)]
      exact mul_le_mul (hCA.le.trans hA1) hs0.2 hs0.1 (by positivity)
    calc |A * x - C * s x| ≤ |A * x| + |C * s x| := abs_sub _ _
      _ ≤ _ := by linarith [show 2 / τ * |x| = 1 / τ * |x| + 1 / τ * |x| by ring]

/-! ### The scaled coordinate -/

section Coordinate

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1} {τ l : ℝ}

/-- For a positive parameter it holds the disc of radius `16 / τ`. -/
theorem IsFreeScale.mul_mem_target_of_le (hs : IsFreeScale τ l) (hτ : 0 < τ)
    (hc : (c.coord 0).target = ball 0 4) {e : ℂ} (he : ‖e‖ ≤ 16 / τ) :
    (l : ℂ) * e ∈ (c.coord 0).target := by
  have h := hs.small
  rw [abs_of_pos hτ] at h
  rw [hc, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hs.pos.le]
  rw [le_div_iff₀ hτ] at he
  have := hs.pos
  nlinarith [norm_nonneg e]

/-- The centre of the scaled coordinate is the point of the coordinate. -/
theorem freePoint_zero (c : BoundaryCoordinates D.Surface 1) (l : ℝ) :
    freePoint c l 0 = c.point 0 := by
  rw [freePoint, mul_zero, ← c.coord_point 0, (c.coord 0).left_inv (c.point_mem 0)]

/-- The values of an axial map on the unit circle of moderate data are in the coordinate. -/
theorem norm_axialMap_le {τ a : ℝ} {f : ℝ → ℝ} {z : ℂ} (hz : ‖z‖ ≤ 2) (ha : 0 ≤ a)
    (ha' : a ≤ 3 / τ) (hf : |f z.re| ≤ 10 / τ) : ‖axialMap a f z‖ ≤ 16 / τ := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [(axialMap_re_im a f z).1, (axialMap_re_im a f z).2, abs_neg, abs_mul, abs_of_nonneg ha]
  have := mul_le_mul ha' ((abs_im_le_norm z).trans hz) (abs_nonneg _) (ha.trans ha')
  linarith [show 16 / τ = 3 / τ * 2 + 10 / τ by ring]

/-- Two images of the unit circle by axial maps are isotopic off the points of the axis that lie
on the same side of both at both ends of the real diameter. -/
theorem isCircleMove_axial (hs : IsFreeScale τ l) (hτ : 0 < τ)
    (hc : (c.coord 0).target = ball 0 4) {a₀ a₁ : ℝ} {f₀ f₁ : ℝ → ℝ} (ha₀ : 0 < a₀)
    (ha₁ : 0 < a₁) (ha : a₀ ≤ 3 / τ ∧ a₁ ≤ 3 / τ) (hf₀ : ContDiff ℝ ∞ f₀)
    (hf₁ : ContDiff ℝ ∞ f₁) (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hbd : ∀ x, |x| ≤ 1 → |f₀ x| ≤ 10 / τ ∧ |f₁ x| ≤ 10 / τ) {N : Set ℝ}
    (hN : ∀ m ∈ N, |m| ≤ 16 / τ ∧ ∀ x : ℝ, x = 1 ∨ x = -1 →
      (m < f₀ x ∧ m < f₁ x) ∨ (f₀ x < m ∧ f₁ x < m))
    {γ γ' : Circle → D.Surface}
    (hγ : range γ = freePoint c l '' (axialMap a₀ f₀ '' sphere 0 1))
    (hγ' : range γ' = freePoint c l '' (axialMap a₁ f₁ '' sphere 0 1)) :
    INV.IsCircleMove ((c.coord 0).source \ freePoint c l '' ((fun m : ℝ => (m : ℂ) * I) '' N))
      γ γ' := by
  set a : ℝ → ℝ := fun t => (1 - t) * a₀ + t * a₁ with hadef
  set f : ℝ → ℝ → ℝ := fun t x => (1 - t) * f₀ x + t * f₁ x with hfdef
  have hpos : ∀ {t u v : ℝ}, t ∈ Icc (0 : ℝ) 1 → 0 < u → 0 < v → 0 < (1 - t) * u + t * v :=
    fun {t u v} ⟨h0, h1⟩ hu hv => by
      rcases h0.eq_or_lt with rfl | h0
      · simpa using hu
      · nlinarith
  have hfd : ∀ t, ContDiff ℝ ∞ (f t) := fun t =>
    (contDiff_const.mul hf₀).add (contDiff_const.mul hf₁)
  have hfpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < deriv (f t) x := fun t ht x => by
    have h : HasDerivAt (f t) ((1 - t) * deriv f₀ x + t * deriv f₁ x) x :=
      ((hf₀.differentiable (by simp) x).hasDerivAt.const_mul (1 - t)).add
        ((hf₁.differentiable (by simp) x).hasDerivAt.const_mul t)
    rw [h.deriv]
    exact hpos ht (hd₀ x) (hd₁ x)
  have hsph : ∀ g : ℂ → ℂ, range (fun u : Circle => g u) = g '' sphere 0 1 := fun g => by
    ext y
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by simp [Circle.norm_coe], hu⟩,
      fun ⟨z, hz, hy⟩ => ⟨⟨z, by simpa [Submonoid.unitSphere] using hz⟩, hy⟩⟩
  refine (INV.isCircleMove_of_family (isDisc_freePoint hc hs.pos)
    (T := fun t => axialMap (a t) (f t)) ?_
    (fun t ht => injective_axialMap (hpos ht ha₀ ha₁).ne'
      (strictMono_of_deriv_pos (hfpos t ht)).injective)
    (fun t ht z => det_fderiv_axialMap (hpos ht ha₀ ha₁) (hfd t) (hfpos t ht) z)
    fun t ht u => ?_).congr ?_ ?_
  · show ContDiff ℝ ∞ fun p : ℝ × ℂ => ((-(a p.1 * p.2.im) : ℝ) : ℂ) +
      ((f p.1 p.2.re : ℝ) : ℂ) * I
    refine (ofRealCLM.contDiff.comp ?_).add ((ofRealCLM.contDiff.comp ?_).mul contDiff_const)
    · exact ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).mul (imCLM.contDiff.comp contDiff_snd)).neg
    · exact ((contDiff_const.sub contDiff_fst).mul
        (hf₀.comp (reCLM.contDiff.comp contDiff_snd))).add
        (contDiff_fst.mul (hf₁.comp (reCLM.contDiff.comp contDiff_snd)))
  · set e : ℂ := axialMap (a t) (f t) u with he
    have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    have hb := hbd _ ((abs_re_le_norm (u : ℂ)).trans hu.le)
    have hconv : ∀ {p q B : ℝ}, p ≤ B → q ≤ B → (1 - t) * p + t * q ≤ B := fun {p q B} hp hq => by
      nlinarith [ht.1, ht.2]
    have hmem : (l : ℂ) * e ∈ (c.coord 0).target := by
      refine hs.mul_mem_target_of_le hτ hc (norm_axialMap_le (by rw [hu]; norm_num)
        (hpos ht ha₀ ha₁).le (hconv ha.1 ha.2) (abs_le.2 ⟨?_, ?_⟩))
      · have := hconv (neg_le.1 (abs_le.1 hb.1).1) (neg_le.1 (abs_le.1 hb.2).1)
        simp only [hfdef]
        linarith
      · exact hconv (abs_le.1 hb.1).2 (abs_le.1 hb.2).2
    refine ⟨(mem_ball_iff_mem_target hc hs.pos).2 hmem, (c.coord 0).map_target hmem, ?_⟩
    rintro ⟨_, ⟨m, hm, rfl⟩, hme⟩
    obtain ⟨hm16, hside⟩ := hN m hm
    have heq : (m : ℂ) * I = e := (isDisc_freePoint hc hs.pos).injOn
      ((mem_ball_iff_mem_target hc hs.pos).2 (hs.mul_mem_target_of_le hτ hc (by simpa using hm16)))
      ((mem_ball_iff_mem_target hc hs.pos).2 hmem) hme
    have him : (u : ℂ).im = 0 := by
      have := congrArg Complex.re heq
      rw [he, (axialMap_re_im _ _ _).1] at this
      simpa [(hpos ht ha₀ ha₁).ne', hadef] using this.symm
    have hre : (u : ℂ).re = 1 ∨ (u : ℂ).re = -1 := by
      have h2 := hu
      rw [Complex.norm_eq_sqrt_sq_add_sq, him, Real.sqrt_eq_one] at h2
      exact sq_eq_one_iff.1 (by simpa using h2)
    have hmf : m = f t (u : ℂ).re := by
      have := congrArg Complex.im heq
      rw [he, (axialMap_re_im _ _ _).2] at this
      simpa using this
    simp only [hfdef] at hmf
    rcases hside _ hre with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rcases ht.1.eq_or_lt with ht0 | ht0
    all_goals first
      | (subst ht0; linarith)
      | nlinarith [ht.2]
  · rw [hγ, ← hsph, ← range_comp]
    simp [Function.comp_def, hadef, hfdef]
  · rw [hγ', ← hsph, ← range_comp]
    simp [Function.comp_def, hadef, hfdef]

end Coordinate

/-- A pointed diffeomorphism followed by another is one. -/
theorem isPointedDiffeomorphism_trans {D D' D'' : PointedDiagram}
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    {e' : D'.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D''.Surface}
    (h : D.IsPointedDiffeomorphism D' e) (h' : D'.IsPointedDiffeomorphism D'' e') :
    D.IsPointedDiffeomorphism D'' (e.trans e') := by
  have hfam : ∀ {n m q : ℕ} {a : Fin n → Circle → D.Surface} {a' : Fin m → Circle → D'.Surface}
      {a'' : Fin q → Circle → D''.Surface}, range (fun i => range (e ∘ a i)) = range (range ∘ a') →
      range (fun i => range (e' ∘ a' i)) = range (range ∘ a'') →
      range (fun i => range (e.trans e' ∘ a i)) = range (range ∘ a'') := fun {_ _ _ a a' a''} h h' => by
    rw [← h', show (fun i => range (e.trans e' ∘ a i)) = (e' '' ·) ∘ fun i => range (e ∘ a i) from
        funext fun i => by rw [Diffeomorph.coe_trans, comp_assoc, range_comp]; rfl,
      range_comp, h, ← range_comp]
    exact congrArg range (funext fun i => (range_comp e' (a' i)).symm)
  refine ⟨fun x _ => BP.det_mfderiv_comp_pos (f := e) (g := e')
    (e.contMDiff.mdifferentiable (by simp) x) (e'.contMDiff.mdifferentiable (by simp) _)
    (h.1 x trivial) (h'.1 _ trivial), hfam h.2.1 h'.2.1, hfam h.2.2.1 h'.2.2.1, ?_⟩
  rw [Diffeomorph.coe_trans, image_comp, h.2.2.2, h'.2.2.2]

namespace LinkPointed

variable {k : ℕ} {τ l : ℝ}

/-- The further points of the diagram with the small pair, the two new ones exchanged. -/
abbrev exchangedPoints (P : LinkPointed k) (i : Fin k) (c : BoundaryCoordinates P.D.Surface 1)
    (τ l : ℝ) : Fin (k + 1) → P.D.Surface :=
  Fin.snoc (update P.z i (freePoint c l (τ * I))) (freePoint c l (-I / τ))

/-- They are those of the small pair in the other order. -/
theorem exchangedPoints_eq (P : LinkPointed k) (i : Fin k)
    {c : BoundaryCoordinates P.D.Surface 1} (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (hs : IsFreeScale τ l) :
    P.exchangedPoints i c τ l =
      (freePointed P i hc hdis hs).z ∘ Equiv.swap i.castSucc (Fin.last k) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [exchangedPoints, freePointed]
  | cast j =>
    rcases eq_or_ne j i with rfl | hj
    · simp [exchangedPoints, freePointed, (Fin.castSucc_lt_last j).ne']
    · simp [exchangedPoints, freePointed, hj,
        Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective k).ne hj) (Fin.castSucc_lt_last j).ne]

/-- **The two moves.**  The diagram with the small pair in a coordinate in the region of the
further point `i`, the two new further points exchanged, is isotopic to a free stabilisation in
the disc of the coordinate, and that is diffeomorphic to every free step at `i`. -/
theorem IsFreeStep.exists_joins {P : LinkPointed k} {i : Fin k} {Q : LinkPointed (k + 1)}
    (h : P.IsFreeStep i Q) {c : BoundaryCoordinates P.D.Surface 1} (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (hnot : ∀ j, j ≠ i → P.z j ∉ (c.coord 0).source)
    (hz : ∀ j, P.z j ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hsub : (c.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i))
    (hzi : ∀ j, j ≠ i → P.z j ≠ P.z i) (hs : IsFreeScale τ l) (hτ : 0 < τ) :
    ∃ R : LinkPointed (k + 1),
      ((freePointed P i hc hdis hs).withZ (P.exchangedPoints i c τ l)).IsIsotopic R ∧
        R.AreDiffeomorphic Q := by
  obtain ⟨ψ, O, hψ, e, he, hew, he0, hez, he1, hem⟩ := h
  -- the disc of the coordinate
  set φ := freePoint c l with hφdef
  have hτ1 : τ ≤ 1 := (le_abs_self τ).trans hs.le_one
  obtain ⟨f, hf, hfd, hf0, hf1, hfm, hfb⟩ := exists_axialProfile hτ hτ1
  set G : ℂ → ℂ := axialMap 1 f with hG
  have hG' : G 0 = 0 ∧ G 1 = (τ : ℂ) * I ∧ G (-1) = -I / τ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hG, axialMap, hf0, hf1, hfm]
    field_simp
  set Oc : Set ℂ := G ⁻¹' ball 0 (4 / l) with hOc
  have hGc : ContDiff ℝ ∞ G :=
    (ofRealCLM.contDiff.comp (contDiff_const.mul imCLM.contDiff).neg).add
      ((ofRealCLM.contDiff.comp (hf.comp reCLM.contDiff)).mul contDiff_const)
  have hφd := isDisc_freePoint hc hs.pos (c := c)
  have hmI : BP.IsDisc (fun z : ℂ => φ (G z)) Oc :=
    ⟨isOpen_ball.preimage hGc.continuous,
      hφd.contMDiffOn.comp hGc.contMDiff.contMDiffOn fun _ hz => hz,
      hφd.injOn.comp (injective_axialMap one_ne_zero (strictMono_of_deriv_pos hfd).injective).injOn
        fun _ hz => hz,
      fun z hz => BP.det_mfderiv_comp_pos (f := G) (g := φ)
        (hGc.contMDiff.mdifferentiableAt (by simp)) (hφd.mdifferentiableAt hz)
        (lt_of_lt_of_eq (det_fderiv_axialMap one_pos hf hfd z)
          (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).symm) (hφd.det_pos _ hz)⟩
  have hG16 : ∀ z ∈ closedBall (0 : ℂ) 2, ‖G z‖ ≤ 16 / τ := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    refine norm_axialMap_le hz zero_le_one (by rw [le_div_iff₀ hτ]; linarith) ((hfb _).trans ?_)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hτ]
    linarith [abs_re_le_norm z]
  have hI : closedBall (0 : ℂ) 2 ⊆ Oc := fun z hz =>
    (mem_ball_iff_mem_target hc hs.pos).2 (hs.mul_mem_target_of_le hτ hc (hG16 z hz))
  have hsrc : (fun z : ℂ => φ (G z)) '' closedBall 0 2 ⊆ (c.coord 0).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (c.coord 0).map_target ((mem_ball_iff_mem_target hc hs.pos).1 (hI hz))
  have hoff : ∀ x ∈ (c.coord 0).source,
      x ∉ (⋃ a, range (P.D.lower a)) ∪ (⋃ b, range (P.D.upper b)) ∪ range P.D.w :=
    fun x hx => disjoint_left.1 hdis hx
  have hother : ∀ x ∈ (c.coord 0).source, ∀ j, j ≠ i → P.z j ≠ x := fun x hx j hj e =>
    hnot j hj (e ▸ hx)
  set P' : LinkPointed k := P.withZ (update P.z i (c.point 0)) with hP'
  have hψ' : BP.IsFreeDisc P'.D (range P'.z) (P'.z i) (fun z : ℂ => φ (G z))
      Oc := by
    refine ⟨finite_range _, hmI, hI, ?_, disjoint_left.2 fun x hx hx' => ?_⟩
    · simp [P', φ, freePoint_zero, hG'.1]
    · rcases hx' with hx' | ⟨⟨j, rfl⟩, hj⟩
      · exact hoff x (hsrc hx) hx'
      · rcases eq_or_ne j i with rfl | hji
        · exact hj rfl
        · exact hother _ (hsrc hx) j hji (by simp [P', hji])
  refine ⟨P'.freeStabilised i hψ', ?_, ?_⟩
  · -- the isotopy
    have hrange : ∀ b : ℝ, range (BP.discCircle (fun z : ℂ => φ (G z)) b) =
        φ '' (axialMap 1 (fun x => f (b + x)) '' sphere 0 1) := fun b => by
      rw [← image_comp, show range (BP.discCircle (fun z : ℂ => φ (G z)) b) =
        (φ ∘ axialMap 1 fun x => f (b + x)) '' range (fun u : Circle => (u : ℂ)) from ?_]
      · congr 1
        exact Subtype.range_coe
      · rw [← range_comp]
        congr 1
        funext u
        simp [BP.discCircle, hG, axialMap]
    set marks : Set ℂ := (fun m : ℝ => (m : ℂ) * I) '' {0, τ, -(1 / τ)}
    set S : ℝ := Real.sqrt (1 + τ ^ 2)
    have hS : 1 < S ∧ τ < S ∧ S ≤ 2 ∧ S * S = 1 + τ ^ 2 := by
      refine ⟨(Real.lt_sqrt zero_le_one).2 (by nlinarith), (Real.lt_sqrt hτ.le).2 (by nlinarith),
        (Real.sqrt_le_left (by norm_num)).2 (by nlinarith), Real.mul_self_sqrt (by positivity)⟩
    have hτ' : 1 ≤ 1 / τ := one_le_one_div hτ hτ1
    have hfs := strictMono_of_deriv_pos hfd
    have hmark : ∀ m ∈ ({0, τ, -(1 / τ)} : Set ℝ), |m| ≤ 16 / τ := by
      intro m hm
      rw [le_div_iff₀ hτ]
      rcases hm with rfl | rfl | rfl
      · simp
      · rw [abs_of_pos hτ]; nlinarith
      · rw [abs_neg, abs_of_pos (by positivity)]; field_simp; norm_num
    have hmove : ∀ (b b' R : ℝ), 0 < R → R ≤ 2 / τ → |b| ≤ 1 / τ → |b'| ≤ 1 / 2 →
        (∀ m ∈ ({0, τ, -(1 / τ)} : Set ℝ), ∀ x : ℝ, x = 1 ∨ x = -1 →
          (m < b + R * x ∧ m < f (b' + x)) ∨ (b + R * x < m ∧ f (b' + x) < m)) →
        ∀ γ γ' : Circle → P.D.Surface, range γ = φ '' sphere ((b : ℂ) * I) R →
        range γ' = φ '' (axialMap 1 (fun x => f (b' + x)) '' sphere 0 1) →
        INV.IsCircleMove ((c.coord 0).source \ φ '' marks) γ γ' :=
      fun b b' R hR hR2 hb hb' hside γ γ' hγ hγ' => by
      refine isCircleMove_axial hs hτ hc (f₀ := fun x => b + R * x) (f₁ := fun x => f (b' + x)) hR
        one_pos ⟨hR2.trans (by gcongr; norm_num),
          by rw [le_div_iff₀ hτ]; linarith⟩ (contDiff_const.add (contDiff_const.mul contDiff_id))
        (hf.comp (contDiff_const.add contDiff_id)) (fun x => by simp [hR])
        (fun x => by rw [deriv_comp_const_add]; exact hfd _) (fun x hx => ⟨?_, ?_⟩)
        (fun m hm => ⟨hmark m hm, hside m hm⟩) (by rw [axialMap_image_sphere hR]; exact hγ) hγ'
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hR]
        nlinarith [mul_le_mul hR2 hx (abs_nonneg x) (by positivity),
          show 10 / τ = 1 / τ + 2 / τ + 7 / τ by ring, show 0 < 7 / τ by positivity]
      · refine (hfb _).trans ?_
        have : |b' + x| ≤ 3 / 2 := (abs_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 / τ by positivity),
          show 10 / τ = 2 / τ * (3 / 2) + 7 / τ by ring, show 0 < 7 / τ by positivity]
    have hmarks : φ '' marks = {c.point 0, φ (τ * I), φ (-I / τ)} := by
      simp [marks, image_insert_eq, φ, freePoint_zero, div_eq_mul_inv]
      ring_nf
    set avoid : Set P.D.Surface := range (Fin.snoc P.w (c.point 0) : Fin (k + 1) → P.D.Surface) ∪
      range (P.exchangedPoints i c τ l)
    have havoid : Disjoint ((c.coord 0).source \ φ '' marks) avoid := by
      refine disjoint_left.2 fun x hx hx' => ?_
      rw [hmarks] at hx
      rcases hx' with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · induction j using Fin.lastCases with
        | last => exact hx.2 (Or.inl (by simp))
        | cast j =>
          refine hoff _ hx.1 (Or.inr ?_)
          rw [← P.range_w]
          exact ⟨j, by simp⟩
      · induction j using Fin.lastCases with
        | last => exact hx.2 (Or.inr (Or.inr (by simp [exchangedPoints, φ])))
        | cast j =>
          rcases eq_or_ne j i with rfl | hji
          · exact hx.2 (Or.inr (Or.inl (by simp [exchangedPoints, φ])))
          · exact hother _ hx.1 j hji (by simp [exchangedPoints, hji])
    have hgl : ∀ (old : Fin P.D.d → Circle → P.D.Surface) (new new' : Circle → P.D.Surface),
        (∀ a, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (old a)) →
        Pairwise (fun a b => Disjoint (range (old a)) (range (old b))) →
        (∀ a, Disjoint (range (old a)) avoid) →
        (∀ a, Disjoint ((c.coord 0).source) (range (old a))) →
        INV.IsCircleMove ((c.coord 0).source \ φ '' marks) new new' →
        IsSmoothCircleIsotopy avoid
          (Fin.cons new old : Fin (P.D.d + 1) → Circle → P.D.Surface) (Fin.cons new' old) :=
      fun old new new' hemb hpw hav hsrc' hm => by
      refine INV.IsCircleMove.glue
        (V := Fin.cons ((c.coord 0).source \ φ '' marks) fun a => range (old a)) (fun a => ?_)
        (fun a b hab => ?_) fun a => ?_
      · induction a using Fin.cases with
        | zero => simpa using hm
        | succ a => simpa using INV.isCircleMove_refl (hemb a) subset_rfl
      · induction a using Fin.cases with
        | zero => induction b using Fin.cases with
          | zero => exact absurd rfl hab
          | succ b => simpa using (hsrc' b).mono_left sdiff_subset
        | succ a => induction b using Fin.cases with
          | zero => simpa using ((hsrc' a).mono_left sdiff_subset).symm
          | succ b => simpa using hpw fun e => hab (congrArg Fin.succ e)
      · induction a using Fin.cases with
        | zero => simpa using havoid
        | succ a => simpa using hav a
    -- the old circles miss the marked points
    have hold : ∀ x, x ∈ (⋃ a, range (P.D.lower a)) ∪ (⋃ b, range (P.D.upper b)) → x ∉ avoid := by
      intro x hx
      rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · induction j using Fin.lastCases with
        | last => exact hoff _ (c.point_mem 0) (by simpa using Or.inl hx)
        | cast j =>
          exact (notMem_of_mem_offCurves (P.w_mem_offCurves j)).elim fun h1 h2 => by
            simp only [Fin.snoc_castSucc, mem_union, mem_iUnion] at hx
            rcases hx with ⟨a, ha⟩ | ⟨b, hb⟩
            · exact h1 a ha
            · exact h2 b hb
      · have hcirc : ∀ e : ℂ, ‖e‖ ≤ 16 / τ →
            φ e ∉ (⋃ a, range (P.D.lower a)) ∪ (⋃ b, range (P.D.upper b)) := fun e he h =>
          hoff _ ((c.coord 0).map_target (hs.mul_mem_target_of_le hτ hc he)) (Or.inl h)
        induction j using Fin.lastCases with
        | last =>
          exact hcirc (-I / τ) (by simp [abs_of_pos hτ]; field_simp; norm_num)
            (by simpa [exchangedPoints, φ] using hx)
        | cast j =>
          rcases eq_or_ne j i with rfl | hji
          · exact hcirc (τ * I) (by
              rw [le_div_iff₀ hτ]; simp [abs_of_pos hτ]; nlinarith)
              (by simpa [exchangedPoints, φ] using hx)
          · obtain ⟨h1, h2⟩ := notMem_of_mem_offCurves (hz j)
            simp only [exchangedPoints, Fin.snoc_castSucc, update_of_ne hji, mem_union,
              mem_iUnion] at hx
            rcases hx with ⟨a, ha⟩ | ⟨b, hb⟩
            · exact h1 a ha
            · exact h2 b hb
    have hRz : (P'.freeStabilised i hψ').z = P.exchangedPoints i c τ l := by
      simp [P', exchangedPoints, φ, update_idem, hG'.2.1, hG'.2.2]
    have hRw : range (P'.freeStabilised i hψ').D.w ∪ range (P'.freeStabilised i hψ').z = avoid := by
      rw [← (P'.freeStabilised i hψ').range_w, hRz]
      simp [avoid, P', φ, freePoint_zero, hG'.1]
    refine ⟨Diffeomorph.refl 𝓘(ℂ) _ ∞, fun j => ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [P', freePointed, φ, freePoint_zero, hG'.1]
      rfl
    · rw [hRz]
      rfl
    · rw [hRw]
      refine hgl P.D.lower (freeLower c τ l) _ P.D.lower_isSmoothEmbedding
        (fun a b h => P.D.lower_disjoint h) (fun a => disjoint_left.2 fun x hx =>
          hold x (Or.inl (mem_iUnion.2 ⟨a, hx⟩))) (fun a => disjoint_left.2 fun x hx hx' =>
          hoff x hx (Or.inl (Or.inl (mem_iUnion.2 ⟨a, hx'⟩)))) ?_
      refine hmove (-(1 / τ)) (-(1 / 2)) (S / τ) (by positivity) (by gcongr; exact hS.2.2.1)
        (by rw [abs_neg, abs_of_pos (by positivity)]) (by norm_num) ?_ _ _ ?_ ?_
      · have e1 : -(1 / τ) + S / τ * 1 = (S - 1) / τ := by ring
        have e2 : -(1 / τ) + S / τ * -1 = -((S + 1) / τ) := by ring
        have p1 : 0 < (S - 1) / τ := div_pos (by linarith [hS.1]) hτ
        have p2 : (S - 1) / τ < τ := by rw [div_lt_iff₀ hτ]; nlinarith [hS.1, hS.2.2.2]
        have p3 : 1 / τ < (S + 1) / τ := by gcongr; linarith [hS.1]
        have q1 : 0 < f (-(1 / 2) + 1) := hf0 ▸ hfs (by norm_num)
        have q2 : f (-(1 / 2) + 1) < τ := hf1 ▸ hfs (by norm_num)
        have q3 : f (-(1 / 2) + -1) < -(1 / τ) := hfm ▸ hfs (by norm_num)
        rintro m (rfl | rfl | rfl) x (rfl | rfl) <;> (try rw [e1]) <;> (try rw [e2]) <;>
          first
            | exact Or.inl ⟨by linarith, by linarith⟩
            | exact Or.inr ⟨by linarith, by linarith⟩
      · rw [range_freeLower c hs]
        simp [φ, S, lowerRadius, abs_of_pos hτ, neg_div]
        ring_nf
      · show range (BP.discCircle (fun z : ℂ => φ (G z)) (-(1 / 2))) = _
        rw [← hrange]
        norm_num
    · rw [hRw]
      refine hgl P.D.upper (freeUpper c τ l) _ P.D.upper_isSmoothEmbedding
        (fun a b h => P.D.upper_disjoint h) (fun a => disjoint_left.2 fun x hx =>
          hold x (Or.inr (mem_iUnion.2 ⟨a, hx⟩))) (fun a => disjoint_left.2 fun x hx hx' =>
          hoff x hx (Or.inl (Or.inr (mem_iUnion.2 ⟨a, hx'⟩)))) ?_
      refine hmove τ (1 / 2) S (by linarith [hS.1])
        (hS.2.2.1.trans (by rw [le_div_iff₀ hτ]; linarith)) (by rw [abs_of_pos hτ]; linarith)
        (by norm_num) ?_ _ _ ?_ ?_
      · have p1 : τ + S * -1 < 0 := by linarith [hS.2.1]
        have p2 : -(1 / τ) < τ + S * -1 := by
          have h3 : S * τ < τ * τ + 1 := by nlinarith [hS.2.2.2, hS.1, hS.2.1]
          have := (lt_div_iff₀ hτ).2 h3
          rw [show (τ * τ + 1) / τ = τ + 1 / τ by field_simp] at this
          linarith
        have q1 : τ < f (1 / 2 + 1) := hf1 ▸ hfs (by norm_num)
        have q2 : f (1 / 2 + -1) < 0 := hf0 ▸ hfs (by norm_num)
        have q3 : -(1 / τ) < f (1 / 2 + -1) := hfm ▸ hfs (by norm_num)
        rintro m (rfl | rfl | rfl) x (rfl | rfl) <;>
          first
            | exact Or.inl ⟨by linarith [hS.1], by linarith⟩
            | exact Or.inr ⟨by linarith [hS.1], by linarith⟩
      · rw [range_freeUpper c hs]
        simp [φ, S, upperRadius]
      · show range (BP.discCircle (fun z : ℂ => φ (G z)) (1 / 2)) = _
        rw [← hrange]
        norm_num
  · -- the diffeomorphism
    have := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
    set region : Set P.D.Surface :=
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i)
    set F : Set P.D.Surface := range P.D.w ∪ P.z '' {i}ᶜ
    have hF : F.Finite := (finite_range _).union (toFinite _ |>.image _)
    have hoffo : IsOpen (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) :=
      isOpen_offCurves
        (fun a => (isCompact_range (P.D.lower_isSmoothEmbedding a).contMDiff.continuous).isClosed)
        fun b => (isCompact_range (P.D.upper_isSmoothEmbedding b).contMDiff.continuous).isClosed
    have hU : IsOpen (region \ F) := hoffo.connectedComponentIn.sdiff hF.isClosed
    have hUc : IsPreconnected (region \ F) :=
      Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
        (Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; norm_num))
        hoffo.connectedComponentIn isPreconnected_connectedComponentIn
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hF
    have hsub1 : ψ '' closedBall (0 : ℂ) 2 ⊆ region \ F := by
      have hav : ∀ x ∈ ψ '' closedBall (0 : ℂ) 2, x ∉ BP.obstacles P.D (range P.z) (P.z i) :=
        fun x hx => disjoint_left.1 hψ.avoids hx
      refine fun x hx => ⟨?_, ?_⟩
      · refine (((convex_closedBall (0 : ℂ) 2).isPreconnected.image ψ
          (hψ.isDisc.contMDiffOn.continuousOn.mono hψ.subset))).subset_connectedComponentIn
          ⟨0, mem_closedBall_self zero_le_two, hψ.centre⟩ (fun y hy => ?_) hx
        have := hav y hy
        simp only [BP.obstacles, mem_union, not_or] at this
        simp only [offCurves, curveUnion, mem_compl_iff, mem_union, not_or]
        exact ⟨this.1.1.1, this.1.1.2⟩
      · rintro (hw | ⟨j, hj, hjx⟩)
        · exact hav x hx (Or.inl (Or.inr hw))
        · exact hav x hx (Or.inr ⟨⟨j, hjx⟩, fun e => by
            simp only [mem_singleton_iff] at e
            exact hzi j hj (hjx.trans e)⟩)
    have hsub2 : (fun z : ℂ => φ (G z)) '' closedBall 0 2 ⊆ region \ F := fun x hx =>
      ⟨hsub (hsrc hx), fun hxF => hxF.elim (fun hw => hoff x (hsrc hx) (Or.inr hw))
        fun ⟨j, hj, hjx⟩ => hother x (hsrc hx) j hj hjx⟩
    -- the discs of radius two as unit discs
    have hdbl : ∀ {χ : ℂ → P.D.Surface} {U : Set ℂ}, BP.IsDisc χ U →
        BP.IsDisc (fun z => χ ((2 : ℝ) • z)) ((fun z : ℂ => (2 : ℝ) • z) ⁻¹' U) := fun {χ U} h => by
      have hs : ContDiff ℝ ∞ fun z : ℂ => (2 : ℝ) • z := contDiff_id.const_smul (2 : ℝ)
      refine ⟨h.isOpen.preimage hs.continuous,
        h.contMDiffOn.comp hs.contMDiff.contMDiffOn fun _ hz => hz,
        h.injOn.comp (smul_right_injective ℂ (two_ne_zero' ℝ)).injOn fun _ hz => hz,
        fun z hz => BP.det_mfderiv_comp_pos (f := fun z : ℂ => (2 : ℝ) • z) (g := χ)
          (hs.contMDiff.mdifferentiableAt (by simp)) (h.mdifferentiableAt hz) ?_
          (h.det_pos _ hz)⟩
      have hd : fderiv ℝ (fun z : ℂ => (2 : ℝ) • z) z = (2 : ℝ) • ContinuousLinearMap.id ℝ ℂ :=
        ((hasFDerivAt_id z).const_smul (2 : ℝ)).fderiv
      refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
        (mfderiv_eq_fderiv.trans hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (2 : ℝ) • z) z = _)).symm
      show 0 < ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ).det
      rw [det_eq_im_conj_mul]
      simp
    have h12 : ∀ z ∈ closedBall (0 : ℂ) 1, (2 : ℝ) • z ∈ closedBall (0 : ℂ) 2 := fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    obtain ⟨g, hg, hgfix, hgψ⟩ := BP.exists_diffeomorph_carrying_disc hU hUc (hdbl hmI)
      (hdbl hψ.isDisc) (fun z hz => hI (h12 z hz)) (fun z hz => hψ.subset (h12 z hz))
      (fun x ⟨z, hz, e⟩ => hsub2 ⟨_, h12 z hz, e⟩) fun x ⟨z, hz, e⟩ => hsub1 ⟨_, h12 z hz, e⟩
    have hg2 : ∀ z ∈ closedBall (0 : ℂ) 2, g (φ (G z)) = ψ z := fun z hz => by
      have hh : (1 / 2 : ℝ) • z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      have := hgψ _ hh
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at this
      exact this
    have hgw : ∀ x ∈ range P.D.w, g x = x := fun x hx => hgfix x fun h => h.2 (Or.inl hx)
    have hgz : ∀ j, j ≠ i → g (P.z j) = P.z j := fun j hj =>
      hgfix _ fun h => h.2 (Or.inr ⟨j, hj, rfl⟩)
    have hfix : ∀ x ∈ (⋃ a, range (P.D.lower a)) ∪ (⋃ b, range (P.D.upper b)) ∪ range P.D.w ∪
        (range P.z \ {P.z i}), g x = x := by
      rintro x ((hx | hw) | ⟨⟨j, rfl⟩, hj⟩)
      · exact hgfix x fun h => connectedComponentIn_subset _ _ h.1 (by
          simpa [curveUnion] using hx)
      · exact hgw x hw
      · exact hgz j fun e => hj (by rw [e]; exact mem_singleton _)
    have hψ'f : BP.IsFingerDisc P.D (range P.z \ {P.z i}) (fun z : ℂ => φ (G z)) Oc :=
      { hψ'.isFingerDisc with
        finite := hψ.finite.sdiff
        avoids := disjoint_left.2 fun x hx hx' => by
          rcases hx' with (h | h) | ⟨⟨j, rfl⟩, hj⟩
          · exact hoff x (hsrc hx) (Or.inl (Or.inr h))
          · exact hoff x (hsrc hx) (Or.inr h)
          · exact hother _ (hsrc hx) j (fun e => hj (by rw [e]; exact mem_singleton _)) rfl }
    have hd : (P'.freeStabilised i hψ').D.IsPointedDiffeomorphism hψ.stabilised g :=
      hψ'f.isPointedDiffeomorphism_of_fixes hψ.isFingerDisc g hg hfix hg2
    refine ⟨g.trans e, isPointedDiffeomorphism_trans (D' := hψ.stabilised) hd he, fun j => ?_⟩
    have h0 := hg2 0 (mem_closedBall_self zero_le_two)
    have h1 := hg2 1 (by simp)
    have hm1 := hg2 (-1) (by simp)
    simp only [hG'.1, hG'.2.1, hG'.2.2] at h0 h1 hm1
    induction j using Fin.lastCases with
    | last => constructor <;> simp [P', hG'.1, hG'.2.2, h0, hm1, he0, hem]
    | cast j =>
      refine ⟨by simp [P', hgw _ (P.range_w ▸ mem_range_self j), hew], ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simp [P', hG'.2.1, h1, he1]
      · simp [P', hji, hgz j hji, hez j hji]

end LinkPointed

end FloerAnalysis.Link
