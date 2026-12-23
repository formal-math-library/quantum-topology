/-
Three waves on the Heegaard torus of `S² × S¹`.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.SphereCircleClasses
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveDiagram
import Canon.Lemmas.Surface.TorusType

/-!
# A triple-diagram of `S² × S¹`

The two circles of the diagram of `S² × S¹` with two crossings are the waves of `0` and `i`.  The
wave of `e^(iπ/6)`, the third vertex of an equilateral triangle, completes them to a triple-diagram,
in which each two circles cross twice and no three meet.

## Main definitions and results

* `FloerAnalysis.SphereCircleWaves.sphereCircle`: `S² × S¹` with a basepoint.
* `FloerAnalysis.SphereCircleWaves.isPointedTriple`: the triple-diagram.
* `FloerAnalysis.SphereCircleWaves.algebraicIntersection_curve`: the waves do not meet in homology.
* `FloerAnalysis.SphereCircleWaves.exists_mem_regions`: the eight regions.
-/

open scoped Manifold ContDiff Topology Real
open Set hiding inclusion
open Metric Module Manifold3.SphereCircle HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FloerAnalysis

namespace SphereCircleWaves

open SphereCirclePair

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- `S² × S¹` with a basepoint. -/
def sphereCircle : BasedThreeManifold :=
  haveI := FloerTheory.SphereCircleClasses.connectedSpace
  { carrier := Space
    orientation := SphereCircleModel.orientation
    basepoint := outerPoint }

/-! ### The triple-diagram -/

/-- The third vertex `e^(iπ/6)` of the triangle on `0` and `i`. -/
def vertex : ℂ := ⟨√3 / 2, 1 / 2⟩

theorem norm_vertex : ‖vertex - 0‖ = 1 ∧ ‖vertex - Complex.I‖ = 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor <;>
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp [vertex]
    nlinarith

/-- The torus off the three waves. -/
abbrev waveRegions : Set AngleTorus := offTriple (curve 0) (curve Complex.I) (curve vertex)

/-- A wave leaves the torus connected. -/
theorem isPreconnected_compl (w : ℂ) : IsPreconnected (Manifold3.circleSet (curve w))ᶜ := by
  have hc : Continuous fun q : Circle × Circle => AngleTorus.mk (q.1 * half)
      (Circle.exp (-(w.re * (q.1 : ℂ).re + w.im * (q.1 : ℂ).im)) * q.2) :=
    AngleTorus.continuous_mk (by fun_prop) (by fun_prop)
  convert ((isPreconnected_univ (α := Circle)).prod (TorusCircles.isPreconnected_circle_compl 1)
    ).image _ hc.continuousOn using 1
  ext p
  constructor
  · refine fun hp => ⟨(p.1 * half, Circle.exp (w.re * ((p.1 * half : Circle) : ℂ).re +
      w.im * ((p.1 * half : Circle) : ℂ).im) * p.2), ⟨trivial, fun h => hp ?_⟩, ?_⟩
    · refine mem_iUnion.2 ⟨0, p.1 * half, Prod.ext ?_ ?_⟩
      · show p.1 * half * half = p.1
        rw [mul_assoc, half_mul_half, mul_one]
      · show Circle.exp (-_) = p.2
        rw [Circle.exp_neg]
        exact inv_eq_of_mul_eq_one_right h
    · refine Prod.ext ?_ ?_
      · show p.1 * half * half = p.1
        rw [mul_assoc, half_mul_half, mul_one]
      · show Circle.exp (-_) * (Circle.exp _ * p.2) = p.2
        rw [Circle.exp_neg, inv_mul_cancel_left]
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩ h
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    obtain rfl : u = q.1 := mul_right_cancel (congrArg Prod.fst hu)
    exact hq (mul_left_cancel ((congrArg Prod.snd hu).symm.trans (mul_one _).symm))

/-- Two waves cross transversally. -/
theorem isTransversePair_curve {w w' : ℂ} (h : ‖w' - w‖ = 1) :
    IsTransversePair (curve w) (curve w') := fun i j s t e => by
  have h := sign_ne_zero.2 (transverse h i j s t e)
  unfold crossingSign
  revert h
  generalize SignType.sign ((starRingEnd ℂ) (velocity (curve w i) s) * velocity (curve w' j) t).im =
    σ
  cases σ <;> decide

variable {z : AngleTorus}

/-- **The triple-diagram**, for every basepoint off the three waves. -/
theorem isPointedTriple (hz : z ∈ waveRegions) :
    IsPointedTriple (curve 0) (curve Complex.I) (curve vertex) z := by
  have hI : ‖Complex.I - 0‖ = 1 := by simp
  have key : ∀ {w : ℂ}, z ∉ Manifold3.circleSet (curve w) → IsAttachingFamily (curve w) z :=
    fun hz => ⟨isSmoothEmbedding_curve _, fun i j h => absurd (Subsingleton.elim i j) h,
      isPreconnected_compl _, hz⟩
  refine ⟨Surface.isOfType_torus, key fun h => hz (.inl (.inl h)),
    key fun h => hz (.inl (.inr h)), key fun h => hz (.inr h), isTransversePair_curve hI,
    isTransversePair_curve norm_vertex.1, isTransversePair_curve norm_vertex.2,
    eq_empty_of_forall_notMem ?_⟩
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h₁
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 h₂
  obtain ⟨k, u, hu⟩ := mem_iUnion.1 h₃
  obtain rfl : t = s := mul_right_cancel (congrArg Prod.fst ht)
  obtain rfl : u = t := mul_right_cancel (congrArg Prod.fst hu)
  have hn : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  have hπ := Real.pi_gt_three
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 := congrArg Prod.snd ht
  have h2 := congrArg Prod.snd hu
  simp only [curve, AngleTorus.mk, vertex] at h1 h2
  have e1 := eq_of_exp_eq h1 (abs_lt.2 ⟨by simp; nlinarith, by simp; nlinarith⟩)
  simp at e1
  have e2 := eq_of_exp_eq h2 (abs_lt.2 ⟨by simp [e1]; nlinarith, by simp [e1]; nlinarith⟩)
  simp [e1] at e2
  rw [e1, e2] at hn
  norm_num at hn

/-- The waves do not meet in homology: their crossings come in opposite pairs. -/
theorem algebraicIntersection_curve (w w' : ℂ) (i j : Fin 1) :
    algebraicIntersection (curve w i) (curve w' j) = 0 := by
  have hs : ∀ u : Circle, crossingSign (curve w i) (curve w' j) (half * u) (half * u) =
      -crossingSign (curve w i) (curve w' j) u u := fun u => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    have h : ∀ a b : ℝ, ((starRingEnd ℂ) (1 + (a : ℂ) * Complex.I) *
        (1 + (b : ℂ) * Complex.I)).im = b - a := fun a b => by simp; ring
    rw [crossingSign, crossingSign, ← Circle.exp_add, velocity_curve, velocity_curve,
      velocity_curve, velocity_curve, h, h, add_comm π, Real.sin_add_pi, Real.cos_add_pi,
      ← SignType.coe_neg, ← Left.sign_neg]
    congr 2
    ring
  have he : ∀ v : ℂ, ∀ k : Fin 1, ∀ u, curve v k (half * u) =
      AngleTorus.mk (half * (curve v k u).1) (curve v k u).2⁻¹ := fun v k u => by
    refine Prod.ext (mul_assoc _ _ _) ?_
    show Circle.exp _ = (Circle.exp _)⁻¹
    rw [← Circle.exp_neg, Circle.coe_mul, coe_half]
    congr 1
    simp
    ring
  have hm : MapsTo (fun p : Circle × Circle => (half * p.1, half * p.2))
      {p | curve w i p.1 = curve w' j p.2} {p | curve w i p.1 = curve w' j p.2} := fun p hp => by
    show curve w i (half * p.1) = curve w' j (half * p.2)
    rw [he, he, show curve w i p.1 = curve w' j p.2 from hp]
  have hh : ∀ p : Circle × Circle, (half * (half * p.1), half * (half * p.2)) = p := fun p => by
    rw [← mul_assoc, ← mul_assoc, half_mul_half, one_mul, one_mul]
  have h := finsum_mem_eq_of_bijOn (f := fun p => crossingSign (curve w i) (curve w' j) p.1 p.2)
    (g := fun p => -crossingSign (curve w i) (curve w' j) p.1 p.2) _
    ⟨hm, fun p _ q _ e => Prod.ext (mul_left_cancel (congrArg Prod.fst e))
      (mul_left_cancel (congrArg Prod.snd e)), fun p hp => ⟨_, hm hp, hh p⟩⟩ fun p hp => by
    have e : p.1 = p.2 := mul_right_cancel (congrArg Prod.fst (show curve w i p.1 = _ from hp))
    rw [← e, hs, neg_neg]
  simp only [finsum_neg_distrib] at h
  exact self_eq_neg.1 h

/-! ### The regions -/

/-- The function with the jumps `l`, `m` and `n` across the three waves. -/
abbrev level (l m n : ℤ) (p : AngleTorus) : ℤ :=
  l * under 0 (inclusion p) + m * under Complex.I (inclusion p) + n * under vertex (inclusion p)

/-- The point of the torus that lies in `S² × S¹` at the angle `t` over the point `s` of the
equator.  The inclusion of the torus inverts the second coordinate. -/
abbrev place (s t : ℝ) : AngleTorus := AngleTorus.mk (Circle.exp s * half) (Circle.exp t)⁻¹

theorem inclusion_place (s t : ℝ) : inclusion (place s t) = point s t := by
  show equator (Circle.exp t)⁻¹⁻¹ (Circle.exp s * half * half) = _
  rw [inv_inv, mul_assoc, half_mul_half, mul_one]

/-- The place of a point of the torus with respect to the three waves. -/
theorem place_mem_regions {s t : ℝ} (hl : -π < t) (hu : t ≤ π) {i j k : Bool}
    (h₁ : if i then t < 0 else 0 < t) (h₂ : if j then t < Real.sin s else Real.sin s < t)
    (h₃ : if k then t < √3 / 2 * Real.cos s + 1 / 2 * Real.sin s
      else √3 / 2 * Real.cos s + 1 / 2 * Real.sin s < t) :
    place s t ∈ waveRegions ∧ ∀ l m n,
      level l m n (place s t) =
        (if i then l else 0) + (if j then m else 0) + if k then n else 0 := by
  have hπ := Real.pi_gt_three
  have ht : ∀ w : ℂ, tilt w (point s t) =
      w.re * Real.cos s + w.im * Real.sin s := fun w => by
    rw [tilt_equator, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have ha : Complex.arg (point s t).2 = t := Circle.arg_exp hl hu
  have hw : ∀ w : ℂ, ‖w‖ ≤ 1 → t ≠ w.re * Real.cos s + w.im * Real.sin s →
      place s t ∉ Manifold3.circleSet (curve w) := fun w hw hne h => by
    have h' := mem_image_of_mem inclusion h
    rw [← Manifold3.circleSet_comp, inclusion_place,
      show (fun i => inclusion ∘ curve w i) = wave w from funext (inclusion_comp_curve w),
      mem_wave (equator_mem _ _)] at h'
    have := abs_le.1 (abs_tilt_le hw (point s t))
    rw [ht] at h' this
    exact hne (eq_of_exp_eq h' (abs_lt.2 ⟨by linarith, by linarith⟩))
  refine ⟨?_, fun l m n => ?_⟩
  · rintro ((h | h) | h)
    · exact hw 0 (by simp) (by cases i <;> simp at h₁ ⊢ <;> linarith) h
    · exact hw Complex.I (by simp) (by cases j <;> simp at h₂ ⊢ <;> linarith) h
    · exact hw vertex (by simpa using norm_vertex.1.le)
        (by cases k <;> simp only [vertex] <;> simp at h₃ ⊢ <;> linarith) h
  · have hu : ∀ (w : ℂ) (b : Bool) (r : ℤ), (if b then t < w.re * Real.cos s + w.im * Real.sin s
        else w.re * Real.cos s + w.im * Real.sin s < t) →
        r * under w (inclusion (place s t)) = if b then r else 0 := fun w b r h => by
      rw [inclusion_place]
      cases b
      · simp only [under, ha, ht]
        rw [if_neg (not_lt.2 (le_of_lt (by simpa using h))), mul_zero, if_neg Bool.false_ne_true]
      · simp only [under, ha, ht]
        rw [if_pos (by simpa using h), mul_one, if_pos trivial]
    rw [level, hu 0 i l (by simpa using h₁), hu Complex.I j m (by simpa using h₂), hu vertex k n h₃]

/-- **The regions** of the three waves: they lie over and under the waves in all ways. -/
theorem exists_mem_regions (i j k : Bool) : ∃ p ∈ waveRegions, ∀ l m n, level l m n p =
    (if i then l else 0) + (if j then m else 0) + if k then n else 0 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3'' : 1 < √3 := by nlinarith
  have hπ := Real.pi_gt_three
  suffices h : ∃ s t : ℝ, (-π < t ∧ t ≤ π) ∧ (if i then t < 0 else 0 < t) ∧
      (if j then t < Real.sin s else Real.sin s < t) ∧
      if k then t < √3 / 2 * Real.cos s + 1 / 2 * Real.sin s
        else √3 / 2 * Real.cos s + 1 / 2 * Real.sin s < t by
    obtain ⟨s, t, ht, h₁, h₂, h₃⟩ := h
    exact ⟨_, place_mem_regions ht.1 ht.2 h₁ h₂ h₃⟩
  cases i <;> cases j <;> cases k
  · exact ⟨0, π, ⟨by linarith, le_rfl⟩, by simpa using Real.pi_pos, by simpa using Real.pi_pos,
      by simp; nlinarith⟩
  · exact ⟨0, 1 / 2, ⟨by linarith, by linarith⟩, by simp, by simp, by simp; nlinarith⟩
  · exact ⟨π / 2, 3 / 4, ⟨by linarith, by linarith⟩, by simp, by simp; norm_num, by simp; norm_num⟩
  · exact ⟨π / 2, 1 / 4, ⟨by linarith, by linarith⟩, by simp, by simp; norm_num, by simp; norm_num⟩
  · exact ⟨-(π / 2), -(1 / 4), ⟨by linarith, by linarith⟩, by simp, by simp; norm_num,
      by simp; norm_num⟩
  · exact ⟨-(π / 2), -(3 / 4), ⟨by linarith, by linarith⟩, by simp, by simp; norm_num,
      by simp; norm_num⟩
  · exact ⟨π, -(1 / 2), ⟨by linarith, by linarith⟩, by simp, by simp, by simp; nlinarith⟩
  · exact ⟨0, -2, ⟨by linarith, by linarith⟩, by simp, by simp, by simp; nlinarith⟩

/-- A point over (`false`) or under (`true`) each of the three waves. -/
def regionPoint (i j k : Bool) : AngleTorus :=
  (exists_mem_regions i j k).choose

theorem regionPoint_mem (i j k : Bool) : regionPoint i j k ∈ waveRegions :=
  (exists_mem_regions i j k).choose_spec.1

theorem level_regionPoint (i j k : Bool) (l m n : ℤ) : level l m n (regionPoint i j k) =
    (if i then l else 0) + (if j then m else 0) + if k then n else 0 :=
  (exists_mem_regions i j k).choose_spec.2 l m n

/-- A function with jumps takes on the regions its eight values. -/
theorem exists_mem_regions_iff {l m n : ℤ} {Q : ℤ → Prop} :
    (∃ p ∈ waveRegions, Q (level l m n p)) ↔
    ∃ i j k : Bool, Q ((if i then l else 0) + (if j then m else 0) + if k then n else 0) := by
  constructor
  · rintro ⟨p, -, hp⟩
    refine ⟨decide (Complex.arg (inclusion p).2 < tilt 0 (inclusion p)),
      decide (Complex.arg (inclusion p).2 < tilt Complex.I (inclusion p)),
      decide (Complex.arg (inclusion p).2 < tilt vertex (inclusion p)), ?_⟩
    simpa only [level, under, decide_eq_true_eq, mul_ite, mul_one, mul_zero] using hp
  · rintro ⟨i, j, k, h⟩
    obtain ⟨p, hp, e⟩ := exists_mem_regions i j k
    exact ⟨p, hp, e l m n ▸ h⟩

end SphereCircleWaves

end FloerAnalysis
