/-
The turns of a function of the plane around an equilateral triangle, and the class of a twist.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.EulerStructure.DifferenceClass.SphereCocycle
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.Topology.TwistPairing
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Turns around a triangle

A function of the plane without zeros off the origin turns as often along the edges of a triangle
around the origin as along a small circle.  So the cochains of a field of the plane and of its twist
about the origin differ by one on a triangle around the disc of the twist.

## Main definitions

* `SpinorCocycle.discTriangle`: an equilateral triangle around the closed unit disc.

## Main results

* `SpinorCocycle.singularCoboundary_factorCochain_discTriangle`: the turns along the edges.
* `SpinorCocycle.cochain_sub_discTriangle`: the class of the twist.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology SingularSimplex PoleDegree
  EulerVect FloerAnalysis.SpinClass
open scoped Real

noncomputable section

namespace SpinorCocycle

/-- A function without zeros on a punctured disc has a logarithm in polar coordinates, which grows
by the turns. -/
theorem exists_log_punctured {q : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hq : ContinuousOn q (closedBall 0 ρ \ {0})) (h0 : ∀ z ∈ closedBall (0 : ℂ) ρ \ {0}, q z ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) {n : ℤ} (hn : Winds (fun θ => q (r * rim θ)) n) :
    ∃ L : ℂ → ℂ, Continuous L ∧
      (∀ w, w.re ≤ Real.log ρ → Complex.exp (L w) = q (Complex.exp w)) ∧
      ∀ w, L (w + 2 * π * Complex.I) = L w + n * (2 * π * Complex.I) := by
  let E : ℂ → ℂ := fun w => Complex.exp (((min w.re (Real.log ρ) : ℝ) : ℂ) + w.im * Complex.I)
  have hEc : Continuous E := by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (Complex.continuous_re.min continuous_const)).add ?_)
    fun_prop
  have hE : ∀ w, E w ∈ closedBall (0 : ℂ) ρ \ {0} := fun w => by
    refine ⟨mem_closedBall_zero_iff.2 ?_, Complex.exp_ne_zero _⟩
    rw [Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log hρ)
  have hEe : ∀ w : ℂ, w.re ≤ Real.log ρ → E w = Complex.exp w := fun w hw => by
    show Complex.exp _ = _
    rw [min_eq_left hw, Complex.re_add_im]
  obtain ⟨L, hL, hLe⟩ := CircleLog.exists_continuous_log (fun w => q (E w))
    (hq.comp_continuous hEc hE) fun w => h0 _ (hE w)
  have hlog : Real.log r ≤ Real.log ρ := Real.log_le_log hr hrρ
  refine ⟨L, hL, fun w hw => by rw [hLe, hEe w hw], fun w => ?_⟩
  have hper : ∀ w, E (w + 2 * π * Complex.I) = E w := fun w => by
    show Complex.exp _ = Complex.exp _
    have h1 : (w + 2 * π * Complex.I).re = w.re := by simp
    have h2 : (w + 2 * π * Complex.I).im = w.im + 2 * π := by simp
    rw [h1, h2]
    push_cast
    rw [add_mul, ← add_assoc, Complex.exp_add _ (2 * π * Complex.I), Complex.exp_two_pi_mul_I,
      mul_one]
  have key := congrFun (Complex.eq_of_forall_exp_eq_exp
    (hL.comp (continuous_add_const (2 * π * Complex.I)))
    (hL.add (continuous_const (y := L (Real.log r + 2 * π * Complex.I) - L (Real.log r))))
    (fun y => by
      show Complex.exp (L (y + 2 * π * Complex.I)) = Complex.exp (L y + _)
      rw [Complex.exp_add, Complex.exp_sub, hLe, hLe, hLe, hLe, hper, hper, div_self (h0 _ (hE _)),
        mul_one]) (x₀ := (Real.log r : ℂ)) (by simp)) w
  refine key.trans (congrArg (L w + ·) ?_)
  obtain ⟨l, hl, hle, hln⟩ := hn
  have e := log_sub_eq (ℓ := fun θ : ℝ => L (Real.log r + θ * Complex.I)) (hL.comp (by fun_prop)) hl
    (fun θ => by
      rw [hLe, hle, hEe _ (by simpa using hlog), Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log hr]
      rfl) (2 * π)
  rw [hln] at e
  simpa using e

/-- A segment between two points of a circle in polar coordinates. -/
theorem exists_polar_seg {ρ : ℝ} {w : ℂ} (hw : w.re = Real.log ρ) {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) :
    ∃ l : stdSimplex ℝ (Fin 2) → ℂ, Continuous l ∧ (∀ s, (l s).re ≤ Real.log ρ) ∧
      (∀ s, toMap (seg (ContinuousMap.id ℂ) (Complex.exp w)
        (Complex.exp (w + φ * Complex.I))) s = Complex.exp (l s)) ∧
      l (stdSimplex.vertex 0) = w ∧ l (stdSimplex.vertex 1) = w + φ * Complex.I := by
  set c : ℂ := Complex.exp (φ * Complex.I) with hc
  have hlogc : Complex.log c = φ * Complex.I :=
    Complex.log_exp (by simpa using hφ.1) (by simpa using hφ.2.le)
  have hcs : c ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [← Complex.log_im, hlogc]
    simpa using hφ.2.ne
  -- the points of the segment divided by its start
  let d : stdSimplex ℝ (Fin 2) → ℂ := fun s => (1 - (s 1 : ℝ)) • (1 : ℂ) + (s 1 : ℝ) • c
  have hs1 : Continuous fun s : stdSimplex ℝ (Fin 2) => s 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have hdc : Continuous d :=
    ((continuous_const.sub hs1).smul continuous_const).add (hs1.smul continuous_const)
  have hds : ∀ s, d s ∈ Complex.slitPlane := fun s =>
    Complex.starConvex_one_slitPlane hcs (sub_nonneg.2 (stdSimplex.le_one s 1))
      (stdSimplex.zero_le s 1) (by ring)
  have hn : ∀ s, ‖d s‖ ≤ 1 := fun s => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_one, hc, Complex.norm_exp_ofReal_mul_I,
      Real.norm_of_nonneg (sub_nonneg.2 (stdSimplex.le_one s 1)),
      Real.norm_of_nonneg (stdSimplex.zero_le s 1)]
    linarith
  refine ⟨fun s => w + Complex.log (d s), continuous_const.add (hdc.clog hds), fun s => ?_,
    fun s => ?_, by simp [d, stdSimplex.vertex], by simp [d, stdSimplex.vertex, hlogc]⟩
  · rw [Complex.add_re, hw, Complex.log_re]
    have := Real.log_nonpos (norm_nonneg _) (hn s)
    linarith
  · rw [seg, affineSimplex, toMap_ofMap]
    show affine _ s = _
    rw [affine_pair, Complex.exp_add, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero (hds s))]
    simp only [d, Complex.real_smul]
    ring

/-- The turns of a function along a segment between two points of a circle. -/
theorem cast_factorCochain_seg {q L : ℂ → ℂ} {ρ : ℝ} (hL : Continuous L)
    (hLe : ∀ w, w.re ≤ Real.log ρ → Complex.exp (L w) = q (Complex.exp w)) {w : ℂ}
    (hw : w.re = Real.log ρ) {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) :
    (factorCochain q (seg (ContinuousMap.id ℂ) (Complex.exp w)
        (Complex.exp (w + φ * Complex.I))) : ℝ) =
      ((L (w + φ * Complex.I)).im - (L w).im) / (2 * π) -
        (Complex.arg (q (Complex.exp (w + φ * Complex.I))) / (2 * π) -
          Complex.arg (q (Complex.exp w)) / (2 * π)) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  obtain ⟨l, hl, hlr, hle, hl0, hl1⟩ := exists_polar_seg hw hφ
  have he : ∀ s, Complex.exp (L (l s)) = (q ∘ toMap (seg (ContinuousMap.id ℂ) (Complex.exp w)
      (Complex.exp (w + φ * Complex.I)))) s := fun s => by
    rw [Function.comp_apply, hle, hLe _ (hlr s)]
  rw [cast_factorCochain ((Complex.continuous_exp.comp (hL.comp hl)).congr he)
    fun s => (he s).symm.trans_ne (Complex.exp_ne_zero _), logTurn_eq (hL.comp hl) he, hle, hle]
  simp only [Function.comp_apply, hl0, hl1]

/-- The corners of an equilateral triangle around the closed unit disc. -/
def corner : Fin 3 → ℂ := ![4, ⟨-2, 2 * √3⟩, ⟨-2, -(2 * √3)⟩]

/-- An equilateral triangle around the closed unit disc. -/
def discTriangle : (TopCat.toSSet.obj (TopCat.of ℂ)) _⦋2⦌ :=
  tri (ContinuousMap.id ℂ) (corner 0) (corner 1) (corner 2)

/-- The polar coordinates of the corners. -/
theorem corner_eq (k : Fin 3) :
    corner k = Complex.exp ((Real.log 4 : ℂ) + ((k : ℕ) * (2 * π / 3) : ℝ) * Complex.I) := by
  have h4 : Complex.exp (Real.log 4 : ℂ) = 4 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hc : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc' : Real.cos (2 * (2 * π / 3)) = -(1 / 2) := by
    rw [Real.cos_two_mul, hc]
    norm_num
  have hs' : Real.sin (2 * (2 * π / 3)) = -(√3 / 2) := by
    rw [Real.sin_two_mul, hc, hs]
    ring
  rw [Complex.exp_add, h4, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  fin_cases k
  · simp [corner]
  · simp only [corner, Nat.cast_one, one_mul, hc, hs]
    apply Complex.ext <;> simp <;> ring
  · simp only [corner, Nat.cast_ofNat, hc', hs']
    apply Complex.ext <;> simp <;> ring

/-- **The turns around the triangle** are those around a small circle. -/
theorem singularCoboundary_factorCochain_discTriangle {q : ℂ → ℂ}
    (hq : ContinuousOn q (closedBall 0 4 \ {0})) (h0 : ∀ z ∈ closedBall (0 : ℂ) 4 \ {0}, q z ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 4) {n : ℤ} (hn : Winds (fun θ => q (r * rim θ)) n) :
    singularCoboundary ℤ ℂ ℤ 1 (factorCochain q) discTriangle = n := by
  obtain ⟨L, hL, hLe, hLp⟩ := exists_log_punctured (by norm_num) hq h0 hr hr4 hn
  let w : ℝ → ℂ := fun a => (Real.log 4 : ℂ) + ((a * (2 * π / 3) : ℝ) : ℂ) * Complex.I
  have hw : ∀ a, (w a).re = Real.log 4 := fun a => by
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have hπ := Real.pi_pos
  have hadd : ∀ a b, w a + ((b * (2 * π / 3) : ℝ) : ℂ) * Complex.I = w (a + b) := fun a b => by
    simp only [w]
    push_cast
    ring
  have key : ∀ a b, b = 1 ∨ b = -1 → (factorCochain q (seg (ContinuousMap.id ℂ)
      (Complex.exp (w a)) (Complex.exp (w (a + b)))) : ℝ) =
      ((L (w (a + b))).im - (L (w a)).im) / (2 * π) -
        (Complex.arg (q (Complex.exp (w (a + b)))) / (2 * π) -
          Complex.arg (q (Complex.exp (w a))) / (2 * π)) := fun a b hb => by
    rw [← hadd]
    refine cast_factorCochain_seg hL hLe (hw a) ?_
    rcases hb with rfl | rfl <;> constructor <;> linarith
  have hp : w 2 = w (0 + -1) + 2 * π * Complex.I := by
    simp only [w]
    push_cast
    ring
  have hc : ∀ k : Fin 3, corner k = Complex.exp (w (k : ℕ)) := corner_eq
  have h2 : corner 2 = Complex.exp (w (0 + -1)) := by
    rw [hc, show ((2 : Fin 3) : ℕ) = 2 from rfl, Nat.cast_ofNat, hp, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  apply Int.cast_injective (α := ℝ)
  rw [singularCoboundary_one_apply]
  have e0 := key 1 1 (Or.inl rfl)
  have e1 := key 0 (-1) (Or.inr rfl)
  have e2 := key 0 1 (Or.inl rfl)
  have d0 : (TopCat.toSSet.obj (TopCat.of ℂ)).δ 0 discTriangle = seg (ContinuousMap.id ℂ)
      (Complex.exp (w 1)) (Complex.exp (w (1 + 1))) := by
    rw [discTriangle, δ_zero_tri, hc, hc]
    norm_num
  have d1 : (TopCat.toSSet.obj (TopCat.of ℂ)).δ 1 discTriangle = seg (ContinuousMap.id ℂ)
      (Complex.exp (w 0)) (Complex.exp (w (0 + -1))) := by
    rw [discTriangle, δ_one_tri, h2, hc]
    norm_num
  have d2 : (TopCat.toSSet.obj (TopCat.of ℂ)).δ 2 discTriangle = seg (ContinuousMap.id ℂ)
      (Complex.exp (w 0)) (Complex.exp (w (0 + 1))) := by
    rw [discTriangle, δ_two_tri, hc, hc]
    norm_num
  have hL2 : (L (w (1 + 1))).im = (L (w (0 + -1))).im + n * (2 * π) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, hp, hLp]
    simp
  have hq2 : q (Complex.exp (w (1 + 1))) = q (Complex.exp (w (0 + -1))) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, hp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hL2, hq2] at e0
  rw [zero_add] at e2
  simp only [d0, d1, d2, zero_add (1 : ℝ), Int.cast_add, Int.cast_sub, e0, e1, e2]
  field_simp
  ring

/-- The triangle lies in a disc. -/
theorem toMap_discTriangle_mem (t : stdSimplex ℝ (Fin 3)) :
    toMap discTriangle t ∈ closedBall (0 : ℂ) 4 := by
  have hc : ∀ k, corner k ∈ closedBall (0 : ℂ) 4 := fun k => by
    rw [mem_closedBall_zero_iff, corner_eq, Complex.exp_add, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  rw [discTriangle, tri, affineSimplex, toMap_ofMap]
  exact (convex_closedBall (0 : ℂ) 4).sum_mem (fun i _ => stdSimplex.zero_le t i)
    (stdSimplex.sum_eq_one t) fun i _ => by fin_cases i <;> exact hc _

/-- The edges of the triangle are off the closed unit disc. -/
theorem two_le_norm_toMap_discTriangle {t : stdSimplex ℝ (Fin 3)} {i : Fin 3} (hi : t i = 0) :
    2 ≤ ‖toMap discTriangle t‖ := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at ht
  have key : ∀ (z : ℂ) (a b : ℝ), a ^ 2 + b ^ 2 = 1 → a * z.re + b * z.im = 2 → 2 ≤ ‖z‖ := by
    intro z a b h1 h2
    rw [Complex.norm_def]
    refine Real.le_sqrt_of_sq_le ?_
    rw [Complex.normSq_apply, ← h2]
    nlinarith [sq_nonneg (a * z.im - b * z.re)]
  rw [discTriangle, tri, affineSimplex, toMap_ofMap]
  show 2 ≤ ‖affine _ t‖
  fin_cases i
  · refine key _ (-1) 0 (by norm_num) ?_
    simp [affine_apply, Fin.sum_univ_three, corner]
    simp at hi
    linear_combination -6 * hi + 2 * ht
  · refine key _ (1 / 2) (-(√3 / 2)) (by linear_combination h3 / 4) ?_
    simp [affine_apply, Fin.sum_univ_three, corner]
    simp at hi
    linear_combination (t 2 - t 1) * h3 - 6 * hi + 2 * ht
  · refine key _ (1 / 2) (√3 / 2) (by linear_combination h3 / 4) ?_
    simp [affine_apply, Fin.sum_univ_three, corner]
    simp at hi
    linear_combination (t 1 - t 2) * h3 - 6 * hi + 2 * ht

/-- The turns of a lift only depend on the map on the simplex. -/
theorem liftCochain_congr {X : Type*} [TopologicalSpace X] {G G' : C(X, ℝ × ℂ)} (s : X → ℂ × ℂ)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌} (h : ∀ t, G (toMap σ t) = G' (toMap σ t)) :
    liftCochain G s σ = liftCochain G' s σ := by
  have e : G.comp (toMap σ) = G'.comp (toMap σ) := ContinuousMap.ext h
  simp only [liftCochain, realTurn, argAt, e, h]

/-- A map without zeros of the disc lifts to spinors. -/
theorem exists_isLift_closedBall {G : C(ℂ, ℝ × ℂ)} (h0 : ∀ z, G z ≠ 0) (ρ : ℝ) :
    ∃ s, IsLift G s (closedBall 0 ρ) := by
  obtain ⟨s, hs, hsx, -⟩ := exists_lift_rel (isCompact_closedBall (0 : ℂ) ρ)
    (f := fun p => G ((1 - p.1) • p.2)) (G.continuous.comp (by fun_prop)).continuousOn
    (fun p _ => h0 _) (s₁ := fun _ => spinorAt (G 0)) continuousOn_const fun x _ => by
      simp only [sub_self, zero_smul]
      exact ⟨isSpinor_spinorAt _, spinorAt_ne_zero _⟩
  exact ⟨s, hs, fun x hx => ⟨h0 x, by simpa using hsx x hx⟩⟩

/-- **The class of a twist.**  The cochains of a field of the plane and of its twist about the
origin differ by one on a triangle around the disc of the twist. -/
theorem cochain_sub_discTriangle {A : ℂ → ℝ × ℂ →ₗ[ℝ] ℝ × ℂ}
    (hAc : ∀ v, ContinuousOn (fun w => A w v) (closedBall 0 1))
    (hAi : ∀ w, Function.Injective (A w))
    (hAp : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < det₃ (A w (1, 0)) (A w (0, 1)) (A w (0, Complex.I)))
    {G G' : C(ℂ, ℝ × ℂ)} (h0 : ∀ z, G z ≠ 0) (h0' : ∀ z, G' z ≠ 0)
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, G z = A z (-1, 0))
    (hG' : ∀ z ∈ closedBall (0 : ℂ) 1, G' z = A z (twistVector z))
    (heq : ∀ z, 1 ≤ ‖z‖ → G z = G' z) :
    cochain G' discTriangle - cochain G discTriangle = 1 := by
  obtain ⟨s, hs⟩ := exists_isLift_closedBall h0 4
  obtain ⟨s', hs'⟩ := exists_isLift_closedBall h0' 4
  have h14 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  set S : Set ℂ := closedBall 0 4 ∩ {z | 1 ≤ ‖z‖}
  have hsS : IsLift G' s S := ⟨hs.continuousOn.mono inter_subset_left, fun x hx => by
    have := hs.lifts x hx.1
    rwa [heq x hx.2] at this⟩
  -- the factor of the lifts
  set q : ℂ → ℂ := fun z => spinorFactor (s z) (s' z) with hq
  have hqc : ContinuousOn q (closedBall 0 4) :=
    continuousOn_spinorFactor hs.continuousOn hs'.continuousOn fun x hx => (hs.lifts x hx).2.2
  have hd : ∀ z ∈ closedBall (0 : ℂ) 4, 0 < Complex.normSq (s z).1 + Complex.normSq (s z).2 :=
    fun z hz => by
      refine lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        fun e => sum_conj_ne_zero (hs.lifts z hz).2.2 ?_
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← e, Complex.ofReal_zero]
  have hqp : ∀ z, q z = pairing (s z) (s' z) *
      (((Complex.normSq (s z).1 + Complex.normSq (s z).2)⁻¹ : ℝ) : ℂ) := fun z => by
    simp only [hq, spinorFactor, pairing, div_eq_mul_inv, Complex.mul_conj]
    push_cast
    rfl
  have hq0 : ∀ z ∈ closedBall (0 : ℂ) 4 \ {0}, q z ≠ 0 := fun z hz => by
    by_cases h1 : ‖z‖ ≤ 1
    · have hz1 := mem_closedBall_zero_iff.2 h1
      have h := (hs.lifts z hz.1).2
      have h' := (hs'.lifts z hz.1).2
      rw [hG z hz1] at h
      rw [hG' z hz1] at h'
      rw [hqp]
      exact mul_ne_zero (pairing_twist_ne_zero (hAi z) h1 hz.2 h.1 h.2 h'.1 h'.2)
        (Complex.ofReal_ne_zero.2 (inv_ne_zero (hd z hz.1).ne'))
    · have hzS : z ∈ S := ⟨hz.1, (not_le.1 h1).le⟩
      exact spinorFactor_ne_zero (h0' z) (hsS.lifts z hzS).2.1 (hsS.lifts z hzS).2.2
        (hs'.lifts z hz.1).2.1 (hs'.lifts z hz.1).2.2
  have hw : Winds (fun θ => q (((1 / 2 : ℝ) : ℂ) * rim θ)) 1 := by
    have hm : ∀ θ, ((1 / 2 : ℝ) : ℂ) * rim θ ∈ closedBall (0 : ℂ) 4 := fun θ => by
      rw [mem_closedBall_zero_iff, norm_mul, norm_rim, Complex.norm_real]
      norm_num
    have hp := winds_pairing_twist hAc hAi hAp (hs.continuousOn.mono h14)
      (hs'.continuousOn.mono h14) (G'.continuous.continuousOn) hG'
      (fun w hw => hG w hw ▸ (hs.lifts w (h14 hw)).2) (fun w hw => (hs'.lifts w (h14 hw)).2)
      (r := 1 / 2) (by constructor <;> norm_num)
    have hr : Continuous fun θ : ℝ => ((1 / 2 : ℝ) : ℂ) * rim θ :=
      continuous_const.mul continuous_rim
    have hc := hs.continuousOn.comp_continuous hr hm
    have hpos := winds_of_pos (g := fun θ => (Complex.normSq (s (((1 / 2 : ℝ) : ℂ) * rim θ)).1 +
        Complex.normSq (s (((1 / 2 : ℝ) : ℂ) * rim θ)).2)⁻¹)
      (((Complex.continuous_normSq.comp hc.fst).add
        (Complex.continuous_normSq.comp hc.snd)).inv₀ fun θ => (hd _ (hm θ)).ne')
      (fun θ => inv_pos.2 (hd _ (hm θ))) (by rw [rim_two_pi])
    simpa only [hqp, add_zero] using hp.mul hpos
  obtain ⟨k, hk⟩ := exists_liftCochain_sub hsS (hs'.mono inter_subset_left)
  rw [← singularCoboundary_liftCochain hs' toMap_discTriangle_mem,
    ← singularCoboundary_liftCochain hs toMap_discTriangle_mem,
    ← singularCoboundary_factorCochain_discTriangle (hqc.mono sdiff_subset) hq0 (by norm_num)
      (by norm_num) hw]
  have hS : ∀ (i : Fin 3) (t : stdSimplex ℝ (Fin 2)),
      toMap ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i discTriangle) t ∈ S := fun i t => by
    rw [toMap_δ_eq]
    exact ⟨toMap_discTriangle_mem _, one_le_two.trans
      (two_le_norm_toMap_discTriangle (stdFace_apply_self i t))⟩
  have hf : ∀ i : Fin 3, liftCochain G' s' ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i discTriangle) -
      liftCochain G s ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i discTriangle) =
      factorCochain q ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i discTriangle) +
        (k (toMap ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i discTriangle) (stdSimplex.vertex 1)) -
          k (toMap ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i discTriangle) (stdSimplex.vertex 0))) :=
    fun i => by rw [liftCochain_congr s fun t => heq _ (hS i t).2, hk _ (hS i)]
  have hv : ∀ P Q : ℂ, toMap (seg (ContinuousMap.id ℂ) P Q) (stdSimplex.vertex 0) = P ∧
      toMap (seg (ContinuousMap.id ℂ) P Q) (stdSimplex.vertex 1) = Q := fun P Q => by
    rw [seg, affineSimplex, toMap_ofMap]
    constructor <;> simp [affine_apply, stdSimplex.vertex]
  have f0 := hf 0
  have f1 := hf 1
  have f2 := hf 2
  simp only [discTriangle, δ_zero_tri, δ_one_tri, δ_two_tri, hv] at f0 f1 f2
  simp only [singularCoboundary_one_apply, discTriangle, δ_zero_tri, δ_one_tri, δ_two_tri]
  linarith

end SpinorCocycle
