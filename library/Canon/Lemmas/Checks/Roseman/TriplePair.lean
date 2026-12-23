/-
The triple pair occurs: a sphere slides over the circle in which two others meet.
-/
import Canon.Lemmas.Checks.Roseman.Ellipsoids

/-!
# The triple pair

Three unit spheres whose centres lie on a unit circle have one common point, at which they are not
in general position.  When one of them slides, a pair of triple points appears there.

## Main results

* `Checks.Roseman.isRosemanMove_triplePair`
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The last coordinate of the moving centre, up to sign. -/
def drop (s : ℝ) : ℝ := 7 / 10 + s / 5

/-- The centres of the three spheres. -/
def tripleCentre (s : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![0, -(3 / 5), -drop s]]

/-- The coefficient of the coordinates of three-space at the triple pair. -/
def tripleCoeff (p : ℝ × E3) : ℝ := (8 / 5 + drop p.1) / (1 - (p.2 1 + p.2 2) / 2)

/-- The coordinates of three-space at the triple pair. -/
def tripleChart (p : ℝ × E3) : E3 :=
  !₂[p.2 0 * √(tripleCoeff p),
    (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 2) * (drop p.1 + tripleCoeff p * p.2 2 / 2),
    (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 1) * (3 / 5 + tripleCoeff p * p.2 1 / 2)]

/-- The three spheres are in general position except at the event. -/
theorem areGeneric_triplePair {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : E3}
    (hy : s ≠ 1 / 2 ∨ y ≠ 0) : AreGeneric (fun _ => ![1, 1, 1]) (tripleCentre s) y where
  double i j hij hi hj := by
    have hc : 7 / 10 ≤ drop s ∧ drop s ≤ 9 / 10 := by
      simp only [drop]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    all_goals
      refine cross₃_ne_zero_of_unit hi hj ?_ ?_ <;> simp [tripleCentre] <;> nlinarith
  triple i j k hij hjk hi hj hk h0 := by
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by omega
    simp [OnEllipsoid, tripleCentre, det₃, Matrix.det_fin_three, ellipsoidNormal] at hi hj hk h0
    have hc : 7 / 10 ≤ drop s := by
      simp only [drop]
      linarith [hs.1]
    have y0 : y 0 = 0 := by
      have : y 0 * (8 / 5 + drop s) = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    have y2 : y 2 = y 1 := by linear_combination (hi - hj) / 2
    rw [y0, y2] at hi hk
    have h1 : y 1 * (y 1 - 1) = 0 := by linear_combination hi / 2
    rcases mul_eq_zero.1 h1 with y1 | y1
    · rw [y1] at hk
      have h2 : drop s = 4 / 5 := by nlinarith
      refine hy.elim (fun e => e ?_) fun e => e ?_
      · simp only [drop] at h2
        linarith
      · ext i
        fin_cases i
        · exact y0
        · exact y1
        · exact y2.trans y1
    · rw [show y 1 = 1 by linarith] at hk
      nlinarith
  no_quadruple i j k l hij hjk hkl := by omega

/-- The height of the moving centre is a smooth function of the time. -/
theorem contDiff_drop : ContDiff ℝ ∞ drop := by
  unfold drop
  fun_prop

/-- The height of the moving centre at the event. -/
theorem drop_half : drop 2⁻¹ = 4 / 5 := by norm_num [drop]

/-- The coefficient of the coordinates is smooth near the event. -/
theorem contDiffAt_tripleCoeff : ContDiffAt ℝ ∞ tripleCoeff (1 / 2, 0) := by
  have := contDiff_drop
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (by simp)

/-- The coordinates are smooth near the event. -/
theorem contDiffAt_tripleChart : ContDiffAt ℝ ∞ tripleChart (1 / 2, 0) := by
  have h1 := contDiffAt_tripleCoeff
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => drop p.1) (1 / 2, 0) :=
    contDiff_drop.contDiffAt.comp _ contDiffAt_fst
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · refine ContDiffAt.mul (by fun_prop) (h1.sqrt ?_)
    simp [tripleCoeff, drop_half]
    norm_num
  · exact ContDiffAt.mul (by fun_prop) (h2.add ((h1.mul (by fun_prop)).div_const 2))
  · exact ContDiffAt.mul (by fun_prop) (contDiffAt_const.add ((h1.mul (by fun_prop)).div_const 2))

/-- The centres move smoothly. -/
theorem contDiff_tripleCentre (i k : Fin 3) : ContDiff ℝ ∞ fun s => tripleCentre s i k := by
  have := contDiff_drop
  fin_cases i <;> fin_cases k <;> simp [tripleCentre] <;> fun_prop

/-- The family has the event of the triple pair at the origin. -/
theorem hasEvent_triplePair {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    {pt : M → E3} {c : M → Fin 3} (h : IsSpheres pt c) {K : ℝ → SurfaceKnot M}
    (hK : ∀ s a, (K s).shadow a = ellipsoid ![1, 1, 1] (tripleCentre s (c a)) (pt a)) :
    HasEvent K .triplePair 0 := by
  refine h.hasEvent_ellipsoids (T := .triplePair) (v := tripleCentre) (fun _ => ne_zero_axes)
    contDiff_tripleCentre hK (fun i => ?_) (τ := fun s => drop s ^ 2 - 16 / 25) (by norm_num [drop])
    (by have := contDiff_drop; fun_prop) ?_ (Ψ := tripleChart) contDiffAt_tripleChart ?_
    (fun v hv => ?_) (![coords 0 1, coords 0 2, coords 0 1] : Fin 3 → _) fun i => ?_
  · change Fin 3 at i
    fin_cases i
    · simp [OnEllipsoid, tripleCentre]
    · simp [OnEllipsoid, tripleCentre]
    · simp [OnEllipsoid, tripleCentre, drop_half]
      norm_num
  · have h1 : HasDerivAt drop (1 / 5) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).div_const 5).const_add (7 / 10)
    rw [((h1.fun_pow 2).sub_const (16 / 25)).deriv]
    norm_num [drop]
  · ext i
    fin_cases i <;> simp [tripleChart]
  · have hp := hasFDerivAt_coord
    have hin : ContDiffAt ℝ ∞ (fun q : E3 => ((1 / 2 : ℝ), q)) 0 :=
      contDiffAt_const.prodMk contDiffAt_id
    have hd : DifferentiableAt ℝ (fun q => tripleChart (1 / 2, q)) 0 :=
      (contDiffAt_tripleChart.comp 0 hin).differentiableAt (by simp)
    have hc : DifferentiableAt ℝ (fun q => tripleCoeff (1 / 2, q)) 0 :=
      (contDiffAt_tripleCoeff.comp 0 hin).differentiableAt (by simp)
    have hpos : 0 < tripleCoeff (1 / 2, 0) := by
      norm_num [tripleCoeff, drop]
    have hN : ∀ j, HasFDerivAt (fun q : E3 => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 2 * q j)
        (-(2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j) 0 := fun j =>
      (((((hp 0 0).pow 2).fun_add ((hp 0 1).pow 2)).fun_add ((hp 0 2).pow 2)).fun_sub
        ((hp 0 j).const_mul 2)).congr_fderiv (by simp)
    have h0 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 0) (hasFDerivAt_coord_mul (by simp)
      (hc.sqrt hpos.ne'))
    have h1 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 1)
      (hasFDerivAt_mul_of_eq_zero (hN 2) (by simp)
        (m := fun q => drop (1 / 2) + tripleCoeff (1 / 2, q) * q 2 / 2) (by fun_prop))
    have h2 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 2)
      (hasFDerivAt_mul_of_eq_zero (hN 1) (by simp)
        (m := fun q => 3 / 5 + tripleCoeff (1 / 2, q) * q 1 / 2) (by fun_prop))
    simp at h0 h1 h2
    ext i
    fin_cases i
    · exact h0.resolve_left (Real.sqrt_ne_zero'.2 (by simpa using hpos))
    · exact h2
    · exact h1.resolve_left (by norm_num [drop])
  · have hpos : ∀ᶠ p : ℝ × E3 in 𝓝 (1 / 2, 0), 0 < tripleCoeff p :=
      contDiffAt_tripleCoeff.continuousAt.eventually (lt_mem_nhds (by norm_num [tripleCoeff, drop]))
    change Fin 3 at i
    fin_cases i
    · refine Eventually.of_forall fun p hp => ?_
      show _ = (!₂[_, _, 0] : E3)
      simp [OnEllipsoid, tripleCentre] at hp
      have h0 : p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 1 = 0 := by linear_combination hp
      ext k
      fin_cases k
      · rfl
      · rfl
      · simp [tripleChart, h0]
    · refine Eventually.of_forall fun p hp => ?_
      show _ = (!₂[_, 0, _] : E3)
      simp [OnEllipsoid, tripleCentre] at hp
      have h0 : p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 2 = 0 := by linear_combination hp
      ext k
      fin_cases k
      · rfl
      · simp [tripleChart, h0]
      · rfl
    · filter_upwards [hpos] with p hp' hp
      show _ = (!₂[_, _, _ ^ 2 + _ - _] : E3)
      simp [OnEllipsoid, tripleCentre] at hp
      ext k
      fin_cases k
      · rfl
      · rfl
      · have hne : 1 - (p.2 1 + p.2 2) / 2 ≠ 0 := fun e => by
          rw [tripleCoeff, e, div_zero] at hp'
          exact lt_irrefl _ hp'
        have hA : tripleCoeff p * (1 - (p.2 1 + p.2 2) / 2) = 8 / 5 + drop p.1 := by
          rw [tripleCoeff, div_mul_cancel₀ _ hne]
        show (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 1) * (3 / 5 + tripleCoeff p * p.2 1 / 2) =
          (p.2 0 * √(tripleCoeff p)) ^ 2 + (drop p.1 ^ 2 - 16 / 25) -
            (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 2) * (drop p.1 + tripleCoeff p * p.2 2 / 2)
        rw [mul_pow, Real.sq_sqrt hp'.le]
        linear_combination (-1 : ℝ) * hp - (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) * hA

/-- **The triple pair occurs.** -/
theorem isRosemanMove_triplePair :
    ∃ K K' : SurfaceKnot (ThreeSpheres.S ⊕ (ThreeSpheres.S ⊕ ThreeSpheres.S)),
      IsRosemanMove .triplePair K K' := by
  refine ⟨_, _, isSpheres_one.cons.cons.isRosemanMove_stack
    (ThreeSpheres.sumOrientation (Manifold.sphereOrientation 2) (ThreeSpheres.sumOrientation
      (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2))) (fun _ => ne_zero_axes)
    (v := tripleCentre) (contDiff_tripleCentre 2) (fun s i hi => ?_) 0
    (fun s hs y hy => areGeneric_triplePair hs hy) fun K hK =>
      hasEvent_triplePair isSpheres_one.cons.cons hK⟩
  fin_cases i
  · simp [tripleCentre]
  · simp [tripleCentre]
  · exact absurd rfl hi

end Checks.Roseman

end
