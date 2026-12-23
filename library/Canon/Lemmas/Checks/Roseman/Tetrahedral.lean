/-
The tetrahedral move occurs: a sphere slides through a triple point of three others.
-/
import Canon.Lemmas.Checks.Roseman.Ellipsoids

/-!
# The tetrahedral move

The unit spheres about the three basis vectors meet transversely at the origin.  A fourth unit
sphere slides through this point.

## Main results

* `Checks.Roseman.isRosemanMove_tetrahedral`
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The last coordinate of the moving centre, up to sign. -/
def sink (s : ℝ) : ℝ := 97 / 300 + s / 50

/-- The centres of the four spheres. -/
def fourCentre (s : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![-(2 / 3), -(2 / 3), -sink s]]

/-- A unit sphere that passes near a common point of two others is not tangent to the circle in
which these meet. -/
theorem false_of_tangent {σ β δ r z : ℝ} (h1 : z * σ = (2 * r - 1) * β)
    (h2 : 2 * r * σ + 2 * z * β = δ) (h3 : 2 * r ^ 2 + z ^ 2 = 2 * r) (hσ : 0 < σ)
    (h : δ ^ 2 - 2 * δ * σ < 2 * β ^ 2) : False := by
  have hA : (2 * r - 1) * (σ ^ 2 + 2 * β ^ 2) = σ * (δ - σ) := by
    linear_combination σ * h2 - 2 * β * h1
  have hB : (2 * r - 1) ^ 2 * (σ ^ 2 + 2 * β ^ 2) = σ ^ 2 := by
    linear_combination 2 * σ ^ 2 * h3 - 2 * (z * σ + (2 * r - 1) * β) * h1
  have hC : σ ^ 2 * (2 * β ^ 2 - δ ^ 2 + 2 * δ * σ) = 0 := by
    linear_combination ((2 * r - 1) * (σ ^ 2 + 2 * β ^ 2) + σ * (δ - σ)) * hA -
      (σ ^ 2 + 2 * β ^ 2) * hB
  exact (mul_pos (pow_pos hσ 2) (by linarith)).ne' hC

/-- The inequality that keeps a triple point of the moving sphere transverse. -/
theorem sink_bound {b σ β : ℝ} (hb : 97 / 300 ≤ b ∧ b ≤ 103 / 300) (hσ : 0 < σ) (hσ' : σ ≤ 3)
    (hβ : 97 / 300 ≤ β) : (1 / 9 - b ^ 2) ^ 2 - 2 * (1 / 9 - b ^ 2) * σ < 2 * β ^ 2 := by
  have h1 : -(1 / 100) ≤ 1 / 9 - b ^ 2 := by nlinarith
  have h2 : 1 / 9 - b ^ 2 ≤ 1 / 100 := by nlinarith
  have h3 : (97 / 300) ^ 2 ≤ β ^ 2 := by nlinarith
  generalize 1 / 9 - b ^ 2 = δ at h1 h2 ⊢
  have h4 : -(3 / 100) ≤ δ * σ := by nlinarith
  have h5 : δ ^ 2 ≤ 1 / 10000 := by nlinarith
  linarith

/-- The four spheres are in general position except at the event. -/
theorem areGeneric_tetrahedral {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : E3}
    (hy : s ≠ 1 / 2 ∨ y ≠ 0) : AreGeneric (fun _ => ![1, 1, 1]) (fourCentre s) y where
  double i j hij hi hj := by
    have hc : 97 / 300 ≤ sink s ∧ sink s ≤ 103 / 300 := by
      simp only [sink]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 3) := by omega
    all_goals
      refine cross₃_ne_zero_of_unit hi hj ?_ ?_ <;> simp [fourCentre] <;> nlinarith
  triple i j k hij hjk hi hj hk h0 := by
    have hc : 97 / 300 ≤ sink s ∧ sink s ≤ 103 / 300 := by
      simp only [sink]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨ (i = 0 ∧ j = 2 ∧ k = 3) ∨
        (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    all_goals
      simp [OnEllipsoid, fourCentre, det₃, Matrix.det_fin_three, ellipsoidNormal] at hi hj hk h0
    · have e1 : y 0 + y 1 + y 2 = 1 := by linear_combination -h0
      have e2 : y 1 = y 0 := by linear_combination (hk - hj) / 2
      have e3 : y 2 = y 0 := by linear_combination (hk - hi) / 2
      rw [e2, e3] at e1 hk
      rw [show y 0 = 1 / 3 by linarith] at hk
      norm_num at hk
    · have e2 : y 2 = y 1 := by linear_combination (hj - hi) / 2
      rw [e2] at hj hk h0
      refine false_of_tangent (σ := 5 / 3 + sink s) (β := 2 / 3) (δ := 1 / 9 - sink s ^ 2)
        (r := y 1) (z := y 0) ?_ ?_ ?_ (by linarith)
        (sink_bound hc (by linarith) (by linarith) (by linarith))
      · linear_combination -h0
      · linear_combination hk - hj
      · linear_combination hj
    · have e2 : y 2 = y 0 := by linear_combination (hj - hi) / 2
      rw [e2] at hj hk h0
      refine false_of_tangent (σ := 5 / 3 + sink s) (β := 2 / 3) (δ := 1 / 9 - sink s ^ 2)
        (r := y 0) (z := y 1) ?_ ?_ ?_ (by linarith)
        (sink_bound hc (by linarith) (by linarith) (by linarith))
      · linear_combination h0
      · linear_combination hk - hj
      · linear_combination hj
    · have e2 : y 1 = y 0 := by linear_combination (hj - hi) / 2
      rw [e2] at hj hk h0
      refine false_of_tangent (σ := 7 / 3) (β := sink s) (δ := 1 / 9 - sink s ^ 2)
        (r := y 0) (z := y 2) ?_ ?_ ?_ (by linarith)
        (sink_bound hc (by linarith) (by linarith) (by linarith))
      · linear_combination -h0
      · linear_combination hk - hj
      · linear_combination hj
  no_quadruple i j k l hij hjk hkl hi hj hk hl := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 := by omega
    simp [OnEllipsoid, fourCentre] at hi hj hk hl
    have hc : 97 / 300 ≤ sink s := by
      simp only [sink]
      linarith [hs.1]
    have e2 : y 1 = y 0 := by linear_combination (hk - hj) / 2
    have e3 : y 2 = y 0 := by linear_combination (hk - hi) / 2
    rw [e2, e3] at hk hl
    have h1 : y 0 * (3 * y 0 - 2) = 0 := by linear_combination hk
    rcases mul_eq_zero.1 h1 with y0 | y0
    · rw [y0] at hl
      have h2 : sink s = 1 / 3 := by nlinarith
      refine hy.elim (fun e => e ?_) fun e => e ?_
      · simp only [sink] at h2
        linarith
      · ext m
        fin_cases m
        · exact y0
        · exact e2.trans y0
        · exact e3.trans y0
    · rw [show y 0 = 2 / 3 by linarith] at hl
      nlinarith

/-- The coefficient of the coordinates of three-space at the tetrahedral move. -/
def fourCoeff (p : ℝ × E3) : ℝ := (7 / 3 + sink p.1) / (2 - (p.2 0 + p.2 1 + p.2 2))

/-- The coordinates of three-space at the tetrahedral move. -/
def fourChart (p : ℝ × E3) : E3 :=
  !₂[(p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 0) * (2 / 3 + fourCoeff p * p.2 0),
    (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 1) * (2 / 3 + fourCoeff p * p.2 1),
    (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 2) * (sink p.1 + fourCoeff p * p.2 2)]

/-- The height of the moving centre is a smooth function of the time. -/
theorem contDiff_sink : ContDiff ℝ ∞ sink := by
  unfold sink
  fun_prop

/-- The height of the moving centre at the event. -/
theorem sink_half : sink 2⁻¹ = 1 / 3 := by norm_num [sink]

/-- The coefficient of the coordinates is smooth near the event. -/
theorem contDiffAt_fourCoeff : ContDiffAt ℝ ∞ fourCoeff (1 / 2, 0) := by
  have := contDiff_sink
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (by simp)

/-- The coordinates are smooth near the event. -/
theorem contDiffAt_fourChart : ContDiffAt ℝ ∞ fourChart (1 / 2, 0) := by
  have h1 := contDiffAt_fourCoeff
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => sink p.1) (1 / 2, 0) :=
    contDiff_sink.contDiffAt.comp _ contDiffAt_fst
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact ContDiffAt.mul (by fun_prop) (contDiffAt_const.add (h1.mul (by fun_prop)))
  · exact ContDiffAt.mul (by fun_prop) (contDiffAt_const.add (h1.mul (by fun_prop)))
  · exact ContDiffAt.mul (by fun_prop) (h2.add (h1.mul (by fun_prop)))

/-- The centres move smoothly. -/
theorem contDiff_fourCentre (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ ∞ fun s => fourCentre s i k := by
  have := contDiff_sink
  fin_cases i <;> fin_cases k <;> simp [fourCentre] <;> fun_prop

/-- The family has the event of the tetrahedral move at the origin. -/
theorem hasEvent_tetrahedral {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    {pt : M → E3} {c : M → Fin 4} (h : IsSpheres pt c) {K : ℝ → SurfaceKnot M}
    (hK : ∀ s a, (K s).shadow a = ellipsoid ![1, 1, 1] (fourCentre s (c a)) (pt a)) :
    HasEvent K .tetrahedral 0 := by
  refine h.hasEvent_ellipsoids (T := .tetrahedral) (v := fourCentre)
    (fun _ => ne_zero_axes) contDiff_fourCentre hK (fun i => ?_) (τ := fun s => sink s ^ 2 - 1 / 9)
    (by norm_num [sink]) (by have := contDiff_sink; fun_prop) ?_ (Ψ := fourChart)
    contDiffAt_fourChart ?_ (fun v hv => ?_)
    (![coords 0 1, coords 0 2, coords 1 2, coords 0 1] : Fin 4 → _) fun i => ?_
  · change Fin 4 at i
    fin_cases i
    · simp [OnEllipsoid, fourCentre]
    · simp [OnEllipsoid, fourCentre]
    · simp [OnEllipsoid, fourCentre]
    · simp [OnEllipsoid, fourCentre, sink_half]
      norm_num
  · have h1 : HasDerivAt sink (1 / 50) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).div_const 50).const_add (97 / 300)
    rw [((h1.fun_pow 2).sub_const (1 / 9)).deriv]
    norm_num [sink]
  · ext i
    fin_cases i <;> simp [fourChart]
  · have hp := hasFDerivAt_coord
    have hin : ContDiffAt ℝ ∞ (fun q : E3 => ((1 / 2 : ℝ), q)) 0 :=
      contDiffAt_const.prodMk contDiffAt_id
    have hd : DifferentiableAt ℝ (fun q => fourChart (1 / 2, q)) 0 :=
      (contDiffAt_fourChart.comp 0 hin).differentiableAt (by simp)
    have hc : DifferentiableAt ℝ (fun q => fourCoeff (1 / 2, q)) 0 :=
      (contDiffAt_fourCoeff.comp 0 hin).differentiableAt (by simp)
    have hN : ∀ j, HasFDerivAt (fun q : E3 => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 2 * q j)
        (-(2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j) 0 := fun j =>
      (((((hp 0 0).pow 2).fun_add ((hp 0 1).pow 2)).fun_add ((hp 0 2).pow 2)).fun_sub
        ((hp 0 j).const_mul 2)).congr_fderiv (by simp)
    have h0 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 0)
      (hasFDerivAt_mul_of_eq_zero (hN 0) (by simp)
        (m := fun q => 2 / 3 + fourCoeff (1 / 2, q) * q 0) (by fun_prop))
    have h1 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 1)
      (hasFDerivAt_mul_of_eq_zero (hN 1) (by simp)
        (m := fun q => 2 / 3 + fourCoeff (1 / 2, q) * q 1) (by fun_prop))
    have h2 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 2)
      (hasFDerivAt_mul_of_eq_zero (hN 2) (by simp)
        (m := fun q => sink (1 / 2) + fourCoeff (1 / 2, q) * q 2) (by fun_prop))
    simp at h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2.resolve_left (by norm_num [sink])
  · have hpos : ∀ᶠ p : ℝ × E3 in 𝓝 (1 / 2, 0), 0 < fourCoeff p :=
      contDiffAt_fourCoeff.continuousAt.eventually (lt_mem_nhds (by norm_num [fourCoeff, sink]))
    change Fin 4 at i
    fin_cases i
    · refine Eventually.of_forall fun p hp => ?_
      show _ = (!₂[_, _, 0] : E3)
      simp [OnEllipsoid, fourCentre] at hp
      have h0 : p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 2 = 0 := by linear_combination hp
      ext k
      fin_cases k
      · rfl
      · rfl
      · simp [fourChart, h0]
    · refine Eventually.of_forall fun p hp => ?_
      show _ = (!₂[_, 0, _] : E3)
      simp [OnEllipsoid, fourCentre] at hp
      have h0 : p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 1 = 0 := by linear_combination hp
      ext k
      fin_cases k
      · rfl
      · simp [fourChart, h0]
      · rfl
    · refine Eventually.of_forall fun p hp => ?_
      show _ = (!₂[0, _, _] : E3)
      simp [OnEllipsoid, fourCentre] at hp
      have h0 : p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 0 = 0 := by linear_combination hp
      ext k
      fin_cases k
      · simp [fourChart, h0]
      · rfl
      · rfl
    · filter_upwards [hpos] with p hp' hp
      show _ = (!₂[_, _, _ - _ - _] : E3)
      simp [OnEllipsoid, fourCentre] at hp
      ext k
      fin_cases k
      · rfl
      · rfl
      · have hne : 2 - (p.2 0 + p.2 1 + p.2 2) ≠ 0 := fun e => by
          rw [fourCoeff, e, div_zero] at hp'
          exact lt_irrefl _ hp'
        have hA : fourCoeff p * (2 - (p.2 0 + p.2 1 + p.2 2)) = 7 / 3 + sink p.1 := by
          rw [fourCoeff, div_mul_cancel₀ _ hne]
        show (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 2) * (sink p.1 + fourCoeff p * p.2 2) =
          sink p.1 ^ 2 - 1 / 9 -
            (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 0) * (2 / 3 + fourCoeff p * p.2 0) -
            (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 - 2 * p.2 1) * (2 / 3 + fourCoeff p * p.2 1)
        linear_combination (-1 : ℝ) * hp - (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) * hA

/-- **The tetrahedral move occurs.** -/
theorem isRosemanMove_tetrahedral :
    ∃ K K' : SurfaceKnot (ThreeSpheres.S ⊕ (ThreeSpheres.S ⊕ (ThreeSpheres.S ⊕ ThreeSpheres.S))),
      IsRosemanMove .tetrahedral K K' := by
  refine ⟨_, _, isSpheres_one.cons.cons.cons.isRosemanMove_stack
    (ThreeSpheres.sumOrientation (Manifold.sphereOrientation 2) (ThreeSpheres.sumOrientation
      (Manifold.sphereOrientation 2) (ThreeSpheres.sumOrientation (Manifold.sphereOrientation 2)
        (Manifold.sphereOrientation 2)))) (fun _ => ne_zero_axes)
    (v := fourCentre) (contDiff_fourCentre 3) (fun s i hi => ?_) 0
    (fun s hs y hy => areGeneric_tetrahedral hs hy) fun K hK =>
      hasEvent_tetrahedral isSpheres_one.cons.cons.cons hK⟩
  fin_cases i
  · simp [fourCentre]
  · simp [fourCentre]
  · simp [fourCentre]
  · exact absurd rfl hi

end Checks.Roseman

end
