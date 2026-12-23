/-
Tangent vectors and charts of the closed disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.OrientedPlane
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Models.ClosedBallOutward
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The geometry of the closed disc

Tangent vectors of the closed unit disc read in the plane, and the preferred charts at the two
ends of the horizontal diameter.

## Main results

* `DefectTQFT.FRS.DiscWitness.exists_basis_iff`: positive bases of the disc.
* `DefectTQFT.FRS.DiscWitness.exists_pos_chart_mul`: the sides of the ends of the diameter.
-/

open Module Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.FRS.DiscWitness

/-- The closed unit disc. -/
abbrev Disc : Type := ClosedBall 2

/-- The image in the plane of a tangent vector of the disc. -/
def planeVector (p : Disc) (v : TangentSpace (𝓡∂ 2) p) : EuclideanSpace ℝ (Fin 2) :=
  mvfderiv (𝓡∂ 2) (ClosedBall.val : Disc → EuclideanSpace ℝ (Fin 2)) p v

/-- The tangent vector of the disc with the given image in the plane. -/
def discVector (p : Disc) (x : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡∂ 2) p :=
  Function.surjInv (ClosedBall.bijective_mfderiv_val p).2 x

@[simp]
theorem planeVector_discVector (p : Disc) (x : EuclideanSpace ℝ (Fin 2)) :
    planeVector p (discVector p x) = x :=
  Function.surjInv_eq (ClosedBall.bijective_mfderiv_val p).2 x

theorem discVector_ne_zero (p : Disc) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    discVector p x ≠ 0 := fun h => hx (by
  rw [← planeVector_discVector p x, h]
  simp [planeVector])

/-- A pair of tangent vectors of the disc is positive exactly when its image in the plane is. -/
theorem exists_basis_iff (p : Disc) (u v : TangentSpace (𝓡∂ 2) p) :
    (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p),
        (∀ i, b i = ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) ∧
          b.orientation = (ClosedBall.orientation 2).toFun p) ↔
      0 < area (planeVector p u) (planeVector p v) := by
  obtain ⟨A, hA, ho⟩ := ClosedBall.preserves_val (n := 2) p
  let s : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  let A' : TangentSpace (𝓡∂ 2) p ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hA' : ∀ v, A' v = planeVector p v := hA
  have hc : (s.map A'.symm).orientation = (ClosedBall.orientation 2).toFun p := by
    have hs : s.orientation = Orientation.map _ A' ((ClosedBall.orientation 2).toFun p) := by
      have hr : ∀ (h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ (EuclideanSpace ℝ (Fin 2)))
          (x : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))),
          Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr h) x = x := fun h x => by
        rw [finCongr_refl, Orientation.reindex_refl]
        rfl
      refine (Basis.orientation_reindex (R := ℝ) (ι' := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _).trans ?_
      exact (ho.symm.trans (hr _ _) :)
    rw [Basis.orientation_map, hs, ← Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _
  rw [exists_basis_iff_det (s.map A'.symm) hc, Basis.det_map]
  have e : (A'.symm.symm ∘ fun i => ![u, v] (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)) =
      fun i => ![planeVector p u, planeVector p v]
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) := by
    funext i
    simp only [Function.comp_apply, LinearEquiv.symm_symm]
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> exact hA' _
  rw [e]
  simp only [s]
  rw [Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, area, EuclideanSpace.basisFun_repr, mul_comm]

/-- At a point of the circle a tangent vector is tangent to the circle exactly when it has
coordinate `0` zero in the preferred chart, and points inwards when that coordinate is positive. -/
theorem chart_zero_iff {p : Disc} (hp : ‖p.val‖ = 1) (v : TangentSpace (𝓡∂ 2) p) :
    ((show EuclideanSpace ℝ (Fin 2) from v) 0 = 0 ↔ inner ℝ (planeVector p v) p.val = 0) ∧
      (0 < (show EuclideanSpace ℝ (Fin 2) from v) 0 ↔ inner ℝ (planeVector p v) p.val < 0) := by
  obtain ⟨c, hc, hcv⟩ := ClosedBall.exists_pos_mul_apply_zero_eq hp
  have h0 : c * (show EuclideanSpace ℝ (Fin 2) from v) 0 =
      -2 * inner ℝ (planeVector p v) p.val := hcv v
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h, mul_zero] at h0
    linarith
  · rw [h, mul_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left hc.ne'
  · nlinarith [mul_pos hc h]
  · nlinarith

/-- At a point of the circle a vector is tangent to it and forms a positive basis after every
inward vector exactly when it turns clockwise. -/
theorem clockwise_iff {p : Disc} (hp : ‖p.val‖ = 1) (v : TangentSpace (𝓡∂ 2) p) :
    ((show EuclideanSpace ℝ (Fin 2) from v) 0 = 0 ∧
      ∀ n : TangentSpace (𝓡∂ 2) p, 0 < (show EuclideanSpace ℝ (Fin 2) from n) 0 →
        ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p),
          (∀ i, b i = ![n, v] (Fin.cast finrank_euclideanSpace_fin i)) ∧
            b.orientation = (ClosedBall.orientation 2).toFun p) ↔
      inner ℝ (planeVector p v) p.val = 0 ∧ 0 < area (planeVector p v) p.val := by
  rw [(chart_zero_iff hp v).1]
  refine and_congr_right fun hperp => ?_
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin 2), inner ℝ x y = x 0 * y 0 + x 1 * y 1 :=
    fun x y => by simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hone : p.val 0 * p.val 0 + p.val 1 * p.val 1 = 1 := by
    rw [← hinner, real_inner_self_eq_norm_sq, hp, one_pow]
  constructor
  · intro h
    have h1 := (exists_basis_iff _ _ _).1 (h (discVector p (-p.val))
      ((chart_zero_iff hp _).2.2 (by
        rw [planeVector_discVector, inner_neg_left, hinner, hone]
        norm_num)))
    rw [planeVector_discVector, area] at h1
    simp only [area, PiLp.neg_apply] at h1 ⊢
    linarith
  · intro h n hn
    rw [exists_basis_iff]
    have hout := (chart_zero_iff hp n).2.1 hn
    rw [hinner] at hout hperp
    simp only [area] at h ⊢
    set a := planeVector p n 0
    set b := planeVector p n 1
    set x := planeVector p v 0
    set y := planeVector p v 1
    have key : a * y - b * x =
        -(a * p.val 0 + b * p.val 1) * (x * p.val 1 - y * p.val 0) := by
      linear_combination (-(a * y - b * x)) * hone + (a * p.val 1 - b * p.val 0) * hperp
    rw [key]
    nlinarith

/-- The right end of the horizontal diameter (`true`) or the left one. -/
def diameterEnd (b : Bool) : Disc :=
  ClosedBall.mk (EuclideanSpace.single 0 (if b then 1 else -1)) (by cases b <;> simp)

theorem val_diameterEnd (b : Bool) :
    (diameterEnd b).val = EuclideanSpace.single 0 (if b then 1 else -1) := rfl

theorem norm_diameterEnd (b : Bool) : ‖(diameterEnd b).val‖ = 1 := by
  cases b <;> simp [val_diameterEnd]

theorem diameterEnd_mem_boundary (b : Bool) : diameterEnd b ∈ (𝓡∂ 2).boundary Disc := by
  rw [ClosedBall.boundary_eq]
  exact norm_diameterEnd b

/-- A boundary point off the two ends is off the horizontal axis. -/
theorem val_one_ne_zero (x : ↥((𝓡∂ 2).boundary Disc \ Set.range diameterEnd)) :
    x.1.val 1 ≠ 0 := by
  intro h
  have hx : ‖x.1.val‖ = 1 := by
    have h2 : x.1 ∈ (𝓡∂ 2).boundary Disc := x.2.1
    exact (ClosedBall.isBoundaryPoint_iff _).1 h2
  have h0 : x.1.val 0 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hx
    simpa [Fin.sum_univ_two, h] using hx
  rcases sq_eq_one_iff.1 h0 with h0 | h0
  · exact x.2.2 ⟨true, ClosedBall.ext (PiLp.ext fun i => by
      fin_cases i <;> simp [val_diameterEnd, h, h0])⟩
  · exact x.2.2 ⟨false, ClosedBall.ext (PiLp.ext fun i => by
      fin_cases i <;> simp [val_diameterEnd, h, h0])⟩

/-- The preferred chart at an end of the diameter, near that end. -/
theorem extChartAt_diameterEnd (b : Bool) :
    ∀ᶠ x in 𝓝 (diameterEnd b), extChartAt (𝓡∂ 2) (diameterEnd b) x =
      EuclideanGeometry.inversion (ClosedBall.pole 2) (Real.sqrt 2)
        ((if b then (1 : ℝ) else -1) • x.val) := by
  have key : ∀ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      chartAt (EuclideanHalfSpace 2) (diameterEnd b) = ClosedBall.chart U →
      U (diameterEnd b).val ≠ ClosedBall.pole 2 → (∀ y, U y = (if b then (1 : ℝ) else -1) • y) →
      ∀ᶠ x in 𝓝 (diameterEnd b), extChartAt (𝓡∂ 2) (diameterEnd b) x =
        EuclideanGeometry.inversion (ClosedBall.pole 2) (Real.sqrt 2)
          ((if b then (1 : ℝ) else -1) • x.val) := by
    intro U hU hne hUy
    filter_upwards [(ClosedBall.chart U).open_source.mem_nhds hne] with x hx
    rw [extChartAt_coe, Function.comp_apply, hU, ← hUy]
    exact ClosedBall.val_chart_apply U hx
  have hpole : (diameterEnd false).val = ClosedBall.pole 2 := by
    ext i
    fin_cases i <;> simp [val_diameterEnd, ClosedBall.pole]
  cases b
  · exact key (LinearIsometryEquiv.neg ℝ) (by rw [ClosedBall.chartAt_eq, if_pos hpole])
      (by simpa [hpole] using ClosedBall.neg_pole_ne_pole) fun y => by simp
  · have hne : (diameterEnd true).val ≠ ClosedBall.pole 2 := by
      simp [val_diameterEnd, ClosedBall.pole, PiLp.ext_iff, Fin.forall_fin_two]
      norm_num
    exact key (LinearIsometryEquiv.refl ℝ _) (by rw [ClosedBall.chartAt_eq, if_neg hne])
      (by simpa using hne) fun y => by simp

/-- Near an end of the diameter the second coordinate of the preferred chart, times that of a
positive vector, is a positive multiple of the height, with the sign changed at the right end. -/
theorem exists_pos_chart_mul (b : Bool) {v : TangentSpace (𝓡∂ 2) (diameterEnd b)}
    (hperp : inner ℝ (planeVector (diameterEnd b) v) (diameterEnd b).val = 0)
    (harea : 0 < area (planeVector (diameterEnd b) v) (diameterEnd b).val) :
    ∀ᶠ x in 𝓝 (diameterEnd b), ∃ r : ℝ, 0 < r ∧
      (extChartAt (𝓡∂ 2) (diameterEnd b) x 1 -
          extChartAt (𝓡∂ 2) (diameterEnd b) (diameterEnd b) 1) * (show EuclideanSpace ℝ (Fin 2) from v) 1 =
        r * ((if b then -1 else 1) * x.val 1) := by
  set w := planeVector (diameterEnd b) v with hwdef
  set p₀ := (diameterEnd b).val with hp₀
  set s : ℝ := if b then 1 else -1 with hs
  have hss : s * s = 1 := by cases b <;> simp [hs]
  have hne₀ : s • p₀ ≠ ClosedBall.pole 2 := by
    cases b <;> simp [hs, hp₀, val_diameterEnd, ClosedBall.pole, PiLp.ext_iff, Fin.forall_fin_two] <;>
      norm_num
  have hw0 : w 0 = 0 := by
    cases b <;>
      simpa [hp₀, val_diameterEnd, PiLp.inner_apply, Fin.sum_univ_two] using hperp
  have hw1 : 0 < (if b then -1 else 1) * w 1 := by
    cases b <;> simp [area, hp₀, val_diameterEnd, hw0] at harea ⊢ <;> linarith
  -- the second coordinate of the chart
  let r : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y => (Real.sqrt 2 / dist (s • y) (ClosedBall.pole 2)) ^ 2
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := s • EuclideanSpace.proj (1 : Fin 2)
  have hr0 : 0 < r p₀ := pow_pos (div_pos (by positivity) (dist_pos.2 hne₀)) 2
  have hL0 : L p₀ = 0 := by simp [L, hp₀, val_diameterEnd]
  have hev := extChartAt_diameterEnd b
  have hcoord : ∀ᶠ x in 𝓝 (diameterEnd b),
      extChartAt (𝓡∂ 2) (diameterEnd b) x 1 = r x.val * L x.val := by
    filter_upwards [hev] with x hx
    rw [hx, ClosedBall.inversion_pole_apply_of_ne_zero (by decide), ← hs]
    simp [r, L]
  have hrdiff : DifferentiableAt ℝ r p₀ := by
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
        dist (s • y) (ClosedBall.pole 2)) p₀ :=
      DifferentiableAt.dist ℝ (by fun_prop) (by fun_prop) hne₀
    have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
        Real.sqrt 2 / dist (s • y) (ClosedBall.pole 2)) p₀ :=
      DifferentiableAt.fun_mul (differentiableAt_const _) (h1.fun_inv (dist_ne_zero.2 hne₀))
    exact h2.pow 2
  have hΦ : HasFDerivAt (fun y => r y * L y) (r p₀ • L) p₀ := by
    have h := hrdiff.hasFDerivAt.mul L.hasFDerivAt
    rwa [hL0, zero_smul, add_zero] at h
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ClosedBall.val : Disc → EuclideanSpace ℝ (Fin 2)) (diameterEnd b) :=
    (ClosedBall.contMDiff_val _).mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) (diameterEnd b)) (diameterEnd b) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hv1 : (show EuclideanSpace ℝ (Fin 2) from v) 1 = r p₀ * (s * w 1) := by
    have h1 := ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      |>.hasMFDerivAt.comp (diameterEnd b) hchart.hasMFDerivAt).mfderiv
    have h2 := (hΦ.hasMFDerivAt.comp (diameterEnd b) hval.hasMFDerivAt).congr_of_eventuallyEq
      (show (fun x => extChartAt (𝓡∂ 2) (diameterEnd b) x 1) =ᶠ[𝓝 (diameterEnd b)]
        ((fun y => r y * L y) ∘ ClosedBall.val) from hcoord)
    have h3 := congrArg (fun T => T v) (h2.mfderiv.symm.trans h1)
    rw [mfderiv_extChartAt_self] at h3
    exact h3.symm
  have h0 : extChartAt (𝓡∂ 2) (diameterEnd b) (diameterEnd b) 1 = 0 := by
    rw [hcoord.self_of_nhds, ← hp₀, hL0, mul_zero]
  have hcont : ∀ᶠ x in 𝓝 (diameterEnd b), 0 < r x.val :=
    (ContinuousAt.comp (x := diameterEnd b) hrdiff.continuousAt
      ClosedBall.continuous_val.continuousAt).eventually (lt_mem_nhds hr0)
  filter_upwards [hcoord, hcont] with x hx hrx
  refine ⟨r x.val * r p₀ * ((if b then -1 else 1) * w 1), by positivity, ?_⟩
  rw [hx, h0, hv1]
  have hL : L x.val = s * x.val 1 := by simp [L]
  cases b <;> simp only [hL, hs, Bool.false_eq_true, if_true, if_false] <;> ring

/-- The circle run clockwise from the right end of the diameter. -/
def circlePath (t : ℝ) : Disc :=
  ClosedBall.mk !₂[Real.cos t, -Real.sin t] (by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq])

theorem val_circlePath (t : ℝ) : (circlePath t).val = !₂[Real.cos t, -Real.sin t] := rfl

theorem circlePath_zero : circlePath 0 = diameterEnd true :=
  ClosedBall.ext (PiLp.ext fun i => by fin_cases i <;> simp [val_circlePath, val_diameterEnd])

/-- The clockwise circle starts downwards. -/
theorem hasMFDerivAt_circlePath :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) circlePath 0
      (ContinuousLinearMap.toSpanSingleton ℝ
        (show EuclideanSpace ℝ (Fin 2) from
          discVector (circlePath 0) (-EuclideanSpace.single 1 1))) := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ circlePath := by
    refine ClosedBall.contMDiff_mk (contMDiff_iff_contDiff.2 ?_) _
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using Real.contDiff_cos
    · simpa using Real.contDiff_sin.neg
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) circlePath 0 := (hsm 0).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ClosedBall.val : Disc → EuclideanSpace ℝ (Fin 2)) (circlePath 0) :=
    (ClosedBall.contMDiff_val _).mdifferentiableAt (by simp)
  have h1 : HasDerivAt (fun t => (circlePath t).val) (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      0 := by
    refine hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun i => ?_)
    rw [hasFDerivWithinAt_univ]
    have key : HasDerivAt (fun t : ℝ => (circlePath t).val i)
        ((-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) i) 0 := by
      fin_cases i
      · simpa [val_circlePath] using Real.hasDerivAt_cos 0
      · simpa [val_circlePath] using (Real.hasDerivAt_sin 0).fun_neg
    exact key.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp))
  have h2 := hasMFDerivAt_unique (hval.hasMFDerivAt.comp 0 hd.hasMFDerivAt)
    (hasMFDerivAt_iff_hasFDerivAt.2 h1.hasFDerivAt)
  suffices he : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) circlePath 0 = ContinuousLinearMap.toSpanSingleton ℝ
      (show EuclideanSpace ℝ (Fin 2) from
        discVector (circlePath 0) (-EuclideanSpace.single 1 1)) from he ▸ hd.hasMFDerivAt
  refine ContinuousLinearMap.ext fun r => ?_
  apply (ClosedBall.bijective_mfderiv_val (circlePath 0)).1
  let c : ℝ := r
  let w : TangentSpace (𝓡∂ 2) (circlePath 0) :=
    discVector (circlePath 0) (-EuclideanSpace.single 1 1)
  have e2 : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ClosedBall.val : Disc → EuclideanSpace ℝ (Fin 2)) (circlePath 0) (c • w) =
      c • (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    rw [map_smul]
    exact congrArg (c • ·) (planeVector_discVector _ _)
  exact ((congrArg (fun L => L r) h2).trans e2.symm :)

end DefectTQFT.FRS.DiscWitness

end
