/-
Tests for isotopy of diagrams on the 2-sphere.
-/
import Canon.Diagram.SphereIsotopy
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.SphereIsotopySigns
import Canon.Lemmas.Diagram.SphereKit
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PlaneNested
import Canon.Lemmas.Diagram.ClaspedPlaneCircles
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tests for `Diagram.PlaneDiagram.SphereIsotopic`

* The plane sits in the sphere injectively, missing the pole.
* Neither the numbering of the curves nor their starting points matter, and plane isotopic
  diagrams are isotopic on the sphere.
* Every diagram is isotopic to itself, and the round circle to the circle run backwards, which no
  isotopy of the plane achieves: a half turn of the sphere exchanges `0` and `∞`.
* The round circle is not isotopic to the figure-eight curve, and two overlapping circles one
  above the other are not isotopic to the same circles clasped: the overcrossings matter.
* Isotopy is symmetric and transitive and keeps the signs of crossings: the figure-eight curve is
  not isotopic to its mirror image, and the clasped circles not to the same circles with one
  direction reversed, so the directions matter.
-/

noncomputable section

namespace Diagram

namespace SphereIsotopySanity

open scoped Manifold ContDiff

open Metric PlaneDiagram PlaneExample

/-! ### The plane in the sphere -/

theorem norm_twoSphereVec (x : EuclideanSpace ℝ (Fin 2)) :
    ‖twoSphereVec x‖ = x 0 ^ 2 + x 1 ^ 2 + 1 := by
  have h : ‖twoSphereVec x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [twoSphereVec]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- Value. The point `(x, y)` goes to `(2x, 2y, x² + y² - 1) / (x² + y² + 1)`. -/
theorem toTwoSphere_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (toTwoSphere x : EuclideanSpace ℝ (Fin 3)) 0 = 2 * x 0 / (x 0 ^ 2 + x 1 ^ 2 + 1) ∧
      (toTwoSphere x : EuclideanSpace ℝ (Fin 3)) 1 = 2 * x 1 / (x 0 ^ 2 + x 1 ^ 2 + 1) ∧
      (toTwoSphere x : EuclideanSpace ℝ (Fin 3)) 2 =
        (x 0 ^ 2 + x 1 ^ 2 - 1) / (x 0 ^ 2 + x 1 ^ 2 + 1) := by
  simp only [toTwoSphere, norm_twoSphereVec]
  simp [twoSphereVec, inv_mul_eq_div]

/-- Property. The pole `(0, 0, 1)` is not a point of the plane. -/
theorem toTwoSphere_lt_one (x : EuclideanSpace ℝ (Fin 2)) :
    (toTwoSphere x : EuclideanSpace ℝ (Fin 3)) 2 < 1 := by
  rw [(toTwoSphere_apply x).2.2, div_lt_one (by positivity)]
  linarith

/-- Property. Different points of the plane are different points of the sphere. -/
theorem toTwoSphere_injective : Function.Injective toTwoSphere := by
  intro x y h
  have e := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (p : EuclideanSpace ℝ (Fin 3)).ofLp) h
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp only at e0 e1 e2
  rw [(toTwoSphere_apply x).1, (toTwoSphere_apply y).1] at e0
  rw [(toTwoSphere_apply x).2.1, (toTwoSphere_apply y).2.1] at e1
  rw [(toTwoSphere_apply x).2.2, (toTwoSphere_apply y).2.2] at e2
  rw [div_eq_div_iff (by positivity) (by positivity)] at e0 e1 e2
  have hA : x 0 ^ 2 + x 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by linarith
  have hpos : (0 : ℝ) < y 0 ^ 2 + y 1 ^ 2 + 1 := by positivity
  rw [hA] at e0 e1
  ext i
  fin_cases i
  · have := mul_right_cancel₀ hpos.ne' e0
    show x 0 = y 0
    linarith
  · have := mul_right_cancel₀ hpos.ne' e1
    show x 1 = y 1
    linarith

/-! ### Examples -/

theorem isCircleReparam_id : IsCircleReparam id :=
  ⟨contDiff_id, fun _ => rfl, fun t => by simp⟩

/-- Example. Every diagram is isotopic to itself on the sphere. -/
theorem sphereIsotopic_refl {n : ℕ} (D : PlaneDiagram n) : D.SphereIsotopic D :=
  ⟨Equiv.refl _, fun _ => id, fun _ => isCircleReparam_id, Knot.SmoothAmbientIsotopic.refl _,
    fun _ _ => Iff.rfl⟩

/-- Property. Isotopy of diagrams on the sphere is symmetric. -/
theorem sphereIsotopic_symm {n : ℕ} {D D' : PlaneDiagram n} (h : D.SphereIsotopic D') :
    D'.SphereIsotopic D := by
  obtain ⟨σ, φ, hφ, hψ, hover⟩ := h
  refine ⟨σ⁻¹, fun i => Function.invFun (φ (σ⁻¹ i)), fun i => (hφ _).invFun, ?_, fun i t => ?_⟩
  · have h1 := hψ.symm.comp_right
      fun x : Fin n × ℝ => (σ⁻¹ x.1, Function.invFun (φ (σ⁻¹ x.1)) x.2)
    have h2 : ((fun x : Fin n × ℝ => toTwoSphere (D (σ x.1) (φ x.1 x.2))) ∘
        fun x : Fin n × ℝ => (σ⁻¹ x.1, Function.invFun (φ (σ⁻¹ x.1)) x.2)) =
        fun x => toTwoSphere (D x.1 x.2) := by
      funext x
      simp only [Function.comp_apply]
      rw [(hφ _).apply_invFun, Equiv.Perm.inv_def, σ.apply_symm_apply]
    rw [h2] at h1
    exact h1
  · rw [hover, (hφ _).apply_invFun, Equiv.Perm.inv_def, σ.apply_symm_apply]

/-- Property. Isotopy of diagrams on the sphere is transitive. -/
theorem sphereIsotopic_trans {n : ℕ} {D D' D'' : PlaneDiagram n} (h : D.SphereIsotopic D')
    (h' : D'.SphereIsotopic D'') : D.SphereIsotopic D'' := by
  obtain ⟨σ, φ, hφ, hψ, hover⟩ := h
  obtain ⟨σ', φ', hφ', hψ', hover'⟩ := h'
  refine ⟨σ * σ', fun i => φ (σ' i) ∘ φ' i, fun i => (hφ _).comp (hφ' i),
    (hψ.comp_right fun x : Fin n × ℝ => (σ' x.1, φ' x.1 x.2)).trans hψ', fun i t => ?_⟩
  rw [hover', hover]
  rfl

/-- Property. The numbering of the curves is immaterial. -/
theorem sphereIsotopic_reindex {n : ℕ} (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    D.SphereIsotopic (D.reindex σ) :=
  ⟨σ, fun _ => id, fun _ => isCircleReparam_id, Knot.SmoothAmbientIsotopic.refl _,
    fun _ _ => Iff.rfl⟩

/-- Property. The starting points on the curves are immaterial. -/
theorem sphereIsotopic_shift {n : ℕ} (D : PlaneDiagram n) (c : Fin n → ℝ) :
    D.SphereIsotopic (D.shift c) :=
  ⟨Equiv.refl _, fun i t => t + c i,
    fun i => ⟨contDiff_id.add contDiff_const, fun t => by ring, fun t => by simp⟩,
    Knot.SmoothAmbientIsotopic.refl _, fun _ _ => Iff.rfl⟩

/-- Property. Diagrams that are isotopic in the plane are isotopic on the sphere. -/
theorem sphereIsotopic_of_planeIsotopic {n : ℕ} {D D' : PlaneDiagram n}
    (h : D.PlaneIsotopic D') : D.SphereIsotopic D' :=
  h.sphereIsotopic

theorem norm_rotX (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ‖Knot.rotX θ p‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three, Knot.rotX_apply_zero, Knot.rotX_apply_one, Knot.rotX_apply_two]
  linear_combination (p 1 ^ 2 + p 2 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- The rotation of the sphere of angle `θ` about the first axis. -/
def sphereTurn (θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toEquiv := Manifold.sphereEquiv
    { (Knot.rotX θ).toLinearEquiv with norm_map' := norm_rotX θ }
  contMDiff_toFun := by
    have := Manifold.fact_finrank_euclideanSpace_succ 2
    exact (Manifold.contMDiff_sphereEquiv _).of_le le_top
  contMDiff_invFun := by
    have := Manifold.fact_finrank_euclideanSpace_succ 2
    exact (Manifold.contMDiff_sphereEquiv
      (LinearIsometryEquiv.symm
        { (Knot.rotX θ).toLinearEquiv with norm_map' := norm_rotX θ })).of_le le_top

theorem coe_sphereTurn (θ : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereTurn θ p : EuclideanSpace ℝ (Fin 3)) = Knot.rotX θ p := rfl

/-- Example. The round circle is isotopic on the sphere to the round circle run backwards. -/
theorem sphereIsotopic_roundPlane_reverse :
    Example.roundPlane.SphereIsotopic Example.roundPlane.reverse := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  refine ⟨Equiv.refl _, fun _ => id, fun _ => isCircleReparam_id,
    Knot.SmoothAmbientIsotopic.of_family (fun u => sphereTurn (u * Real.pi)) ?_ ?_ ?_,
    fun _ _ => Iff.rfl⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (q.1, (q.2 : EuclideanSpace ℝ (Fin 3)))) :=
      contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        Knot.rotX (q.1 * Real.pi) q.2 :=
      Knot.contDiff_rotX_comp (contDiff_fst.mul contDiff_const) contDiff_snd
    exact ContMDiff.codRestrict_sphere (h2.contMDiff.comp h1)
      fun q => (sphereTurn (q.1 * Real.pi) q.2).2
  · refine Diffeomorph.ext fun p => Subtype.ext ?_
    rw [coe_sphereTurn, zero_mul, Knot.rotX_zero]
    rfl
  · funext x
    refine Subtype.ext ?_
    show (sphereTurn (1 * Real.pi) (toTwoSphere (roundCurve x.2)) : EuclideanSpace ℝ (Fin 3)) =
      toTwoSphere (roundCurve (flipParam true x.2))
    have hf : flipParam true x.2 = -x.2 := rfl
    rw [coe_sphereTurn, one_mul, hf]
    have hc := Real.cos_sq_add_sin_sq x.2
    ext i
    fin_cases i
    · show Knot.rotX Real.pi _ 0 = _
      rw [Knot.rotX_apply_zero]
      simp [(toTwoSphere_apply _).1, roundCurve]
    · show Knot.rotX Real.pi _ 1 = _
      rw [Knot.rotX_apply_one]
      simp [(toTwoSphere_apply _).2.1, roundCurve, neg_div]
    · show Knot.rotX Real.pi _ 2 = _
      rw [Knot.rotX_apply_two]
      simp [(toTwoSphere_apply _).2.2, roundCurve, hc]

/-! ### Invariants and non-examples -/

/-- Property. Isotopic diagrams have their double points at corresponding parameters. -/
theorem apply_eq_iff {n : ℕ} {D D' : PlaneDiagram n} {σ : Equiv.Perm (Fin n)}
    {φ : Fin n → ℝ → ℝ}
    (h : Knot.SmoothAmbientIsotopic (𝓡 2)
      (fun x : Fin n × ℝ => toTwoSphere (D (σ x.1) (φ x.1 x.2)))
      (fun x : Fin n × ℝ => toTwoSphere (D' x.1 x.2))) (i j : Fin n) (s t : ℝ) :
    D' i s = D' j t ↔ D (σ i) (φ i s) = D (σ j) (φ j t) := by
  obtain ⟨-, -, ψ, -, -, h1⟩ := h
  have e1 := congrFun h1 (i, s)
  have e2 := congrFun h1 (j, t)
  simp only [Function.comp_apply] at e1 e2
  rw [← toTwoSphere_injective.eq_iff, ← e1, ← e2]
  exact (ψ 1).injective.eq_iff.trans toTwoSphere_injective.eq_iff

/-- Non-example. The figure-eight diagram is not isotopic on the sphere to the round circle. -/
theorem not_sphereIsotopic_roundPlane_kinkPlane :
    ¬ Example.roundPlane.SphereIsotopic Example.kinkPlane := by
  rintro ⟨σ, φ, hφ, h, -⟩
  obtain ⟨k, hk⟩ := roundCurve_injective
    ((apply_eq_iff h 0 0 0 Real.pi).1 (Example.kinkPlane_zero_eq_pi 0 0))
  have hmono := strictMono_of_deriv_pos (hφ 0).2.2
  have h2 := (hφ 0).2.1 0
  rw [zero_add] at h2
  have h3 := hmono Real.pi_pos
  have h4 := hmono (show Real.pi < 2 * Real.pi by linarith [Real.pi_pos])
  have hk1 : (k : ℝ) < 0 := by
    by_contra hcon
    have := mul_nonneg (not_lt.1 hcon) Real.two_pi_pos.le
    linarith
  have hk2 : (k : ℝ) ≤ -1 := by
    exact_mod_cast (show k ≤ -1 by have := (Int.cast_lt_zero (R := ℝ)).1 hk1; omega)
  nlinarith [Real.pi_pos]

/-- Property. If some component of a diagram passes nowhere over, so does one of every isotopic
diagram. -/
theorem exists_never_over {n : ℕ} {D D' : PlaneDiagram n} (h : D.SphereIsotopic D')
    (hD : ∃ i, ∀ t, ¬ D.IsOver i t) : ∃ i, ∀ t, ¬ D'.IsOver i t := by
  obtain ⟨σ, φ, -, -, hover⟩ := h
  obtain ⟨i, hi⟩ := hD
  refine ⟨σ.symm i, fun t ht => ?_⟩
  have := (hover _ _).1 ht
  rw [Equiv.apply_symm_apply] at this
  exact hi _ this

/-- Property. Isotopic diagrams turn the same way at corresponding double points. -/
theorem planeDet_pos_iff {n : ℕ} {D D' : PlaneDiagram n} {σ : Equiv.Perm (Fin n)}
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    (h : Knot.SmoothAmbientIsotopic (𝓡 2)
      (fun x : Fin n × ℝ => toTwoSphere (D (σ x.1) (φ x.1 x.2)))
      (fun x : Fin n × ℝ => toTwoSphere (D' x.1 x.2)))
    {i j : Fin n} {s t : ℝ} (hst : D' i s = D' j t) :
    0 < planeDet (deriv (D' i) s) (deriv (D' j) t) ↔
      0 < planeDet (deriv (D (σ i)) (φ i s)) (deriv (D (σ j)) (φ j t)) := by
  have hmeet := (apply_eq_iff h i j s t).1 hst
  obtain ⟨-, -, ψ, hψ, h0, h1⟩ := h
  have hd : ∀ (k : Fin n) (u : ℝ), HasDerivAt (fun x => D (σ k) (φ k x))
      (deriv (φ k) u • deriv (D (σ k)) (φ k u)) u := fun k u =>
    (((D.contDiff (σ k)).differentiable (by simp) _).hasDerivAt).scomp u
      (((hφ k).1.differentiable (by simp) _).hasDerivAt)
  have hd' : ∀ (k : Fin n) (u : ℝ), HasDerivAt (D' k) (deriv (D' k) u) u := fun k u =>
    ((D'.contDiff k).differentiable (by simp) u).hasDerivAt
  rw [SphereSigns.planeDet_pos_iff ψ hψ h0 (hd i s) (hd j t) (hd' i s) (hd' j t) hmeet
    (fun x => congrFun h1 (i, x)) (fun x => congrFun h1 (j, x)) hst]
  have hc : 0 < deriv (φ i) s * deriv (φ j) t := mul_pos ((hφ i).2.2 s) ((hφ j).2.2 t)
  have he : planeDet (deriv (φ i) s • deriv (D (σ i)) (φ i s))
      (deriv (φ j) t • deriv (D (σ j)) (φ j t)) = deriv (φ i) s * deriv (φ j) t *
        planeDet (deriv (D (σ i)) (φ i s)) (deriv (D (σ j)) (φ j t)) := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact mul_pos_iff_of_pos_left hc

/-- Property. If every over-strand of a diagram crosses its under-strand from the right, the same
holds in every isotopic diagram. -/
theorem forall_over_planeDet_pos {n : ℕ} {D D' : PlaneDiagram n} (h : D.SphereIsotopic D')
    (hD : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → D.IsOver i s →
      0 < planeDet (deriv (D i) s) (deriv (D j) t))
    (i j : Fin n) (s t : ℝ) (hst : D' i s = D' j t) (hne : ¬ SameParam i j s t)
    (ho : D'.IsOver i s) : 0 < planeDet (deriv (D' i) s) (deriv (D' j) t) := by
  obtain ⟨σ, φ, hφ, hψ, hover⟩ := h
  rw [planeDet_pos_iff hφ hψ hst]
  refine hD _ _ _ _ ((apply_eq_iff hψ i j s t).1 hst) (fun hp => hne ?_) ((hover i s).1 ho)
  exact (sameParam_reparam_iff hφ).1 (sameParam_of_apply hp)

/-- Non-example. The figure-eight diagram is not isotopic on the sphere to its mirror image. -/
theorem not_sphereIsotopic_kinkPlane_mirror :
    ¬ Example.kinkPlane.SphereIsotopic Example.kinkPlane.mirror := by
  intro h
  have hD : ∀ i j s t, Example.kinkPlane i s = Example.kinkPlane j t → ¬ SameParam i j s t →
      Example.kinkPlane.IsOver i s →
        0 < planeDet (deriv (Example.kinkPlane i) s) (deriv (Example.kinkPlane j) t) := by
    intro i j s t hst hne ho
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨hs, ht, hc, -⟩ := kinkCurve_double_point hst hne'
    show 0 < planeDet (deriv kinkCurve s) (deriv kinkCurve t)
    rw [deriv_kinkCurve, deriv_kinkCurve]
    simp only [planeDet]
    rw [kinkVelocity_det hs ht hc, (Example.kinkPlane_isOver_iff i s).1 ho]
    norm_num
  have h1 : Example.kinkPlane 0 Real.pi = Example.kinkPlane 0 0 :=
    (Example.kinkPlane_zero_eq_pi 0 0).symm
  have h2 := forall_over_planeDet_pos h hD 0 0 Real.pi 0 h1 (Example.not_sameParam_pi_zero 0 0)
    ⟨⟨0, 0, h1, Example.not_sameParam_pi_zero 0 0⟩, Example.kinkPlane_not_isOver_pi 0⟩
  have h3 : planeDet (deriv (Example.kinkPlane 0) Real.pi) (deriv (Example.kinkPlane 0) 0) = -2 :=
    Example.planeDet_deriv_kinkPlane_pi_zero 0 0
  change 0 < planeDet (deriv (Example.kinkPlane 0) Real.pi) (deriv (Example.kinkPlane 0) 0) at h2
  linarith

theorem deriv_claspedPlaneCircles (i : Fin 2) (t : ℝ) :
    deriv (claspedPlaneCircles i) t = !₂[-Real.sin t, Real.cos t] := by
  show deriv (stackedCircles i) t = _
  have h : HasDerivAt (fun x => stackedCircles i x) (!₂[-Real.sin t, Real.cos t] :
      EuclideanSpace ℝ (Fin 2)) t := by
    simp only [stackedCircles_apply]
    rw [Knot.hasDerivAt_euclidean_iff]
    intro c
    fin_cases c
    · exact (Real.hasDerivAt_cos t).const_add _
    · exact Real.hasDerivAt_sin t
  exact h.deriv

/-- Non-example. The clasped circles are not isotopic on the sphere to the same circles with the
direction of one of them reversed: the directions are part of the diagram. -/
theorem not_sphereIsotopic_clasped_reorient :
    ¬ claspedPlaneCircles.SphereIsotopic (claspedPlaneCircles.reorient ![true, false]) := by
  intro h
  have hD : ∀ i j s t, claspedPlaneCircles i s = claspedPlaneCircles j t → ¬ SameParam i j s t →
      claspedPlaneCircles.IsOver i s →
        0 < planeDet (deriv (claspedPlaneCircles i) s) (deriv (claspedPlaneCircles j) t) := by
    intro i j s t hst hne ho
    obtain ⟨-, hsin, hcos, hs2, hc2, hx⟩ := stackedLink_double_point hst hne
    rw [deriv_claspedPlaneCircles, deriv_claspedPlaneCircles]
    have key : 0 < Real.sin s * Real.cos s := by
      have hi := ho.2
      fin_cases i
      · simp at hi hx
        rw [hx]
        linarith
      · simp at hi hx
        have hc : Real.cos s = -(1 / 2) := by linarith
        have hs : Real.sin s ≠ 0 := fun h0 => by rw [h0] at hs2; norm_num at hs2
        have : Real.sin s < 0 := lt_of_le_of_ne hi hs
        rw [hc]
        linarith
    simp [planeDet, hsin, hcos]
    linarith
  have hm : claspedPlaneCircles.reorient ![true, false] 0 (-(Real.pi / 3)) =
      claspedPlaneCircles.reorient ![true, false] 1 (Real.pi - Real.pi / 3) := by
    show stackedCircles 0 (flipParam true (-(Real.pi / 3))) =
      stackedCircles 1 (flipParam false (Real.pi - Real.pi / 3))
    simp only [flipParam, cond_true, cond_false, neg_neg]
    exact stackedCircles_meet
  have hne : ¬ SameParam (0 : Fin 2) 1 (-(Real.pi / 3)) (Real.pi - Real.pi / 3) :=
    fun hp => absurd hp.1 (by decide)
  have ho : (claspedPlaneCircles.reorient ![true, false]).IsOver 0 (-(Real.pi / 3)) := by
    show claspedPlaneCircles.IsOver 0 (flipParam true (-(Real.pi / 3)))
    simp only [flipParam, cond_true, neg_neg]
    exact ⟨⟨1, _, stackedCircles_meet, fun hp => absurd hp.1 (by decide)⟩, by simp⟩
  have h2 := forall_over_planeDet_pos h hD 0 1 _ _ hm hne ho
  change 0 < planeDet (deriv (fun t => claspedPlaneCircles 0 (flipParam true t)) (-(Real.pi / 3)))
    (deriv (fun t => claspedPlaneCircles 1 (flipParam false t)) (Real.pi - Real.pi / 3)) at h2
  rw [deriv_comp_flipParam, deriv_comp_flipParam, deriv_claspedPlaneCircles, deriv_claspedPlaneCircles] at h2
  simp [planeDet, flipParam, Real.sin_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at h2
  nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]

theorem claspedPlaneCircles_over (i : Fin 2) : ∃ t, claspedPlaneCircles.IsOver i t := by
  have h1 : Real.sin (Real.pi / 3) > 0 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  fin_cases i
  · exact ⟨Real.pi / 3, ⟨1, _, PlaneExample.stackedCircles_meet,
      fun h => absurd h.1 (by decide)⟩, by simp⟩
  · refine ⟨-(Real.pi - Real.pi / 3), ⟨0, _, PlaneExample.stackedCircles_meet_neg.symm,
      fun h => absurd h.1 (by decide)⟩, ?_⟩
    have h2 : Real.sin (-(Real.pi - Real.pi / 3)) < 0 := by
      rw [Real.sin_neg, Real.sin_pi_sub]; linarith
    exact ⟨fun h => absurd h (by decide), fun h => absurd h h2.not_gt⟩

/-- Non-example. Two overlapping circles one above the other are not isotopic on the sphere to
the same curves clasped. -/
theorem not_sphereIsotopic_clasped :
    ¬ PlaneExample.stackedCircles.SphereIsotopic claspedPlaneCircles := by
  intro h
  have hD : ∃ i, ∀ t, ¬ PlaneExample.stackedCircles.IsOver i t := by
    refine ⟨0, fun s => ?_⟩
    rintro ⟨j, t, -, -, hlt⟩
    change ((j : ℕ) : ℝ) < ((0 : Fin 2) : ℕ) at hlt
    have := (Nat.cast_nonneg (α := ℝ) (j : ℕ))
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero] at hlt
    linarith
  obtain ⟨i, hi⟩ := exists_never_over h hD
  obtain ⟨t, ht⟩ := claspedPlaneCircles_over i
  exact hi t ht

end SphereIsotopySanity

end Diagram

end
