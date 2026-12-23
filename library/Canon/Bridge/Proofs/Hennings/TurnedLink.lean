/-
A link rotated in the plane of its diagram, turned over and reversed.
-/
import Canon.Bridge.Proofs.Hennings.Angles
import Canon.Bridge.Proofs.Hennings.HeightEvents
import Canon.Bridge.Proofs.Knot.Link
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Turning a link over

A link in `ℝ³` is rotated by an angle `α` about the vertical axis and by `π` about the second
axis, and its components are reversed. The projection is then the diagram rotated and reflected,
with over and under exchanged. For a suitable `α` its height is in general position.

## Main definitions

* `Knot.turnRot`: the rotations.
* `Knot.Link.turned`: the link turned over.

## Main results

* `Knot.Link.isotopicB_mapEquiv_turnRot`: the rotations do not change the link.
* `Knot.Link.exists_isHeightGeneric_turned`: a turning in general position.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Knot

/-- The rotation by `α` about the third axis followed by the one by `φ` about the second. -/
def turnRot (α φ : ℝ) : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[cos φ * (cos α * p 0 - sin α * p 1) + sin φ * p 2,
        sin α * p 0 + cos α * p 1, -sin φ * (cos α * p 0 - sin α * p 1) + cos φ * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun q => !₂[cos α * (cos φ * q 0 - sin φ * q 2) + sin α * q 1,
        -sin α * (cos φ * q 0 - sin φ * q 2) + cos α * q 1, sin φ * q 0 + cos φ * q 2]
      left_inv := fun p => by
        ext i
        fin_cases i
        · simp
          linear_combination (cos α * (cos α * p 0 - sin α * p 1)) * sin_sq_add_cos_sq φ +
            p 0 * sin_sq_add_cos_sq α
        · simp
          linear_combination (-sin α * (cos α * p 0 - sin α * p 1)) * sin_sq_add_cos_sq φ +
            p 1 * sin_sq_add_cos_sq α
        · simp
          linear_combination p 2 * sin_sq_add_cos_sq φ
      right_inv := fun q => by
        ext i
        fin_cases i
        · simp
          linear_combination (cos φ * (cos φ * q 0 - sin φ * q 2)) * sin_sq_add_cos_sq α +
            q 0 * sin_sq_add_cos_sq φ
        · simp
          linear_combination q 1 * sin_sq_add_cos_sq α
        · simp
          linear_combination (-sin φ * (cos φ * q 0 - sin φ * q 2)) * sin_sq_add_cos_sq α +
            q 2 * sin_sq_add_cos_sq φ }

theorem turnRot_apply (α φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : turnRot α φ p =
    !₂[cos φ * (cos α * p 0 - sin α * p 1) + sin φ * p 2, sin α * p 0 + cos α * p 1,
      -sin φ * (cos α * p 0 - sin α * p 1) + cos φ * p 2] := rfl

namespace Link

variable {n : ℕ}

/-- The rotations do not change the isotopy class of a link. -/
theorem isotopicB_mapEquiv_turnRot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (α φ : ℝ) :
    K.IsotopicB (K.mapEquiv (turnRot α φ)) := by
  have h0 : turnRot (0 * α) (0 * φ) = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
    ext p i
    fin_cases i <;> simp [turnRot_apply]
  have hs : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => turnRot (p.1 * α) (p.1 * φ) p.2
      := by
    refine contDiff_euclidean.2 fun j => ?_
    have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => p.2 j := fun j =>
      (contDiff_euclidean.1 contDiff_id j).comp contDiff_snd
    have ha : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => p.1 * α := contDiff_fst.mul
        contDiff_const
    have hb : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => p.1 * φ := contDiff_fst.mul
        contDiff_const
    have hu := ((ha.cos.mul (hc 0)).sub (ha.sin.mul (hc 1)))
    fin_cases j
    · exact (hb.cos.mul hu).add (hb.sin.mul (hc 2))
    · exact (ha.sin.mul (hc 0)).add (ha.cos.mul (hc 1))
    · exact (hb.sin.neg.mul hu).add (hb.cos.mul (hc 2))
  have h := K.isotopic_mapEquiv_of_family (fun u => turnRot (u * α) (u * φ)) hs
  rwa [h0, one_mul, one_mul, mapEquiv_refl] at h

/-- The link rotated by `α`, turned over and reversed, with period one. -/
abbrev turned (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (α : ℝ) : Canon.Link where
  numComponents := n
  curve i := (K.mapEquiv (turnRot α π)).toPeriodOne.reverse.curve i
  smooth i := (K.mapEquiv (turnRot α π)).toPeriodOne.reverse.smooth i
  periodic i := (K.mapEquiv (turnRot α π)).toPeriodOne.reverse.periodic i
  deriv_ne_zero i := (K.mapEquiv (turnRot α π)).toPeriodOne.reverse.deriv_ne_zero i
  eq_imp := (K.mapEquiv (turnRot α π)).toPeriodOne.reverse.eq_imp

/-- The turned link is the reverse of the rotated link of period one. -/
theorem turned_eq (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (α : ℝ) :
    K.turned α = (K.mapEquiv (turnRot α π)).toPeriodOne.reverse := rfl

variable (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (α : ℝ)

theorem turned_curve (i : Fin n) (t : ℝ) :
    (K.turned α).curve i t = turnRot α π (K i (-(2 * π * t))) := by
  show turnRot α π (K i (2 * π * -t)) = _
  rw [mul_neg]

variable {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf K)
include hD

theorem turned_abscissa (i : Fin n) (t : ℝ) :
    (K.turned α).abscissa i t =
      -(cos α * D i (-(2 * π * t)) 0 - sin α * D i (-(2 * π * t)) 1) := by
  show (K.turned α).curve i t 0 = _
  rw [turned_curve, turnRot_apply, hD.1 i]
  simp [Diagram.vertProj]

theorem turned_ordinate (i : Fin n) (t : ℝ) :
    (K.turned α).ordinate i t = sin α * D i (-(2 * π * t)) 0 + cos α * D i (-(2 * π * t)) 1 := by
  show (K.turned α).curve i t 1 = _
  rw [turned_curve, turnRot_apply, hD.1 i]
  simp [Diagram.vertProj]

omit hD in
theorem turned_height (i : Fin n) (t : ℝ) :
    (K.turned α).curve i t 2 = -K i (-(2 * π * t)) 2 := by
  rw [turned_curve, turnRot_apply]
  simp

omit hD in
/-- The coordinates of a diagram are differentiable. -/
theorem hasDerivAt_diagram (i : Fin n) (u : ℝ) (j : Fin 2) :
    HasDerivAt (fun v => D i v j) (deriv (D i) u j) u :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
    ((D.contDiff i).differentiable (by simp) u).hasDerivAt

omit hD in
/-- The velocities of a diagram are differentiable. -/
theorem hasDerivAt_deriv_diagram (i : Fin n) (u : ℝ) (j : Fin 2) :
    HasDerivAt (fun v => deriv (D i) v j) (deriv (deriv (D i)) u j) u :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
    ((contDiff_infty_iff_deriv.mp (D.contDiff i)).2.differentiable (by simp) u).hasDerivAt

omit hD in
/-- The change of parameter of a turned link. -/
theorem hasDerivAt_turnParam (t : ℝ) :
    HasDerivAt (fun v : ℝ => -(2 * π * v)) (-(2 * π)) t := by
  simpa using ((hasDerivAt_id t).const_mul (2 * π)).fun_neg

theorem deriv_turned_abscissa (i : Fin n) (t : ℝ) : deriv ((K.turned α).abscissa i) t =
    2 * π * (cos α * deriv (D i) (-(2 * π * t)) 0 - sin α * deriv (D i) (-(2 * π * t)) 1) := by
  have h := (((hasDerivAt_diagram (D := D) i (-(2 * π * t)) 0).const_mul (cos α)).fun_sub
    ((hasDerivAt_diagram (D := D) i (-(2 * π * t)) 1).const_mul (sin α))).fun_neg.comp t
      (hasDerivAt_turnParam t)
  rw [show (K.turned α).abscissa i = _ from funext (K.turned_abscissa α hD i)]
  refine (h.congr_of_eventuallyEq (.of_forall fun v => rfl)).deriv.trans ?_
  ring

theorem deriv_turned_ordinate (i : Fin n) (t : ℝ) : deriv ((K.turned α).ordinate i) t =
    -(2 * π) * (sin α * deriv (D i) (-(2 * π * t)) 0 + cos α * deriv (D i) (-(2 * π * t)) 1) := by
  have h := (((hasDerivAt_diagram (D := D) i (-(2 * π * t)) 0).const_mul (sin α)).fun_add
    ((hasDerivAt_diagram (D := D) i (-(2 * π * t)) 1).const_mul (cos α))).comp t
      (hasDerivAt_turnParam t)
  rw [show (K.turned α).ordinate i = _ from funext (K.turned_ordinate α hD i)]
  refine (h.congr_of_eventuallyEq (.of_forall fun v => rfl)).deriv.trans ?_
  ring

theorem deriv_deriv_turned_ordinate (i : Fin n) (t : ℝ) :
    deriv (deriv ((K.turned α).ordinate i)) t = (2 * π) ^ 2 *
      (sin α * deriv (deriv (D i)) (-(2 * π * t)) 0 +
        cos α * deriv (deriv (D i)) (-(2 * π * t)) 1) := by
  have h := ((((hasDerivAt_deriv_diagram (D := D) i (-(2 * π * t)) 0).const_mul (sin α)).fun_add
    ((hasDerivAt_deriv_diagram (D := D) i (-(2 * π * t)) 1).const_mul (cos α))).comp t
      (hasDerivAt_turnParam t)).const_mul (-(2 * π))
  rw [show deriv ((K.turned α).ordinate i) = _ from funext (K.deriv_turned_ordinate α hD i)]
  refine (h.congr_of_eventuallyEq (.of_forall fun v => rfl)).deriv.trans ?_
  ring

/-- Points of the turned projection agree exactly when those of the diagram do. -/
theorem shadow_turned_eq_iff {i j : Fin n} {s t : ℝ} :
    (K.turned α).shadow i s = (K.turned α).shadow j t ↔
      D i (-(2 * π * s)) = D j (-(2 * π * t)) := by
  rw [Canon.Link.shadow_eq (K.turned α), Canon.Link.shadow_eq (K.turned α), Prod.ext_iff,
    K.turned_abscissa α hD, K.turned_abscissa α hD, K.turned_ordinate α hD,
    K.turned_ordinate α hD]
  constructor
  · rintro ⟨h1, h2⟩
    ext l
    fin_cases l
    · show D i (-(2 * π * s)) 0 = D j (-(2 * π * t)) 0
      linear_combination (-cos α) * h1 + sin α * h2 -
        (D i (-(2 * π * s)) 0 - D j (-(2 * π * t)) 0) * sin_sq_add_cos_sq α
    · show D i (-(2 * π * s)) 1 = D j (-(2 * π * t)) 1
      linear_combination sin α * h1 + cos α * h2 -
        (D i (-(2 * π * s)) 1 - D j (-(2 * π * t)) 1) * sin_sq_add_cos_sq α
  · intro h
    simp [h]

omit hD in
/-- Congruent parameters of period one are the same parameters of period `2π`. -/
theorem congr_iff_sameParam {i j : Fin n} {s t : ℝ} :
    (j = i ∧ ∃ z : ℤ, s = t + z) ↔ Diagram.SameParam i j (-(2 * π * s)) (-(2 * π * t)) := by
  constructor
  · rintro ⟨rfl, z, rfl⟩
    exact ⟨rfl, -z, by push_cast; ring⟩
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, -k, mul_left_cancel₀ (two_pi_pos.ne') ?_⟩
    push_cast
    linear_combination -hk

/-- The double points of the turned link lie over the crossings of the diagram. -/
theorem isDoublePoint_turned_iff (i : Fin n) (t : ℝ) :
    (K.turned α).IsDoublePoint (i, t) ↔ D i (-(2 * π * t)) ∈ D.crossings := by
  constructor
  · rintro ⟨⟨j, u⟩, -, hne, h⟩
    exact D.mem_crossings (((K.shadow_turned_eq_iff α hD).1 h).symm) fun hs =>
      hne ((congr_iff_sameParam).2 hs)
  · rintro ⟨i', j', s, u, hs, hu, hne⟩
    by_cases h : Diagram.SameParam i i' (-(2 * π * t)) s
    · have hne' : ¬ Diagram.SameParam i j' (-(2 * π * t)) u := fun h' => hne (h.symm.trans h')
      refine Canon.Link.isDoublePoint_of_shadow_eq_of_not_congr (j := j') (u := -u / (2 * π))
        ((K.shadow_turned_eq_iff α hD).2 ?_) fun hc => hne' ?_
      · rw [show -(2 * π * (-u / (2 * π))) = u by field_simp]
        exact hu.symm
      · have := (congr_iff_sameParam (n := n)).1 hc
        rwa [show -(2 * π * (-u / (2 * π))) = u by field_simp] at this
    · refine Canon.Link.isDoublePoint_of_shadow_eq_of_not_congr (j := i') (u := -s / (2 * π))
        ((K.shadow_turned_eq_iff α hD).2 ?_) fun hc => h ?_
      · rw [show -(2 * π * (-s / (2 * π))) = s by field_simp]
        exact hs.symm
      · have := (congr_iff_sameParam (n := n)).1 hc
        rwa [show -(2 * π * (-s / (2 * π))) = s by field_simp] at this

/-- The cross product of two velocities of the turned projection. -/
theorem planeCross_turned (i j : Fin n) (s t : ℝ) :
    Canon.Link.planeCross (deriv ((K.turned α).shadow i) s) (deriv ((K.turned α).shadow j) t) =
      -((2 * π) ^ 2) *
        Diagram.planeDet (deriv (D i) (-(2 * π * s))) (deriv (D j) (-(2 * π * t))) := by
  rw [Canon.Link.deriv_shadow_eq (K.turned α), Canon.Link.deriv_shadow_eq (K.turned α),
    K.deriv_turned_abscissa α hD, K.deriv_turned_abscissa α hD, K.deriv_turned_ordinate α hD,
    K.deriv_turned_ordinate α hD, Canon.Link.planeCross, Diagram.planeDet]
  linear_combination -((2 * π) ^ 2 * (deriv (D i) (-(2 * π * s)) 0 *
    deriv (D j) (-(2 * π * t)) 1 - deriv (D i) (-(2 * π * s)) 1 *
    deriv (D j) (-(2 * π * t)) 0)) * sin_sq_add_cos_sq α

/-- The projection of the turned link is in general position. -/
theorem isGeneric_turned : (K.turned α).IsGeneric := by
  refine ⟨fun i t h => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne h => ?_⟩
  · rw [Canon.Link.deriv_shadow_eq, Prod.mk_eq_zero, K.deriv_turned_abscissa α hD,
      K.deriv_turned_ordinate α hD] at h
    have h1 := (mul_eq_zero.1 h.1).resolve_left two_pi_pos.ne'
    have h2 := (mul_eq_zero.1 h.2).resolve_left (neg_ne_zero.2 two_pi_pos.ne')
    refine D.deriv_ne_zero i (-(2 * π * t)) ?_
    ext l
    fin_cases l
    · show deriv (D i) (-(2 * π * t)) 0 = 0
      linear_combination cos α * h1 + sin α * h2 -
        deriv (D i) (-(2 * π * t)) 0 * sin_sq_add_cos_sq α
    · show deriv (D i) (-(2 * π * t)) 1 = 0
      linear_combination (-sin α) * h1 + cos α * h2 -
        deriv (D i) (-(2 * π * t)) 1 * sin_sq_add_cos_sq α
  · have same : ∀ p q : Fin n × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
        Diagram.SameParam p.1 q.1 (-(2 * π * p.2)) (-(2 * π * q.2)) → p = q := by
      intro p q hp hq h
      obtain ⟨h1, z, hz⟩ := (congr_iff_sameParam (n := n)).2 h
      have h3 : (z : ℝ) < 1 := by linarith [hp.2, hq.1]
      have h4 : (-1 : ℝ) < z := by linarith [hp.1, hq.2]
      have h3' : z < (1 : ℤ) := by exact_mod_cast h3
      have h4' : (-1 : ℤ) < z := by exact_mod_cast h4
      rw [show z = 0 by omega, Int.cast_zero, add_zero] at hz
      exact Prod.ext h1.symm hz
    rcases D.no_triple ((K.shadow_turned_eq_iff α hD).1 hpq)
        (((K.shadow_turned_eq_iff α hD).1 hpq).symm.trans ((K.shadow_turned_eq_iff α hD).1 hpr))
      with h | h | h
    · exact .inl (same p q hp hq h)
    · exact .inr (.inr (same q r hq hr h))
    · exact .inr (.inl (same p r hp hr h))
  · rw [K.planeCross_turned α hD]
    refine mul_ne_zero (by simp [pi_ne_zero]) (D.planeDet_deriv_ne_zero
      ((K.shadow_turned_eq_iff α hD).1 h) fun hs => hne ?_)
    obtain ⟨h1, z, hz⟩ := (congr_iff_sameParam (n := n)).2 hs
    have h3 : (z : ℝ) < 1 := by linarith [hp.2, hq.1]
    have h4 : (-1 : ℝ) < z := by linarith [hp.1, hq.2]
    have h3' : z < (1 : ℤ) := by exact_mod_cast h3
    have h4' : (-1 : ℤ) < z := by exact_mod_cast h4
    rw [show z = 0 by omega, Int.cast_zero, add_zero] at hz
    exact Prod.ext h1.symm hz

/-- For some angle the height of the turned link is in general position. -/
theorem exists_isHeightGeneric_turned : ∃ α, (K.turned α).IsHeightGeneric := by
  have hcount : ∀ i, {u | D i u ∈ D.crossings}.Countable := by
    intro i
    have e : {u | D i u ∈ D.crossings} = ⋃ p ∈ D.crossings, {u | D i u = p} := by
      ext u
      simp
    rw [e]
    refine D.finite_crossings.countable.biUnion fun p hp => ?_
    obtain ⟨i', j', s, t, hs, ht, hne⟩ := hp
    refine ((countable_range fun z : ℤ => s + z * (2 * π)).union
      (countable_range fun z : ℤ => t + z * (2 * π))).mono fun u (hu : D i u = p) => ?_
    have key : ∀ {l : Fin n} {v : ℝ}, Diagram.SameParam i l u v →
        u ∈ Set.range fun z : ℤ => v + z * (2 * π) := fun ⟨_, z, hz⟩ => ⟨z, by simp only; linarith⟩
    rcases D.no_triple (hu.trans hs.symm) (hs.trans ht.symm) with h | h | h
    · exact .inl (key h)
    · exact absurd h hne
    · exact .inr (key h)
  obtain ⟨α, -, hα⟩ := exists_angle_regular (fun i u => deriv (D i) u 0)
    (fun i u => deriv (D i) u 1) (fun i u => deriv (deriv (D i)) u 0)
    (fun i u => deriv (deriv (D i)) u 1) (fun i u => hasDerivAt_deriv_diagram i u 0)
    (fun i u => hasDerivAt_deriv_diagram i u 1)
    (fun i u => by
      by_contra h
      simp only [not_or, not_not] at h
      exact D.deriv_ne_zero i u (by ext l; fin_cases l <;> simp [h.1, h.2]))
    (fun i => {u | D i u ∈ D.crossings}) hcount
  refine ⟨α, K.isGeneric_turned α hD, fun i t h => ?_, fun i t h => ?_⟩ <;>
    rw [K.deriv_turned_ordinate α hD] at h <;>
    have h' := hα i _ ((mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 two_pi_pos.ne'))
  · rw [K.deriv_deriv_turned_ordinate α hD]
    exact mul_ne_zero (pow_ne_zero _ two_pi_pos.ne') h'.1
  · rw [K.isDoublePoint_turned_iff α hD]
    exact h'.2

end Link

end Knot

end
