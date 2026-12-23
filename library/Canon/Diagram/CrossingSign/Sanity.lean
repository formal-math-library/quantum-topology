/-
Tests for the sign of a crossing of a plane diagram.
-/
import Canon.Diagram.CrossingSign
import Canon.Lemmas.Diagram.CurveFamilies
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneSymmetry
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.LinearAlgebra.Orientation

/-!
# Tests for the sign of a crossing

* The sign is computed from any parameters of the upper and of the lower branch, it is `1` or
  `-1`, and it is the value of `Diagram.PlaneDiagram.localWrithe` at the crossing point.
* The positivity condition is the one of Mathlib: the two velocities form a basis with the
  orientation of the coordinate basis, and a velocity of the lower branch that is the velocity of
  the upper branch turned counterclockwise through an angle between `0` and `π` gives the sign `1`.
* Examples: the two figure eight diagrams and the two diagrams of linked circles.
* Switching the crossings changes all signs, reversing all components changes none, and reversing
  one of two linked circles changes the signs of their crossings.
-/

namespace Diagram.PlaneDiagram.crossingSign

open Module

variable {n : ℕ}

/-! ### The sign through the two branches -/

/-- The sign of a crossing is read off from any parameters of its upper and of its lower branch:
the choice of the parameters in the definition does not matter. -/
theorem eq_ite_planeDet (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (ho : D.IsOver i s) :
    D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ =
      if 0 < planeDet (deriv (D i) s) (deriv (D j) t) then 1 else -1 := by
  have hu : ¬ D.IsOver j t := (D.isOver_xor h hne).1 ho
  unfold crossingSign
  by_cases hpos : 0 < planeDet (deriv (D i) s) (deriv (D j) t)
  · rw [if_pos hpos, if_pos ⟨i, j, s, t, rfl, h.symm, ho, hu, hpos⟩]
  · rw [if_neg hpos, if_neg]
    rintro ⟨i', j', s', t', h1, h2, ho', hu', hpos'⟩
    rw [D.planeDet_eq_of_over h hne ho h1 h2 ho' hu'] at hpos'
    exact hpos hpos'

/-- A crossing is positive exactly when the velocity of the lower branch points to the left of the
velocity of the upper branch. -/
theorem eq_one_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (ho : D.IsOver i s) :
    D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ = 1 ↔
      0 < planeDet (deriv (D i) s) (deriv (D j) t) := by
  rw [eq_ite_planeDet D h hne ho]
  split_ifs with hpos
  · exact iff_of_true rfl hpos
  · exact iff_of_false (by decide) hpos

/-- A crossing is negative exactly when the velocity of the lower branch points to the right of
the velocity of the upper branch. -/
theorem eq_neg_one_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (ho : D.IsOver i s) :
    D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ = -1 ↔
      planeDet (deriv (D i) s) (deriv (D j) t) < 0 := by
  have hd := D.planeDet_deriv_ne_zero h hne
  rw [eq_ite_planeDet D h hne ho]
  split_ifs with hpos
  · exact iff_of_false (by decide) (not_lt.2 hpos.le)
  · exact iff_of_true rfl (lt_of_le_of_ne (not_lt.1 hpos) hd)

/-- The sign of a crossing is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one (D : PlaneDiagram n) (c : D.crossings) :
    D.crossingSign c = 1 ∨ D.crossingSign c = -1 := by
  unfold crossingSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sign of a crossing is never `0`, and its square is `1`. -/
theorem ne_zero_and_sq (D : PlaneDiagram n) (c : D.crossings) :
    D.crossingSign c ≠ 0 ∧ D.crossingSign c ^ 2 = 1 := by
  rcases eq_one_or_eq_neg_one D c with h | h <;> rw [h] <;> decide

/-- The sign of a crossing is the local writhe of the diagram at the crossing point. -/
theorem eq_localWrithe (D : PlaneDiagram n) (c : D.crossings) :
    D.crossingSign c = D.localWrithe c := by
  obtain ⟨p, hp⟩ := c
  obtain ⟨i, j, s, t, rfl, h2, hne, ho, -⟩ := D.exists_over_of_mem_crossings hp
  rw [D.localWrithe_of_over h2.symm hne ho]
  exact eq_ite_planeDet D h2.symm hne ho

/-- The writhe of a diagram is the sum of the signs of its crossings. -/
theorem writhe_eq_finsum (D : PlaneDiagram n) :
    D.writhe = ∑ᶠ c : D.crossings, D.crossingSign c := by
  rw [writhe, ← finsum_set_coe_eq_finsum_mem]
  exact finsum_congr fun c => (eq_localWrithe D c).symm

/-! ### Positive orientation and rotations in the sense of Mathlib -/

/-- The determinant used for the sign is the determinant in the coordinate basis of the plane. -/
theorem planeDet_eq_det (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![u, v] := by
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, planeDet]
  ring

/-- A crossing is positive exactly when the velocities of the upper and of the lower branch, in
this order, are a basis of the plane with the orientation of the coordinate basis. -/
theorem eq_one_iff_orientation (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (ho : D.IsOver i s) :
    D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ = 1 ↔
      ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
        b 0 = deriv (D i) s ∧ b 1 = deriv (D j) t ∧
          b.orientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
  rw [eq_one_iff D h hne ho, planeDet_eq_det]
  constructor
  · intro hpos
    have hli := D.transversal h hne
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb : ⇑b = ![deriv (D i) s, deriv (D j) t] :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    refine ⟨b, by rw [hb]; rfl, by rw [hb]; rfl, ?_⟩
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, hb]
    exact hpos
  · rintro ⟨b, h0, h1, hb⟩
    rw [eq_comm, Basis.orientation_eq_iff_det_pos] at hb
    have hb' : ⇑b = ![deriv (D i) s, deriv (D j) t] := by
      funext k
      fin_cases k
      · exact h0
      · exact h1
    rwa [hb'] at hb

/-- The determinant of a vector `u` and a multiple of `u` turned through the angle `θ`, for the
rotations of the plane with the orientation of the coordinate basis. -/
theorem planeDet_rotation [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] (θ : Real.Angle)
    (r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    planeDet u (r • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rotation θ u) =
      r * (θ.sin * ‖u‖ ^ 2) := by
  rw [planeDet_eq_det, ← Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    ← Orientation.areaForm_to_volumeForm, map_smul, Orientation.rotation_apply, map_add, map_smul,
    map_smul, Orientation.areaForm_apply_self, Orientation.areaForm_rightAngleRotation_right,
    real_inner_self_eq_norm_sq]
  simp

/-- A crossing is positive exactly when the velocity of the lower branch is a positive multiple of
the velocity of the upper branch turned counterclockwise through an angle strictly between `0` and
`π`. -/
theorem eq_one_iff_rotation [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] (D : PlaneDiagram n)
    {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t) (ho : D.IsOver i s) :
    D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ = 1 ↔
      ∃ θ r : ℝ, 0 < θ ∧ θ < Real.pi ∧ 0 < r ∧ deriv (D j) t =
        r • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rotation θ (deriv (D i) s) := by
  have hu : 0 < ‖deriv (D i) s‖ ^ 2 := pow_pos (norm_pos_iff.2 (D.deriv_ne_zero i s)) 2
  rw [eq_one_iff D h hne ho]
  constructor
  · intro hpos
    obtain ⟨r, hr, hv⟩ := ((EuclideanSpace.basisFun (Fin 2)
      ℝ).toBasis.orientation.oangle_eq_iff_eq_pos_smul_rotation_of_ne_zero
      (D.deriv_ne_zero i s) (D.deriv_ne_zero j t) _).1 rfl
    set θ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.oangle (deriv (D i) s)
      (deriv (D j) t)
    rw [hv, planeDet_rotation] at hpos
    have hsin : 0 < Real.sin θ.toReal := by
      rw [Real.Angle.sin_toReal]
      exact (mul_pos_iff_of_pos_right hu).1 ((mul_pos_iff_of_pos_left hr).1 hpos)
    refine ⟨θ.toReal, r, ?_, ?_, hr, ?_⟩
    · by_contra hθ
      exact absurd hsin (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hθ)
        (Real.Angle.neg_pi_lt_toReal θ).le))
    · refine lt_of_le_of_ne (Real.Angle.toReal_le_pi θ) fun hθ => ?_
      rw [hθ, Real.sin_pi] at hsin
      exact lt_irrefl _ hsin
    · rw [Real.Angle.coe_toReal]
      exact hv
  · rintro ⟨θ, r, hθ, hθ', hr, hv⟩
    rw [hv, planeDet_rotation, Real.Angle.sin_coe]
    exact mul_pos hr (mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ hθ') hu)

/-- A clockwise turn through an angle strictly between `0` and `π` from the velocity of the upper
branch to the velocity of the lower branch gives a negative crossing. -/
theorem eq_neg_one_of_rotation [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t)
    (ho : D.IsOver i s) {θ r : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi) (hr : 0 < r)
    (hv : deriv (D j) t = r • (EuclideanSpace.basisFun (Fin 2)
      ℝ).toBasis.orientation.rotation (-θ : ℝ) (deriv (D i) s)) :
    D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ = -1 := by
  have hu : 0 < ‖deriv (D i) s‖ ^ 2 := pow_pos (norm_pos_iff.2 (D.deriv_ne_zero i s)) 2
  rw [eq_neg_one_iff D h hne ho, hv, planeDet_rotation, Real.Angle.sin_coe, Real.sin_neg]
  have := mul_pos hr (mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ hθ') hu)
  linarith

/-! ### Examples -/

/-- The figure eight `t ↦ (cos t, sin 2t)`, which runs through the origin at the parameters
`π / 2` and `3π / 2`, with the branch through `π / 2` passing over. -/
noncomputable def curlPos : PlaneDiagram 1 where
  toFun := PlaneCurve.eightFamily
  contDiff' := PlaneCurve.contDiff_eightFamily
  periodic' := PlaneCurve.periodic_eightFamily
  deriv_ne_zero' := PlaneCurve.deriv_eightFamily_ne_zero
  transversal' := PlaneCurve.transversal_eightFamily
  no_triple' := PlaneCurve.no_triple_eightFamily
  IsOver := fun _ s => Real.sin s = 1
  isOver_periodic' := fun _ t => by rw [Real.sin_add_two_pi]
  isOver_crossing' := PlaneCurve.eightFamily_over_crossing (Or.inl rfl)
  isOver_xor' := PlaneCurve.eightFamily_over_xor (Or.inl rfl)

/-- The figure eight with the branch through the parameter `3π / 2` passing over. -/
noncomputable def curlNeg : PlaneDiagram 1 where
  toFun := PlaneCurve.eightFamily
  contDiff' := PlaneCurve.contDiff_eightFamily
  periodic' := PlaneCurve.periodic_eightFamily
  deriv_ne_zero' := PlaneCurve.deriv_eightFamily_ne_zero
  transversal' := PlaneCurve.transversal_eightFamily
  no_triple' := PlaneCurve.no_triple_eightFamily
  IsOver := fun _ s => Real.sin s = -1
  isOver_periodic' := fun _ t => by rw [Real.sin_add_two_pi]
  isOver_crossing' := PlaneCurve.eightFamily_over_crossing (Or.inr rfl)
  isOver_xor' := PlaneCurve.eightFamily_over_xor (Or.inr rfl)

/-- Two unit circles with centres `(0, 0)` and `(1, 0)`, which cross at `(1/2, √3/2)` and at
`(1/2, -√3/2)`; the first circle passes over the second at the upper point and under it at the
lower point. -/
noncomputable def hopfPos : PlaneDiagram 2 where
  toFun := PlaneCurve.crossedCircles
  contDiff' := PlaneCurve.contDiff_crossedCircles
  periodic' := PlaneCurve.periodic_crossedCircles
  deriv_ne_zero' := PlaneCurve.deriv_crossedCircles_ne_zero
  transversal' := PlaneCurve.transversal_crossedCircles
  no_triple' := PlaneCurve.no_triple_crossedCircles
  IsOver := PlaneCurve.crossedOver (-1)
  isOver_periodic' := PlaneCurve.crossedOver_periodic (-1)
  isOver_crossing' := PlaneCurve.crossedOver_crossing (-1)
  isOver_xor' := PlaneCurve.crossedOver_xor (neg_ne_zero.2 one_ne_zero)

/-- The same two circles with the other choice at both crossings. -/
noncomputable def hopfNeg : PlaneDiagram 2 where
  toFun := PlaneCurve.crossedCircles
  contDiff' := PlaneCurve.contDiff_crossedCircles
  periodic' := PlaneCurve.periodic_crossedCircles
  deriv_ne_zero' := PlaneCurve.deriv_crossedCircles_ne_zero
  transversal' := PlaneCurve.transversal_crossedCircles
  no_triple' := PlaneCurve.no_triple_crossedCircles
  IsOver := PlaneCurve.crossedOver 1
  isOver_periodic' := PlaneCurve.crossedOver_periodic 1
  isOver_crossing' := PlaneCurve.crossedOver_crossing 1
  isOver_xor' := PlaneCurve.crossedOver_xor one_ne_zero

/-- The figure eight has one crossing, the origin, whichever branch passes over. -/
theorem crossings_curl : curlPos.crossings = {0} ∧ curlNeg.crossings = {0} :=
  ⟨Set.ext fun p => PlaneCurve.eightFamily_double_iff p,
    Set.ext fun p => PlaneCurve.eightFamily_double_iff p⟩

/-- The crossing of `curlPos` is positive: there the upper branch has velocity `(-1, -2)` and the
lower branch has velocity `(1, -2)`, which points to its left. -/
theorem curlPos_sign (c : curlPos.crossings) : curlPos.crossingSign c = 1 := by
  obtain ⟨p, hp⟩ := c
  obtain rfl : p = 0 := by rwa [crossings_curl.1] at hp
  unfold crossingSign
  rw [if_pos]
  exact (PlaneCurve.eightFamily_pos_iff (Or.inl rfl) 0).2 ⟨rfl, rfl⟩

/-- The crossing of `curlNeg` is negative, so it is not positive. -/
theorem curlNeg_sign (c : curlNeg.crossings) :
    curlNeg.crossingSign c = -1 ∧ curlNeg.crossingSign c ≠ 1 := by
  obtain ⟨p, hp⟩ := c
  obtain rfl : p = 0 := by rwa [crossings_curl.2] at hp
  have key : curlNeg.crossingSign ⟨0, hp⟩ = -1 := by
    unfold crossingSign
    rw [if_neg]
    intro h1
    have h3 := ((PlaneCurve.eightFamily_pos_iff (Or.inr rfl) 0).1 h1).2
    norm_num at h3
  rw [key]
  exact ⟨rfl, by decide⟩

/-- On the two crossing circles, with the upper branches chosen by the sign of `σ`, every crossing
has the sign opposite to the sign of `σ`. -/
theorem crossedCircles_sign {D : PlaneDiagram 2} {σ : ℝ}
    (hD : D.toFun = PlaneCurve.crossedCircles)
    (ho : ∀ i s, D.IsOver i s ↔ PlaneCurve.crossedOver σ i s) (c : D.crossings) :
    D.crossingSign c = if 0 < σ then -1 else 1 := by
  have e : ∀ i, D i = PlaneCurve.crossedCircles i := fun i => congrFun hD i
  obtain ⟨p, hp⟩ := c
  obtain ⟨i, j, s, t, rfl, h2, hne, hover, -⟩ := D.exists_over_of_mem_crossings hp
  have h : D i s = D j t := h2.symm
  have h' : PlaneCurve.crossedCircles i s = PlaneCurve.crossedCircles j t := by rw [← e, ← e, h]
  have hdet : planeDet (deriv (D i) s) (deriv (D j) t) =
      -(Real.sin s * (2 * ((i : ℕ) : ℝ) - 1)) := by
    rw [e, e]
    exact PlaneCurve.det_deriv_crossedCircles h' hne
  have hpos := ((ho i s).1 hover).2
  rw [eq_ite_planeDet D h hne hover, hdet]
  by_cases hσ : 0 < σ
  · have h3 : 0 < Real.sin s * (2 * ((i : ℕ) : ℝ) - 1) := by
      by_contra h4
      exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hσ.le (not_lt.1 h4)))
    rw [if_pos hσ, if_neg (by linarith)]
  · have h3 : Real.sin s * (2 * ((i : ℕ) : ℝ) - 1) < 0 := by
      by_contra h4
      exact absurd hpos (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hσ) (not_lt.1 h4)))
    rw [if_neg hσ, if_pos (by linarith)]

/-- Both crossings of the linked circles `hopfPos` are positive. -/
theorem hopfPos_sign (c : hopfPos.crossings) : hopfPos.crossingSign c = 1 := by
  rw [crossedCircles_sign (σ := -1) rfl (fun _ _ => Iff.rfl) c, if_neg (by norm_num)]

/-- Both crossings of the linked circles `hopfNeg` are negative. -/
theorem hopfNeg_sign (c : hopfNeg.crossings) : hopfNeg.crossingSign c = -1 := by
  rw [crossedCircles_sign (σ := 1) rfl (fun _ _ => Iff.rfl) c, if_pos one_pos]

/-! ### Switching crossings and reversing components -/

/-- Switching all crossings of a diagram changes the sign of each of them. -/
theorem mirror_sign (D : PlaneDiagram n) (c : D.crossings) (c' : D.mirror.crossings)
    (hc : (c' : EuclideanSpace ℝ (Fin 2)) = c) :
    D.mirror.crossingSign c' = -D.crossingSign c := by
  rw [eq_localWrithe, eq_localWrithe, hc, localWrithe_mirror]

/-- Reversing the direction of all components of a diagram does not change the sign of a crossing:
both velocities change sign, and the orientation of the pair stays. -/
theorem reverse_sign (D : PlaneDiagram n) (c : D.crossings) (c' : D.reverse.crossings)
    (hc : (c' : EuclideanSpace ℝ (Fin 2)) = c) :
    D.reverse.crossingSign c' = D.crossingSign c := by
  rw [eq_localWrithe, eq_localWrithe, hc, localWrithe_reverse]

/-- Reversing the direction of some components multiplies the sign of a crossing by `-1` when
exactly one of its two branches is reversed: the sign depends on the directions. -/
theorem reorient_sign (D : PlaneDiagram n) (ε : Fin n → Bool) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) (c' : (D.reorient ε).crossings)
    (hc : (c' : EuclideanSpace ℝ (Fin 2)) = D i s) :
    (D.reorient ε).crossingSign c' =
      (if ε i = ε j then 1 else -1) * D.crossingSign ⟨D i s, D.mem_crossings h hne⟩ := by
  rw [eq_localWrithe, eq_localWrithe, hc, D.localWrithe_reorient ε h hne]

/-- Reversing one of the two linked circles of `hopfPos` makes both crossings negative. -/
theorem hopfPos_reorient_sign (ε : Fin 2 → Bool) (c : (hopfPos.reorient ε).crossings) :
    (hopfPos.reorient ε).crossingSign c = if ε 0 = ε 1 then 1 else -1 := by
  have hc : (c : EuclideanSpace ℝ (Fin 2)) ∈ hopfPos.crossings := by
    rw [← crossings_reorient hopfPos ε]
    exact c.2
  obtain ⟨i, j, s, t, h1, h2, hne⟩ := hc
  have h : hopfPos i s = hopfPos j t := h1.trans h2.symm
  have hij := (PlaneCurve.crossedCircles_double h hne).1
  rw [reorient_sign hopfPos ε h hne c h1.symm, hopfPos_sign, mul_one]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rfl
  · by_cases h01 : ε 0 = ε 1
    · exact (if_pos h01.symm).trans (if_pos h01).symm
    · exact (if_neg fun h' => h01 h'.symm).trans (if_neg h01).symm
  · exact absurd rfl hij

end Diagram.PlaneDiagram.crossingSign
