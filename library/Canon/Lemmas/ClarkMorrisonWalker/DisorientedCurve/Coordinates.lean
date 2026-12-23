/-
Coordinates of closed disoriented one-manifolds, and their signs along the pieces.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Directions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Coordinates of closed disoriented one-manifolds

At every point of a closed disoriented one-manifold there is a coordinate, a function that grows in
the preferred direction, and along a curve it has the sign that the velocity of the curve says.
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve

variable {X : DisorientedCurve} {x : X.carrier} {φ : X.carrier → ℝ}

/-- There is a coordinate at a point which is no mark. -/
theorem IsPositive.exists_isCoordinate {v : TangentSpace (𝓡 1) x} (hv : X.IsPositive x v) :
    ∃ φ, X.IsCoordinate φ x := by
  let e : X.carrier → EuclideanSpace ℝ (Fin 1) := extChartAt (𝓡 1) x
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e x
  have he : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ e x := contMDiffAt_extChartAt
  have hD : Injective D :=
    (isInvertible_mfderiv_extChartAt (I := 𝓡 1) (mem_extChartAt_source x)).injective
  let w : EuclideanSpace ℝ (Fin 1) := D v
  have hw : w ≠ 0 := fun h => hv.ne_zero (hD (h.trans (map_zero D).symm))
  let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ w
  have hd : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (fun y => ℓ (e y) - ℓ (e x)) x (ℓ.comp D) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) (fun y => ℓ y - ℓ (e x)) (e x)
        ℓ := (ℓ.hasFDerivAt.sub_const _).hasMFDerivAt
    exact h1.comp x (he.mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨fun y => ℓ (e y) - ℓ (e x), ?_, sub_self _, fun v' hv' => ?_⟩
  · exact (ℓ.contDiff.sub contDiff_const).contDiffAt.contMDiffAt.comp x he
  · rcases hv' with hv' | ⟨h, -⟩
    · obtain ⟨c, hc, rfl⟩ := hv.iff_exists_smul.1 hv'
      let u : EuclideanSpace ℝ (Fin 1) := v
      have h1 : ℓ (D (c • u)) = c • ℓ (D u) := by rw [map_smul, map_smul]
      rw [hd.mfderiv]
      exact (smul_pos hc (real_inner_self_pos.2 hw)).trans_eq h1.symm
    · exact (hv.1 h).elim

/-- There is a coordinate at a mark. -/
theorem exists_isCoordinate_of_mem_mark (hx : x ∈ X.mark) : ∃ φ, X.IsCoordinate φ x := by
  obtain ⟨U, hU, φ, hφ, h0, -, hf, -, -⟩ := X.disorientation.exists_defining_function x hx
  refine ⟨φ, (hφ x (mem_of_mem_nhds hU)).contMDiffAt hU, (h0 x (mem_of_mem_nhds hU)).2 hx,
    fun v hv => ?_⟩
  rcases hv with ⟨h, -⟩ | ⟨h, hv⟩
  · exact (h hx).elim
  · rw [if_pos rfl, hf x (mem_of_mem_nhds hU)] at hv
    exact hv

/-- Along a curve a coordinate has the derivative that the velocity of the curve says. -/
theorem IsCoordinate.hasDerivWithinAt {γ : ℝ → X.carrier} {t : ℝ} (hφ : X.IsCoordinate φ (γ t))
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => φ (γ u)) (mvfderiv (𝓡 1) φ (γ t) (X.velocity γ t)) (Icc 0 1) t := by
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ (γ t)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) γ (Icc 0 1) t
  have hm : HasFDerivWithinAt (fun u => φ (γ u)) (D.comp L) (Icc 0 1) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (HasMFDerivAt.comp_hasMFDerivWithinAt t
      (hφ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      (hγ.mdifferentiableOn (by simp) t ht).hasMFDerivWithinAt)
  exact hm.hasDerivWithinAt

/-- Close to a simple zero a function is positive on the side that its derivative says. -/
theorem eventually_pos_iff_mul_sub_pos {f : ℝ → ℝ} {f' t : ℝ} {A : Set ℝ}
    (h : HasDerivWithinAt f f' A t) (h0 : f t = 0) (h1 : f' ≠ 0) :
    ∀ᶠ u in 𝓝[A] t, 0 < f u ↔ 0 < f' * (u - t) := by
  have h2 := (hasDerivWithinAt_iff_tendsto_slope.1 h).mul_const f'
  have h3 := eventually_nhdsWithin_iff.1 (h2.eventually_const_lt (mul_self_pos.2 h1))
  filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with u hu hA
  obtain rfl | hut := eq_or_ne u t
  · simp [h0]
  · refine pos_iff_pos_of_mul_pos ?_
    have h4 : f u * (f' * (u - t)) = slope f t u * f' * ((u - t) * (u - t)) := by
      have := sub_ne_zero.2 hut
      rw [slope_def_field, h0]
      field_simp
      ring
    rw [h4]
    exact mul_pos (hu ⟨hA, hut⟩) (mul_self_pos.2 (sub_ne_zero.2 hut))

/-- At a mark, the derivative of a coordinate has on a vector the sign of the side to which the
vector points. -/
theorem IsCoordinate.mvfderiv_of_pointsToSide {v : TangentSpace (𝓡 1) x} {b : Bool}
    (hφ : X.IsCoordinate φ x) (hv : X.PointsToSide x v b) :
    mvfderiv (𝓡 1) φ x v ≠ 0 ∧ (0 < mvfderiv (𝓡 1) φ x v ↔ b = true) := by
  obtain ⟨h, hv⟩ := hv
  have h1 := hφ.pos _ (Or.inr ⟨h, by rwa [if_pos rfl]⟩)
  cases b
  · have h2 : mvfderiv (𝓡 1) φ x v < 0 := neg_pos.1 (h1.trans_eq (map_neg (mvfderiv (𝓡 1) φ x) v))
    exact ⟨h2.ne, by simp [h2.le]⟩
  · exact ⟨h1.ne', iff_of_true h1 rfl⟩

namespace Parametrisation

variable {S : DisorientedSmoothing} (P : X.Parametrisation S)

/-- Close to an inner point of an interval, a coordinate at this point is positive at later
times. -/
theorem eventually_interval {i : S.Source × Bool} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hφ : X.IsCoordinate φ (P.interval i t)) :
    ∀ᶠ u in 𝓝[Icc 0 1] t, 0 < φ (P.interval i u) ↔ t < u := by
  have h0 := hφ.hasDerivWithinAt (P.contMDiffOn_interval i) (Ioo_subset_Icc_self ht)
  have h1 : 0 < mvfderiv (𝓡 1) φ _ _ := hφ.pos _ (Or.inl (P.isPositive_interval i t ht))
  filter_upwards [eventually_pos_iff_mul_sub_pos h0 hφ.eq_zero h1.ne'] with u hu
  exact hu.trans ((mul_pos_iff_of_pos_left h1).trans sub_pos)

/-- Close to the start of an interval, a coordinate at the source is positive if the interval
starts at the side of the fringe. -/
theorem eventually_interval_zero {i : S.Source × Bool} (hφ : X.IsCoordinate φ (P.interval i 0)) :
    ∀ᶠ u in 𝓝[Icc 0 1] 0, 0 < φ (P.interval i u) ↔ 0 < u ∧ i.2 = true := by
  have h0 := hφ.hasDerivWithinAt (P.contMDiffOn_interval i) (left_mem_Icc.2 zero_le_one)
  obtain ⟨h1, h2⟩ := hφ.mvfderiv_of_pointsToSide (P.pointsToSide_start i)
  filter_upwards [eventually_pos_iff_mul_sub_pos h0 hφ.eq_zero h1, self_mem_nhdsWithin] with u hu hI
  rw [hu, sub_zero, ← h2]
  obtain h3 | h3 := hI.1.eq_or_lt
  · simp [← h3]
  · rw [mul_pos_iff_of_pos_right h3, and_iff_right h3]

/-- Close to the end of an interval, a coordinate at the sink is positive if the interval ends at
the side of the fringe. -/
theorem eventually_interval_one {i : S.Source × Bool} (hφ : X.IsCoordinate φ (P.interval i 1)) :
    ∀ᶠ u in 𝓝[Icc 0 1] 1, 0 < φ (P.interval i u) ↔ u < 1 ∧ (S.interval i).2 = true := by
  have h0 := hφ.hasDerivWithinAt (P.contMDiffOn_interval i) (right_mem_Icc.2 zero_le_one)
  obtain ⟨h1, h2⟩ := hφ.mvfderiv_of_pointsToSide (P.pointsToSide_finish i)
  rw [map_neg] at h1 h2
  filter_upwards [eventually_pos_iff_mul_sub_pos h0 hφ.eq_zero (neg_ne_zero.1 h1),
    self_mem_nhdsWithin] with u hu hI
  rw [hu, ← h2, ← neg_mul_neg, neg_sub]
  obtain h3 | h3 := hI.2.eq_or_lt
  · simp [h3]
  · rw [mul_pos_iff_of_pos_right (sub_pos.2 h3), and_iff_right h3]

/-- Close to a point of a circle, a coordinate at this point is positive at later times. -/
theorem eventually_circle {c : S.Circle} {t : ℝ}
    (hφ : X.IsCoordinate φ (P.circle c (Circle.exp t))) :
    ∀ᶠ u in 𝓝 t, 0 < φ (P.circle c (Circle.exp u)) ↔ t < u := by
  have h1 : 0 < mvfderiv (𝓡 1) φ _ _ := hφ.pos _ (Or.inl (P.isPositive_circle c t))
  let γ : ℝ → X.carrier := fun u => P.circle c (Circle.exp u)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ := (P.contMDiff_circle c).comp contMDiff_circleExp
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ (γ t)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t
  have hm : HasFDerivAt (fun u => φ (γ u)) (D.comp L) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp t
      (hφ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      (hγ.mdifferentiableAt (by simp)).hasMFDerivAt)
  have h2 := eventually_pos_iff_mul_sub_pos (A := univ) hm.hasDerivAt.hasDerivWithinAt hφ.eq_zero
    h1.ne'
  rw [nhdsWithin_univ] at h2
  filter_upwards [h2] with u hu
  exact hu.trans ((mul_pos_iff_of_pos_left h1).trans sub_pos)

end Parametrisation

end ClarkMorrisonWalker.DisorientedCurve
