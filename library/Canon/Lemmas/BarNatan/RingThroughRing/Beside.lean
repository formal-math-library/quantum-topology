/-
Up and down from a component that lies beside the others.
-/
import Canon.Lemmas.BarNatan.RingThroughRing.Sweep

/-!
# Rays from a component beside the others

A vertical line that can be moved to infinity without meeting the first part of a surface does not
turn about it: an angle is the same at both ends of the line, and so is its lift.  So the upward and
the downward rays from a component that lies beside all the others end at the same integer.

## Main results

* `AdditionalLemmas.Angle.endsAt_iff_neg`.
-/

open Set Filter Diagram Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace AdditionalLemmas

/-- The point of space over the point `q` of the plane, at the height `c`. -/
def atHeight (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, c]

theorem continuous_atHeight (c : ℝ) : Continuous (atHeight c) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj 0).continuous
  · exact (EuclideanSpace.proj 1).continuous
  · exact continuous_const

theorem vertProj_atHeight (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : vertProj (atHeight c q) = q := by
  ext i
  fin_cases i <;> rfl

theorem atHeight_vertProj (x : EuclideanSpace ℝ (Fin 3)) : atHeight (x 2) (vertProj x) = x :=
  eq_of_vertProj_eq (vertProj_atHeight _ _) rfl

/-- A point of space is at least as far from the origin as its projection and as its height. -/
theorem norm_vertProj_le (x : EuclideanSpace ℝ (Fin 3)) : ‖vertProj x‖ ≤ ‖x‖ ∧ |x 2| ≤ ‖x‖ := by
  refine ⟨?_, PiLp.norm_apply_le x 2⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖x 2‖))

variable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}

namespace Angle

variable {D : Angle C} {s : ℝ} {i : Fin n}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Up and down are the same beside the other components**: if the projection of a point of the
component `i` lies in an unbounded connected set that the projections of the other components do not
meet, then the two rays from this point end at the same integer. -/
theorem Splits.endsAt_iff_neg (h : D.Splits s L i) (hs : IsLevel C s L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsPreconnected U) (hub : ¬ Bornology.IsBounded U)
    (hdis : ∀ j ≠ i, ∀ θ, vertProj (L j θ) ∉ U) {θ : ℝ} (hθ : vertProj (L i θ) ∈ U) {k : ℝ} :
    D.EndsAt 1 (L i θ, s) k ↔ D.EndsAt (-1) (L i θ, s) k := by
  set x := L i θ
  suffices key : ∀ᶠ T in atTop, D.level 1 T (x, s) = D.level (-1) T (x, s) from
    ⟨fun h0 => (key.and h0).mono fun T hT => hT.1.symm.trans hT.2,
      fun h0 => (key.and h0).mono fun T hT => hT.1.trans hT.2⟩
  obtain ⟨R, hR⟩ := D.bound
  have hp : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  filter_upwards [eventually_ge_atTop (max 0 (R + |x 2|))] with T hT
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hT
  have hTR : R + |x 2| ≤ T := (le_max_right _ _).trans hT
  -- the function along the line over a point of the plane
  let g : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (1 : ℝ) := fun r q =>
    D.f (atHeight (x 2) q + r • upward, s)
  have hg : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => g q.1 q.2)
      (uIcc (-T) T ×ˢ U) := by
    refine D.continuousOn_f.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (atHeight (x 2) q.2 + q.1 • upward, s)) ?_ fun q hq ha => ?_
    · have := continuous_atHeight (x 2)
      fun_prop
    · obtain ⟨j, hj, θ', hθ'⟩ := h.exists_of_mem_a hs ha
      refine hdis j hj θ' ?_
      rw [hθ', vertProj_add_upward, vertProj_atHeight]
      exact hq.2
  have hend : ∀ q, g T q = 0 ∧ g (-T) q = 0 := fun q => by
    have h2 : ∀ r : ℝ, (atHeight (x 2) q + r • upward) 2 = x 2 + r := fun r =>
      add_upward_apply_two _ _
    constructor
    · refine hR _ (le_trans ?_ (norm_vertProj_le _).2)
      rw [h2]
      have := neg_abs_le (x 2)
      exact le_trans (by linarith) (le_abs_self _)
    · refine hR _ (le_trans ?_ (norm_vertProj_le _).2)
      rw [h2]
      have := le_abs_self (x 2)
      exact le_trans (by linarith) (neg_le_abs _)
  obtain ⟨q₀, hq₀, hfar⟩ : ∃ q ∈ U, R ≤ ‖q‖ := by
    by_contra! hlt
    exact hub (isBounded_iff_forall_norm_le.2 ⟨R, fun q hq => (hlt q hq).le⟩)
  have hzero : AddCircle.liftIncrease (fun r => g r q₀) (-T) T = 0 := by
    have := AddCircle.liftIncrease_eq (Φ := fun r => g r q₀) (a := -T) (b := T)
      (θ := fun _ => (0 : ℝ)) (c := 0) continuousOn_const fun r _ => by
        have : g r q₀ = 0 := hR _ (hfar.trans (by
          have := (norm_vertProj_le (atHeight (x 2) q₀ + r • upward)).1
          rwa [vertProj_add_upward, vertProj_atHeight] at this))
        simp [this]
    rw [this, sub_self]
  have hline : AddCircle.liftIncrease (fun r => g r (vertProj x)) (-T) T = 0 := by
    have := AddCircle.sub_eq_sub_of_coe_sub_eq (p := (1 : ℝ)) (c := 0) hU
      (AddCircle.continuousOn_liftIncrease hg) (continuousOn_const (c := (0 : ℝ))) (fun q hq => by
        have hc : ContinuousOn (fun r => g r q) (uIcc (-T) T) :=
          hg.comp (f := fun r => (r, q)) (by fun_prop) fun r hr => ⟨hr, hq⟩
        rw [AddCircle.coe_liftIncrease hc, (hend q).1, (hend q).2]
        simp) hθ hq₀
    rw [hzero] at this
    simpa using this
  -- a lift along the line through the point
  have hc : ContinuousOn (fun r => g r (vertProj x)) (uIcc (-T) T) :=
    hg.comp (f := fun r => (r, vertProj x)) (by fun_prop) fun r hr => ⟨hr, hθ⟩
  obtain ⟨φ, hφ, hφg⟩ := AddCircle.exists_lift_uIcc hc
  rw [AddCircle.liftIncrease_eq (c := 0) hφ fun r hr => by rw [hφg r hr, add_zero]] at hline
  have hsub : ∀ ε : ℝ, |ε| = 1 → MapsTo (fun r => ε * r) (uIcc 0 T) (uIcc (-T) T) := by
    intro ε hε r hr
    rw [uIcc_of_le hT0] at hr
    rw [uIcc_of_le (by linarith), mem_Icc, ← abs_le, abs_mul, hε, one_mul, abs_of_nonneg hr.1]
    exact hr.2
  have hlevel : ∀ ε : ℝ, |ε| = 1 → D.level ε T (x, s) = D.lift (x, s) + (φ (ε * T) - φ 0) := by
    intro ε hε
    rw [level, AddCircle.liftIncrease_eq (c := 0) (θ := fun r => φ (ε * r))
      (hφ.comp (by fun_prop) (hsub ε hε)) fun r hr => by
        rw [hφg _ (hsub ε hε hr), add_zero]
        show D.f (atHeight (x 2) (vertProj x) + _, s) = _
        rw [atHeight_vertProj], mul_zero]
  rw [hlevel 1 (by simp), hlevel (-1) (by simp), one_mul, neg_one_mul]
  linarith

end Angle

end AdditionalLemmas

end
