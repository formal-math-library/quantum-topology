/-
The crossing signs of two arcs of a plane diagram inside a round disc.
-/
import Canon.Lemmas.Analysis.ArcCrossingSum
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Crossings of two arcs of a plane diagram in a round disc

Let two arcs of a plane diagram lie in a closed round disc with their end points on the boundary
circle, and let them meet in finitely many points, none of them an end point.  The sum of the signs
of these crossings (the signs of the determinants of the two tangent vectors) depends only on the
four end points of the arcs.  This is the plane topology behind the second and the third
Reidemeister move: two arcs that are disjoint before a second move cross afterwards with opposite
signs, and the crossing of two arcs keeps its sign under a third move.

## Main results

* `Diagram.PlaneDiagram.two_pi_mul_I_mul_sum_sign_planeDet`: the sum of the crossing signs of two
  arcs in a disc, in terms of the end points.
* `Diagram.PlaneDiagram.sum_sign_planeDet_eq_of_ends_eq`: two diagrams whose arcs have the same end
  points have the same sum of crossing signs.

The proof is in `Canon.Lemmas.Analysis.ArcCrossingSum`; the plane is read as the complex plane.
-/

open Set ComplexCurve

namespace Diagram

/-- The norm of a plane vector is the norm of the complex number. -/
theorem norm_planeToComplex (v : EuclideanSpace ℝ (Fin 2)) : ‖planeToComplex v‖ = ‖v‖ := by
  have h1 : ‖planeToComplex v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, planeToComplex_re, planeToComplex_im,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

namespace PlaneDiagram

variable {n : ℕ}

/-- **The crossing signs of two arcs of a plane diagram in a round disc.** Let the arc `[a, b]` of
the `i`-th curve and the arc `[a', b']` of the `j`-th curve of a plane diagram lie in a closed
round disc with their end points on the boundary circle, the second arc having no double point,
and let them meet exactly at the pairs of parameters of a finite set `S`, none of them an end of
an arc.  Then `2πi` times the sum over `S` of the signs of the determinants of the tangent vectors
of the second and of the first arc is a function of the centre of the disc and of the four end
points of the arcs alone. -/
theorem two_pi_mul_I_mul_sum_sign_planeDet (E : PlaneDiagram n) {i j : Fin n} {a b a' b' : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {S : Finset (ℝ × ℝ)} (hab : a ≤ b) (hab' : a' ≤ b')
    (hi : ∀ u ∈ Icc a b, E i u ∈ Metric.closedBall c r)
    (hj : ∀ v ∈ Icc a' b', E j v ∈ Metric.closedBall c r)
    (hia : E i a ∈ Metric.sphere c r) (hib : E i b ∈ Metric.sphere c r)
    (hja : E j a' ∈ Metric.sphere c r) (hjb : E j b' ∈ Metric.sphere c r)
    (hinj : InjOn (E j) (Icc a' b'))
    (hS : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a' b' ∧ E i p.1 = E j p.2} = ↑S)
    (hS' : ∀ p ∈ S, p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a' b') :
    2 * Real.pi * Complex.I *
        ∑ p ∈ S, (Real.sign (planeDet (deriv (E j) p.2) (deriv (E i) p.1)) : ℂ) =
      endValue (planeToComplex c) (planeToComplex (E i b)) (planeToComplex (E j a'))
          (planeToComplex (E j b')) -
        endValue (planeToComplex c) (planeToComplex (E i a)) (planeToComplex (E j a'))
          (planeToComplex (E j b')) := by
  have hD : ∀ i t, HasDerivAt (E i) (deriv (E i) t) t := fun i t =>
    ((E.contDiff i).differentiable (by simp) t).hasDerivAt
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖planeToComplex x - planeToComplex c‖ = dist x c := by
    intro x
    rw [← map_sub, norm_planeToComplex, dist_eq_norm]
  have hmem : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Icc a b ∧ p.2 ∈ Icc a' b' ∧ E i p.1 = E j p.2 := by
    intro p
    rw [← Finset.mem_coe, ← hS]
    rfl
  -- the two branches through a crossing are different points of the circles
  have hne : ∀ p ∈ S, ¬ SameParam j i p.2 p.1 := by
    rintro p hp ⟨rfl, k, hk⟩
    obtain ⟨h1, h2⟩ := hS' p hp
    -- the arcs would overlap near the crossing
    obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, p.1 + δ < b ∧ p.2 + δ < b' :=
      ⟨min (b - p.1) (b' - p.2) / 2, by
        have := sub_pos.2 h1.2
        have := sub_pos.2 h2.2
        positivity, by
        have := min_le_left (b - p.1) (b' - p.2)
        have := sub_pos.2 h1.2
        have := sub_pos.2 h2.2
        have : 0 < min (b - p.1) (b' - p.2) := lt_min ‹_› ‹_›
        linarith, by
        have := min_le_right (b - p.1) (b' - p.2)
        have := sub_pos.2 h1.2
        have := sub_pos.2 h2.2
        have : 0 < min (b - p.1) (b' - p.2) := lt_min ‹_› ‹_›
        linarith⟩
    have hsub : (fun ε : ℝ => (p.1 + ε, p.2 + ε)) '' Ioo 0 δ ⊆ (S : Set (ℝ × ℝ)) := by
      rintro _ ⟨ε, hε, rfl⟩
      rw [Finset.mem_coe, hmem]
      refine ⟨⟨by linarith [h1.1, hε.1], by linarith [hε.2]⟩,
        ⟨by linarith [h2.1, hε.1], by linarith [hε.2]⟩, ?_⟩
      exact E.apply_eq_of_sameParam ⟨rfl, -k, by push_cast; linarith⟩
    have hinf : ((fun ε : ℝ => (p.1 + ε, p.2 + ε)) '' Ioo 0 δ).Infinite :=
      (Ioo_infinite hδ).image fun x _ y _ hxy => by
        have := congrArg Prod.fst hxy
        simpa using this
    exact hinf (S.finite_toSet.subset hsub)
  refine Eq.trans ?_ (two_pi_mul_I_mul_sum_sign_cross (S := S) (c := planeToComplex c)
    (α := fun u => planeToComplex (E i u))
    (α' := fun u => planeToComplex (deriv (E i) u)) (β := fun v => planeToComplex (E j v))
    (β' := fun v => planeToComplex (deriv (E j) v)) (r := r)
    (fun u => planeToComplex.hasFDerivAt.comp_hasDerivAt u (hD i u))
    (fun v => planeToComplex.hasFDerivAt.comp_hasDerivAt v (hD j v))
    (planeToComplex.continuous.comp ((E.contDiff j).continuous_deriv (by simp))) hab hab'
    (fun u hu => ?_) (fun v hv => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [cross_planeToComplex]
  · rw [hnorm]
    exact Metric.mem_closedBall.1 (hi u hu)
  · rw [hnorm]
    exact Metric.mem_closedBall.1 (hj v hv)
  · rw [hnorm]
    exact Metric.mem_sphere.1 hia
  · rw [hnorm]
    exact Metric.mem_sphere.1 hib
  · rw [hnorm]
    exact Metric.mem_sphere.1 hja
  · rw [hnorm]
    exact Metric.mem_sphere.1 hjb
  · exact fun x hx y hy hxy => hinj hx hy (planeToComplex_injective hxy)
  · exact fun s hs t ht h => (hmem (s, t)).2 ⟨hs, ht, planeToComplex_injective h⟩
  · intro p hp
    have h1 := (hmem p).1 hp
    refine ⟨(hS' p hp).1, (hS' p hp).2, congrArg planeToComplex h1.2.2, ?_⟩
    rw [cross_planeToComplex]
    exact E.planeDet_deriv_ne_zero h1.2.2.symm (hne p hp)

/-- **The sum of the crossing signs of two arcs in a round disc depends only on their end
points.** Let the arcs `[a, b]` of the `i`-th curves and the arcs `[a', b']` of the `j`-th curves
of two plane diagrams `D` and `D'` lie in the same closed round disc, the arcs of `D` having their
end points on the boundary circle and the arcs of `D'` having the same end points; let the second
arcs have no double points, and let the two arcs of `D` meet exactly at the pairs of parameters of
a finite set `S` and those of `D'` at the pairs of a finite set `S'`, never at an end of an arc.
Then the signs of the crossings of the two arcs have the same sum in `D` and in `D'`. -/
theorem sum_sign_planeDet_eq_of_ends_eq {D D' : PlaneDiagram n} {i j : Fin n} {a b a' b' : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {S S' : Finset (ℝ × ℝ)} (hab : a ≤ b) (hab' : a' ≤ b')
    (hi : ∀ u ∈ Icc a b, D i u ∈ Metric.closedBall c r)
    (hj : ∀ v ∈ Icc a' b', D j v ∈ Metric.closedBall c r)
    (hia : D i a ∈ Metric.sphere c r) (hib : D i b ∈ Metric.sphere c r)
    (hja : D j a' ∈ Metric.sphere c r) (hjb : D j b' ∈ Metric.sphere c r)
    (hinj : InjOn (D j) (Icc a' b'))
    (hS : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a' b' ∧ D i p.1 = D j p.2} = ↑S)
    (hSin : ∀ p ∈ S, p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a' b')
    (hi' : ∀ u ∈ Icc a b, D' i u ∈ Metric.closedBall c r)
    (hj' : ∀ v ∈ Icc a' b', D' j v ∈ Metric.closedBall c r)
    (hinj' : InjOn (D' j) (Icc a' b'))
    (hS' : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a' b' ∧ D' i p.1 = D' j p.2} = ↑S')
    (hSin' : ∀ p ∈ S', p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a' b')
    (ha : D' i a = D i a) (hb : D' i b = D i b) (ha' : D' j a' = D j a')
    (hb' : D' j b' = D j b') :
    ∑ p ∈ S', Real.sign (planeDet (deriv (D' j) p.2) (deriv (D' i) p.1)) =
      ∑ p ∈ S, Real.sign (planeDet (deriv (D j) p.2) (deriv (D i) p.1)) := by
  have h1 := D.two_pi_mul_I_mul_sum_sign_planeDet hab hab' hi hj hia hib hja hjb hinj hS hSin
  have h2 := D'.two_pi_mul_I_mul_sum_sign_planeDet hab hab' hi' hj' (ha ▸ hia) (hb ▸ hib)
    (ha' ▸ hja) (hb' ▸ hjb) hinj' hS' hSin'
  rw [ha, hb, ha', hb', ← h1] at h2
  have h0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h3 := mul_left_cancel₀ h0 h2
  exact_mod_cast h3

end PlaneDiagram

end Diagram
