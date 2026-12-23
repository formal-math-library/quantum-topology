/-
The halves of the sphere of a block as balls, and its plane as their common sphere.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Halves
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# The halves of the sphere as balls

Leaving out the height carries each half of the sphere of a block onto the ball; the plane of the
block with the pole becomes the boundary sphere, the same seen from both halves.

## Main definitions

* `Canon.ShadowRow.halfProj`, `Canon.ShadowRow.halfLift`: the projection and its two inverses;
* `Canon.ShadowRow.planeToSphere`: a point of the plane on the boundary sphere;
* `Canon.ShadowRow.poleSphere`: the point at infinity there.

## Main results

* `Canon.ShadowRow.bijOn_halfLift`: each lift is a bijection of the ball and its half;
* `Canon.ShadowRow.halfProj_planePoint`, `halfLift_planeToSphere`: the plane;
* `Canon.ShadowRow.eq_poleSphere_or_exists`: the sphere is the plane and the pole.
-/

open Set Metric Real

noncomputable section

namespace Canon.ShadowRow

open CraneYetter

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The point of the ball under a point of the sphere, leaving out the height. -/
def halfProj (q : SphereThree) : E3 := !₂[q.1 0, q.1 1, q.1 3]

private theorem lift_norm (b : Bool) (x : E3) (h : ‖x‖ ≤ 1) :
    x 0 ^ 2 + x 1 ^ 2 + (sideSign b * √(1 - ‖x‖ ^ 2)) ^ 2 + x 2 ^ 2 = 1 := by
  have h0 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hs : sideSign b ^ 2 = 1 := by cases b <;> simp [sideSign]
  rw [mul_pow, hs, one_mul, sq_sqrt h0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The point of a half of the sphere over a point of the ball. -/
def halfLift (b : Bool) (x : E3) : SphereThree :=
  if h : ‖x‖ ≤ 1 then
    SphereThree.mk' !₂[x 0, x 1, sideSign b * √(1 - ‖x‖ ^ 2), x 2] (by simpa using lift_norm b x h)
  else SphereThree.northPole

theorem coe_halfLift (b : Bool) {x : E3} (hx : x ∈ closedBall (0 : E3) 1) :
    (halfLift b x : E4) = !₂[x 0, x 1, sideSign b * √(1 - ‖x‖ ^ 2), x 2] := by
  rw [halfLift, dif_pos (mem_closedBall_zero_iff.1 hx)]
  rfl

theorem continuous_halfProj : Continuous halfProj := by
  unfold halfProj
  fun_prop

theorem continuousOn_halfLift (b : Bool) : ContinuousOn (halfLift b) (closedBall 0 1) := by
  rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr ?_ fun x hx => coe_halfLift b hx
  fun_prop

/-- The height of a point of the sphere from the rest of it. -/
theorem sq_height (q : SphereThree) : q.1 2 ^ 2 = 1 - ‖halfProj q‖ ^ 2 := by
  have h := mem_sphere_zero_iff_norm.1 q.2
  rw [EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, halfProj]
  simp
  linarith

theorem halfProj_mem (q : SphereThree) : halfProj q ∈ closedBall (0 : E3) 1 := by
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_height q, sq_nonneg (q.1 2), norm_nonneg (halfProj q)]

theorem halfProj_halfLift (b : Bool) {x : E3} (hx : x ∈ closedBall (0 : E3) 1) :
    halfProj (halfLift b x) = x := by
  ext i
  fin_cases i <;> simp [halfProj, coe_halfLift b hx]

theorem halfLift_halfProj {b : Bool} {q : SphereThree} (hq : q ∈ halfSphere b) :
    halfLift b (halfProj q) = q := by
  refine Subtype.ext ?_
  rw [coe_halfLift b (halfProj_mem q), ← sq_height, sqrt_sq_eq_abs]
  have h : 0 ≤ sideSign b * q.1 2 := hq
  ext i
  fin_cases i <;> simp [halfProj]
  cases b <;> simp [sideSign] at h ⊢
  · rw [abs_of_nonpos h, neg_neg]
  · exact h

/-- Each lift is a bijection of the ball and its half of the sphere. -/
theorem bijOn_halfLift (b : Bool) : BijOn (halfLift b) (closedBall 0 1) (halfSphere b) := by
  refine InvOn.bijOn (f' := halfProj) ⟨fun x hx => halfProj_halfLift b hx,
    fun q hq => halfLift_halfProj hq⟩ (fun x hx => ?_) fun q _ => halfProj_mem q
  show 0 ≤ sideSign b * (halfLift b x : E4) 2
  rw [coe_halfLift b hx]
  cases b <;> simp [sideSign, Real.sqrt_nonneg]

/-- A point of the ball is lifted alike to both halves exactly on the boundary sphere. -/
theorem halfLift_eq_iff {x y : E3} (hx : x ∈ closedBall (0 : E3) 1) (hy : y ∈ closedBall (0 : E3) 1) :
    halfLift true x = halfLift false y ↔ x = y ∧ ‖x‖ = 1 := by
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => ?_⟩
  · have e : x = y := by rw [← halfProj_halfLift true hx, h, halfProj_halfLift false hy]
    subst e
    refine ⟨rfl, ?_⟩
    have h2 := congrArg (fun q : SphereThree => q.1 2) h
    simp [coe_halfLift _ hx, sideSign] at h2
    have h3 : √(1 - ‖x‖ ^ 2) = 0 := by linarith
    rw [sqrt_eq_zero', sub_nonpos] at h3
    nlinarith [mem_closedBall_zero_iff.1 hx, norm_nonneg x]
  · subst e
    refine Subtype.ext ?_
    rw [coe_halfLift _ hx, coe_halfLift _ hx, h]
    simp

/-- A point of the plane of a block on the boundary sphere of the balls. -/
def planeToSphere (x : ℝ × ℝ) : TwoSphere :=
  ⟨halfProj (toSphereThree !₂[x.1, x.2, 0]), by
    have h := sq_height (toSphereThree !₂[x.1, x.2, 0])
    rw [show (toSphereThree !₂[x.1, x.2, 0]).1 2 = 0 by simp [toSphereThree, SphereThree.mk']] at h
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (halfProj (toSphereThree !₂[x.1, x.2, 0]))]⟩

/-- The point at infinity of the plane of a block on the boundary sphere. -/
def poleSphere : TwoSphere :=
  ⟨halfProj SphereThree.northPole, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [halfProj, SphereThree.northPole, SphereThree.mk']⟩

theorem continuous_planeToSphere : Continuous planeToSphere :=
  (continuous_halfProj.comp (continuous_toSphereThree.comp (by fun_prop))).subtype_mk _

theorem halfProj_planePoint (x : ℝ × ℝ) :
    halfProj (toSphereThree !₂[x.1, x.2, 0]) = planeToSphere x :=
  rfl

/-- The lifts of a point of the plane are the point of the plane in space. -/
theorem halfLift_planeToSphere (b : Bool) (x : ℝ × ℝ) :
    halfLift b (planeToSphere x) = toSphereThree !₂[x.1, x.2, 0] :=
  halfLift_halfProj (toSphereThree_mem_halfSphere.2 (by simp))

theorem halfLift_poleSphere (b : Bool) : halfLift b poleSphere = SphereThree.northPole :=
  halfLift_halfProj (northPole_mem_halfSphere b)

theorem injective_planeToSphere : Function.Injective planeToSphere := fun x y e => by
  have h := congrArg (fun s : TwoSphere => halfLift true (s : E3)) e
  simp only [halfLift_planeToSphere] at h
  have h' := toSphereThree_injective h
  have h0 := congrArg (fun p : E3 => p 0) h'
  have h1 := congrArg (fun p : E3 => p 1) h'
  exact Prod.ext (by simpa using h0) (by simpa using h1)

theorem planeToSphere_ne_poleSphere (x : ℝ × ℝ) : planeToSphere x ≠ poleSphere := fun e => by
  have h := congrArg (fun s : TwoSphere => halfLift true (s : E3)) e
  simp only [halfLift_planeToSphere, halfLift_poleSphere] at h
  exact toSphereThree_ne_northPole _ h

/-- The boundary sphere is the plane and the pole. -/
theorem eq_poleSphere_or_exists (s : TwoSphere) : s = poleSphere ∨ ∃ x, planeToSphere x = s := by
  have hs : (s : E3) ∈ closedBall (0 : E3) 1 := sphere_subset_closedBall s.2
  rcases eq_northPole_or_exists (halfLift true s) with h | ⟨p, hp⟩
  · exact .inl (Subtype.ext ((halfProj_halfLift true hs).symm.trans (congrArg halfProj h)))
  · have h2 : p 2 = 0 := by
      have h := congrArg (fun q : SphereThree => q.1 2) hp
      simp [toSphereThree, SphereThree.mk', coe_halfLift _ hs, sideSign,
        mem_sphere_zero_iff_norm.1 s.2] at h
      exact h.resolve_right (sqLength_add_one_pos p).ne'
    refine .inr ⟨(p 0, p 1), Subtype.ext ?_⟩
    rw [← halfProj_planePoint, ← halfProj_halfLift true hs, ← hp]
    congr 2
    ext i
    fin_cases i <;> simp [h2]

end Canon.ShadowRow

end
