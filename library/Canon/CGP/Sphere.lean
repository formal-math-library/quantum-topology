/-
The decorated spheres of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.Lemmas.CGP.SphereLoop
import Canon.QuantumGroup.UnrolledSimple

/-!
# The decorated spheres `Ŝ_k`

For an integer `k`, the decorated sphere `Ŝ_k` is the sphere with three marked points on a great
circle, coloured by the projective module `V_0` with the sign `+`, by the one-dimensional module
`σ^k` with the sign `+` and by `V_0` with the sign `-`; the point coloured by `σ^k` is omitted
for `k = 0`.  The state spaces of the surfaces `Σ ⊔ Ŝ_k` carry the grading of the monoidal
theory.

## Main definitions

* `CGP.sphere r k`: the decorated sphere `Ŝ_k` at level `r`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP

variable (r : ℕ) [NeZero r]

/-- The marked point of the decorated spheres coloured by `V_0` with the sign `+`: the point
`(-1, 0, 0)`, framed by the vector `(0, 1, 0)`. -/
def sphereLeftMark : MarkedPoint r (ClosedOrientedManifold.sphere 2) :=
  sphereMark r leftPole leftPole_one true (typicalModule r 0) _
    (hasDegree_highestWeightRep _ le_rfl)

/-- The marked point of the decorated spheres coloured by `V_0` with the sign `-`: the point
`(1, 0, 0)`, framed by the vector `(0, 1, 0)`. -/
def sphereRightMark : MarkedPoint r (ClosedOrientedManifold.sphere 2) :=
  sphereMark r rightPole rightPole_one false (typicalModule r 0) _
    (hasDegree_highestWeightRep _ le_rfl)

/-- The marked point of the decorated sphere `Ŝ_k` coloured by `σ^k` with the sign `+`: the
point `(0, 0, 1)`, framed by the vector `(0, 1, 0)`. -/
def sphereTopMark (k : ℤ) : MarkedPoint r (ClosedOrientedManifold.sphere 2) :=
  sphereMark r topPole topPole_one true (sigmaModule r k) _
    (hasDegree_highestWeightRep _ NeZero.one_le)

/-- The marked points of the decorated sphere `Ŝ_k`. -/
def sphereMarks (k : ℤ) : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2)) :=
  {sphereLeftMark r, sphereRightMark r} ∪ {p | k ≠ 0 ∧ p = sphereTopMark r k}

theorem rightPole_mem_sphereMarks (k : ℤ) : rightPole ∈ MarkedPoint.pt '' sphereMarks r k :=
  ⟨sphereRightMark r, Or.inl (Or.inr rfl), rfl⟩

theorem leftPole_mem_sphereMarks (k : ℤ) : leftPole ∈ MarkedPoint.pt '' sphereMarks r k :=
  ⟨sphereLeftMark r, Or.inl (Or.inl rfl), rfl⟩

/-- The degree of `σ^k` is zero. -/
theorem sphereTopMark_degree (k : ℤ) : (sphereTopMark r k).degree = 0 := by
  change ((((if Even r then k else 2 * k : ℤ) : ℂ) * r : ℂ) :
    ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    exact ⟨k * m, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · exact ⟨k * r, by simp only [zsmul_eq_mul]; push_cast; ring⟩

/-- The **decorated sphere** `Ŝ_k` at level `r`, for an integer `k`: the sphere `S²` of space
with the base point `(0, 0, -1)`, the marked points

* `(-1, 0, 0)`, coloured by the projective module `V_0` of highest weight `r - 1`, with the sign
  `+`;
* `(0, 0, 1)`, coloured by the one-dimensional module `σ^k`, with the sign `+`, when `k ≠ 0`;
* `(1, 0, 0)`, coloured by `V_0`, with the sign `-`,

each framed by the vector `(0, 1, 0)`, the compatible class, and the zero Lagrangian subspace.
The marked points lie on the great circle `y = 0` in the order `V_0`, `σ^k`, `V_0`, and the
framing vectors follow the direction of this row in the orientation of the sphere.  For `k = 0`
the two marked points, coloured by `V_0`, keep the places `(-1, 0, 0)` and `(1, 0, 0)`.  The
class is the pull-back, along the longitude around the first coordinate axis, of the class of
the circle with the value `r - 1` modulo `2`, the degree of `V_0`.

See more: bcgp-non-semisimple-tqft p.26
See more: bcgp-non-semisimple-tqft p.17
Convention: the sphere `S² ≃ ℂ ∪ {∞}` is the unit sphere of space, its points `1`, `2`, `3` at `(-1, 0, 0)`, `(0, 0, 1)`, `(1, 0, 0)`, the positive imaginary direction at `(0, 1, 0)`; for `k = 0` the points `1`, `2` are first moved to `1`, `3` by `z ↦ 2z - 1`; the base point is the south pole `(0, 0, -1)`. -/
def sphere (k : ℤ) : DecoratedSurface r where
  toExtendedSurface := extendedSphere
  numComponentsB := 1
  base := fun _ => bottomPole
  existsUnique_base x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun j _ => Subsingleton.elim j 0⟩
  marks := sphereMarks r k
  finite_marks := by
    refine (Set.toFinite _).union (Set.Finite.subset (Set.finite_singleton (sphereTopMark r k)) ?_)
    rintro p ⟨-, rfl⟩
    rfl
  injOn_pt := by
    rintro p hp q hq hpq
    rcases hp with (rfl | rfl) | ⟨-, rfl⟩ <;> rcases hq with (rfl | rfl) | ⟨-, rfl⟩
    · rfl
    · exact (rightPole_ne_leftPole hpq.symm).elim
    · exact (topPole_ne_leftPole hpq.symm).elim
    · exact (rightPole_ne_leftPole hpq).elim
    · rfl
    · exact (topPole_ne_rightPole hpq.symm).elim
    · exact (topPole_ne_leftPole hpq).elim
    · exact (topPole_ne_rightPole hpq).elim
    · rfl
  base_notMem := by
    rintro - ⟨p, hp, hpb⟩
    rcases hp with (rfl | rfl) | ⟨-, rfl⟩
    · exact bottomPole_ne_leftPole hpb.symm
    · exact bottomPole_ne_rightPole hpb.symm
    · exact bottomPole_ne_topPole hpb.symm
  cohomologyClass :=
    polarClass (MarkedPoint.pt '' sphereMarks r k) (rightPole_mem_sphereMarks r k)
      (leftPole_mem_sphereMarks r k) _ (subsingleton_preimage_range_const bottomPole)
      (sphereRightMark r).degree
  exists_loop := by
    have hfin : (MarkedPoint.pt '' sphereMarks r k).Finite := by
      refine Set.Finite.image _ ((Set.toFinite _).union
        (Set.Finite.subset (Set.finite_singleton (sphereTopMark r k)) ?_))
      rintro p ⟨-, rfl⟩
      rfl
    rintro p ((rfl | rfl) | ⟨hk, rfl⟩)
    · exact exists_loop_polarClass_left _ _ _ _ _ hfin
    · exact exists_loop_polarClass_right _ _ _ _ _ hfin
    · obtain ⟨y, γ, h, hv⟩ := exists_loop_polarClass_of_ne (rightPole_mem_sphereMarks r k)
        (leftPole_mem_sphereMarks r k) _ (subsingleton_preimage_range_const bottomPole)
        (sphereRightMark r).degree hfin (x := topPole)
        ⟨sphereTopMark r k, Or.inr ⟨hk, rfl⟩, rfl⟩ topPole_ne_rightPole topPole_ne_leftPole
      refine ⟨y, γ, h, hv.trans ?_⟩
      change (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = -(sphereTopMark r k).degree
      rw [sphereTopMark_degree, neg_zero]

end CGP
