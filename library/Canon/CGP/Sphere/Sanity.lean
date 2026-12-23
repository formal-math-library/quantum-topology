/-
Tests for the decorated spheres `Ŝ_k`.
-/
import Canon.CGP.DecoratedSurface.Sanity
import Canon.CGP.Sphere
import Canon.QuantumGroup.UnrolledSimple.Sanity

namespace CGP

namespace Sphere

namespace Sanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

variable (r : ℕ) [NeZero r]

section Marks

/-- The coordinates of the four points of the sphere which the decorated spheres use. -/
theorem pole_coordinates :
    leftPole.1 = !₂[-1, 0, 0] ∧ topPole.1 = !₂[0, 0, 1] ∧ rightPole.1 = !₂[1, 0, 0] ∧
      bottomPole.1 = !₂[0, 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [leftPole, topPole, rightPole, bottomPole]

omit [NeZero r] in
/-- **The first point of `Ŝ_k`** is at `(-1, 0, 0)`, positive, coloured by `V_0`, of degree
`r - 1` modulo `2`, and framed by the vector `(0, 1, 0)`. -/
theorem sphereLeftMark_fields :
    (sphereLeftMark r).pt = leftPole ∧ (sphereLeftMark r).positive = true ∧
      (sphereLeftMark r).colour = typicalModule r 0 ∧
      (sphereLeftMark r).degree = (((r : ℂ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
      spaceVector _ (sphereLeftMark r).vec = EuclideanSpace.single 1 1 :=
  ⟨rfl, rfl, rfl, by rw [← zero_add ((r : ℂ) - 1), ← add_sub_assoc]; rfl,
    spaceVector_sphereTangent leftPole _ (inner_single_one leftPole_one)⟩

omit [NeZero r] in
/-- **The last point of `Ŝ_k`** is at `(1, 0, 0)`, negative, coloured by `V_0`, of degree `r - 1`
modulo `2`, and framed by the vector `(0, 1, 0)`. -/
theorem sphereRightMark_fields :
    (sphereRightMark r).pt = rightPole ∧ (sphereRightMark r).positive = false ∧
      (sphereRightMark r).colour = typicalModule r 0 ∧
      (sphereRightMark r).degree = (((r : ℂ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
      spaceVector _ (sphereRightMark r).vec = EuclideanSpace.single 1 1 :=
  ⟨rfl, rfl, rfl, by rw [← zero_add ((r : ℂ) - 1), ← add_sub_assoc]; rfl,
    spaceVector_sphereTangent rightPole _ (inner_single_one rightPole_one)⟩

/-- **The middle point of `Ŝ_k`** is at `(0, 0, 1)`, positive, coloured by `σ^k`, of degree `0`,
and framed by the vector `(0, 1, 0)`. -/
theorem sphereTopMark_fields (k : ℤ) :
    (sphereTopMark r k).pt = topPole ∧ (sphereTopMark r k).positive = true ∧
      (sphereTopMark r k).colour = sigmaModule r k ∧ (sphereTopMark r k).degree = 0 ∧
      spaceVector _ (sphereTopMark r k).vec = EuclideanSpace.single 1 1 :=
  ⟨rfl, rfl, rfl, sphereTopMark_degree r k,
    spaceVector_sphereTangent topPole _ (inner_single_one topPole_one)⟩

/-- **The sphere `Ŝ_0` has two marked points**, coloured by `V_0`: the point coloured by `σ^0`
is omitted. -/
theorem marks_sphere_zero :
    (sphere r 0).marks =
      ({sphereLeftMark r, sphereRightMark r} :
        Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))) := by
  ext p
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact absurd rfl h
  · exact fun h => Or.inl h

/-- **The sphere `Ŝ_k` with `k ≠ 0` has three marked points**, coloured by `V_0`, `σ^k` and
`V_0`. -/
theorem marks_sphere_of_ne {k : ℤ} (hk : k ≠ 0) :
    (sphere r k).marks =
      ({sphereLeftMark r, sphereTopMark r k, sphereRightMark r} :
        Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))) := by
  ext p
  constructor
  · rintro ((rfl | rfl) | ⟨-, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨hk, rfl⟩
    · exact Or.inl (Or.inr rfl)

/-- **The marked points of `Ŝ_k` with their places, signs and colours.**  A marked point of
`Ŝ_k` is at `(-1, 0, 0)`, positive and coloured by `V_0`; or, for `k ≠ 0`, at `(0, 0, 1)`,
positive and coloured by `σ^k`, of degree `0`; or at `(1, 0, 0)`, negative and coloured by
`V_0`. -/
theorem fields_of_mem_marks_sphere (k : ℤ) {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)}
    (hp : p ∈ (sphere r k).marks) :
    (p.pt = leftPole ∧ p.positive = true ∧ p.colour = typicalModule r 0) ∨
      (k ≠ 0 ∧ p.pt = topPole ∧ p.positive = true ∧ p.colour = sigmaModule r k ∧
        p.degree = 0) ∨
      (p.pt = rightPole ∧ p.positive = false ∧ p.colour = typicalModule r 0) := by
  rcases hp with (rfl | rfl) | ⟨hk, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨hk, rfl, rfl, rfl, sphereTopMark_degree r k⟩)

/-- **Each of the three places of `Ŝ_k` is taken**: there are marked points at `(-1, 0, 0)` and
at `(1, 0, 0)`, and a marked point at `(0, 0, 1)` exactly when `k ≠ 0`. -/
theorem pt_mem_marks_sphere (k : ℤ) :
    leftPole ∈ MarkedPoint.pt '' (sphere r k).marks ∧
      rightPole ∈ MarkedPoint.pt '' (sphere r k).marks ∧
      (topPole ∈ MarkedPoint.pt '' (sphere r k).marks ↔ k ≠ 0) := by
  refine ⟨⟨sphereLeftMark r, Or.inl (Or.inl rfl), rfl⟩,
    ⟨sphereRightMark r, Or.inl (Or.inr rfl), rfl⟩, ?_, fun hk =>
      ⟨sphereTopMark r k, Or.inr ⟨hk, rfl⟩, rfl⟩⟩
  rintro ⟨p, hp, hpt⟩
  rcases fields_of_mem_marks_sphere r k hp with ⟨h, -⟩ | ⟨hk, -⟩ | ⟨h, -⟩
  · exact absurd (hpt.symm.trans h) topPole_ne_leftPole
  · exact hk
  · exact absurd (hpt.symm.trans h) topPole_ne_rightPole

/-- The number of marked points of `Ŝ_k` is `2` for `k = 0` and `3` otherwise. -/
theorem ncard_marks_sphere (k : ℤ) :
    ((sphere r k).marks : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))).ncard =
      if k = 0 then 2 else 3 := by
  have hLR : sphereLeftMark r ≠ sphereRightMark r := fun h =>
    rightPole_ne_leftPole (congrArg MarkedPoint.pt h).symm
  split_ifs with hk
  · subst hk
    exact Set.ncard_eq_two.2 ⟨_, _, hLR, marks_sphere_zero r⟩
  · have hLT : sphereLeftMark r ≠ sphereTopMark r k := fun h =>
      topPole_ne_leftPole (congrArg MarkedPoint.pt h).symm
    have hTR : sphereTopMark r k ≠ sphereRightMark r := fun h =>
      topPole_ne_rightPole (congrArg MarkedPoint.pt h)
    exact Set.ncard_eq_three.2 ⟨_, _, _, hLT, hLR, hTR, marks_sphere_of_ne r hk⟩

/-- The sum of the degrees of the colours of `Ŝ_k`, counted with the signs of the points, is
zero: the tensor product of the sequence `(V_0, +), (σ^k, +), (V_0, -)` has degree `0`. -/
theorem degree_sum (k : ℤ) :
    (sphereLeftMark r).degree + (sphereTopMark r k).degree - (sphereRightMark r).degree = 0 := by
  rw [sphereTopMark_degree, add_zero]
  exact sub_self _

/-- **The weight of `Ŝ_k`.**  The traces of `H` on the colours of the marked points of `Ŝ_k`,
counted with the signs of the points, add up to the weight `2 r' k` of `σ^k`, where `r'` is `r`
for odd `r` and `r / 2` for even `r`: the two points coloured by `V_0` add nothing. -/
theorem sum_trace_marks_sphere (k : ℤ) :
    ∑ᶠ p ∈ (sphere r k).marks, (if p.positive then 1 else -1 : ℂ) *
      LinearMap.trace ℂ _ (p.colour.obj.ρ H) =
        ((if Even r then k * r else 2 * k * r : ℤ) : ℂ) := by
  let f (p : MarkedPoint r (ClosedOrientedManifold.sphere 2)) : ℂ :=
    (if p.positive then 1 else -1) * LinearMap.trace ℂ _ (p.colour.obj.ρ H)
  have h0 (m : ℂ) : m * ((r : ℂ) * (0 + r - 1) - r * (r - 1)) = 0 := by ring
  have hL : f (sphereLeftMark r) = 0 :=
    (congrArg _ (trace_highestWeightRep_H (hwCoeff_cast_self r _))).trans (h0 _)
  have hR : f (sphereRightMark r) = 0 :=
    (congrArg _ (trace_highestWeightRep_H (hwCoeff_cast_self r _))).trans (h0 _)
  have hT : f (sphereTopMark r k) = ((if Even r then k * r else 2 * k * r : ℤ) : ℂ) := by
    refine (congrArg ((if true then 1 else -1 : ℂ) * ·)
      (trace_highestWeightRep_H (hwCoeff_intCast_mul_one (NeZero.ne r) _))).trans ?_
    rw [if_pos rfl]
    split_ifs <;> push_cast <;> ring
  have hLR : sphereLeftMark r ≠ sphereRightMark r := fun h =>
    rightPole_ne_leftPole (congrArg MarkedPoint.pt h).symm
  let s (M : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))) : ℂ := ∑ᶠ p ∈ M, f p
  by_cases hk : k = 0
  · subst hk
    refine (congrArg s (marks_sphere_zero r)).trans ((finsum_mem_pair hLR).trans ?_)
    simp [hL, hR]
  · have hLT : sphereLeftMark r ≠ sphereTopMark r k := fun h =>
      topPole_ne_leftPole (congrArg MarkedPoint.pt h).symm
    have hTR : sphereTopMark r k ≠ sphereRightMark r := fun h =>
      topPole_ne_rightPole (congrArg MarkedPoint.pt h)
    refine (congrArg s (marks_sphere_of_ne r hk)).trans ((finsum_mem_insert f
      (by simp [hLT, hLR]) (Set.toFinite _)).trans ?_)
    rw [finsum_mem_pair hTR, hL, hR, hT, zero_add, add_zero]

end Marks

section Surface

/-- **The surface of `Ŝ_k`** is the sphere `S²` with the zero Lagrangian subspace and one base
point, at `(0, 0, -1)`. -/
theorem surface_sphere (k : ℤ) :
    (sphere r k).surface = ClosedOrientedManifold.sphere 2 ∧ (sphere r k).lagrangian = ⊥ ∧
      (sphere r k).numComponentsB = 1 ∧ ∀ i, (sphere r k).base i = bottomPole :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

omit [NeZero r] in
/-- Equal decorated surfaces have the same marked points. -/
theorem heq_marks {S S' : DecoratedSurface r} (h : S = S') : HEq S.marks S'.marks := by
  subst h
  rfl

/-- The sphere `Ŝ_k` is not the empty decorated surface, and not the sphere without marked
points. -/
theorem sphere_ne_empty (k : ℤ) :
    sphere r k ≠ DecoratedSurface.empty r ∧ sphere r k ≠ DecoratedSurface.Sanity.sphereEmpty r := by
  refine ⟨DecoratedSurface.Sanity.ne_empty_of_numComponents_ne_zero r _ one_ne_zero, fun h => ?_⟩
  have hm : (sphere r k).marks = (DecoratedSurface.Sanity.sphereEmpty r).marks :=
    eq_of_heq (heq_marks r h)
  have h1 : sphereLeftMark r ∈ (sphere r k).marks := Or.inl (Or.inl rfl)
  rw [hm] at h1
  exact h1

/-- **The spheres `Ŝ_k` are pairwise different.** -/
theorem sphere_injective : Function.Injective (sphere r) := by
  have key : ∀ k l : ℤ, k ≠ 0 → sphere r k = sphere r l → k = l := by
    intro k l hk h
    have hm : (sphere r k).marks = (sphere r l).marks := eq_of_heq (heq_marks r h)
    have h1 : sphereTopMark r k ∈ (sphere r k).marks := Or.inr ⟨hk, rfl⟩
    rw [hm] at h1
    rcases h1 with (h1 | h1) | ⟨-, h1⟩
    · exact absurd (congrArg MarkedPoint.pt h1) topPole_ne_leftPole
    · exact absurd (congrArg MarkedPoint.pt h1) topPole_ne_rightPole
    · exact (SimpleSanity.sigmaModule_iso_iff r k l).1
        ⟨CategoryTheory.eqToIso (congrArg MarkedPoint.colour h1)⟩
  intro k l h
  by_cases hk : k = 0
  · by_cases hl : l = 0
    · rw [hk, hl]
    · exact (key l k hl h.symm).symm
  · exact key k l hk h

/-- **The sphere `Ŝ_0` is the sphere with two points coloured by `V_0`** of the tests of
decorated surfaces. -/
theorem sphere_zero_eq_typicalSphere :
    sphere r 0 = DecoratedSurface.Sanity.typicalSphere r 0 := by
  have key : ∀ (M M' : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))) (h : M = M')
      (hf hi hb hR hL hT he) (hf' hi' hb' hR' hL' hT' he'),
      (⟨extendedSphere, 1, fun _ => bottomPole,
        fun x => ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ x]; trivial,
          fun j _ => Subsingleton.elim _ _⟩, M, hf, hi, hb,
        polarClass (MarkedPoint.pt '' M) hR hL _ hT
          (((0 : ℂ) + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), he⟩ :
          DecoratedSurface r) =
        ⟨extendedSphere, 1, fun _ => bottomPole,
        fun x => ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ x]; trivial,
          fun j _ => Subsingleton.elim _ _⟩, M', hf', hi', hb',
        polarClass (MarkedPoint.pt '' M') hR' hL' _ hT'
          (((0 : ℂ) + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), he'⟩ := by
    intro M M' h
    subst h
    intros
    rfl
  exact key _ _ (marks_sphere_zero r) _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Surface

section Framing

/-- At a point `q` of the great circle `y = 0` of the sphere, the position vector, a positive
multiple of the direction `(q_z, 0, -q_x)` of the circle and a vector `w` of space have
determinant `c w_y`. -/
theorem det_cons_circle {q : EuclideanSpace ℝ (Fin 3)} (hq : q 0 ^ 2 + q 2 ^ 2 = 1) (h1 : q 1 = 0)
    (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Fin.cons q ![c • !₂[q 2, 0, -q 0], w]) =
      c * w 1 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, h1]
  linear_combination (c * w 1) * hq

/-- The marked points of `Ŝ_k` lie on the great circle `y = 0` and are framed by the vector
`(0, 1, 0)`. -/
theorem mem_marks_sphere (k : ℤ) {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)}
    (hp : p ∈ (sphere r k).marks) :
    p.pt.1 0 ^ 2 + p.pt.1 2 ^ 2 = 1 ∧ p.pt.1 1 = 0 ∧
      spaceVector p.pt p.vec = EuclideanSpace.single 1 1 := by
  rcases hp with (rfl | rfl) | ⟨-, rfl⟩
  · exact ⟨by simp [sphereLeftMark, sphereMark, leftPole], leftPole_one,
      (sphereLeftMark_fields r).2.2.2.2⟩
  · exact ⟨by simp [sphereRightMark, sphereMark, rightPole], rightPole_one,
      (sphereRightMark_fields r).2.2.2.2⟩
  · exact ⟨by simp [sphereTopMark, sphereMark, topPole], topPole_one,
      (sphereTopMark_fields r k).2.2.2.2⟩

/-- **The framings of `Ŝ_k` point in the positive imaginary direction.**  Let `e` be an
orientation-preserving chart of the sphere around a marked point `p` of `Ŝ_k`, whose first
coordinate direction at `p` is a positive multiple of `(p_z, 0, -p_x)`: the direction at `p` of
the great circle `y = 0` run from the first point `(-1, 0, 0)` through `(0, 0, 1)` to the last
point `(1, 0, 0)`, the real axis of the source.  Then the second coordinate direction of `e` at
`p` has a positive scalar product with the framing of `p`. -/
theorem framing_positive (k : ℤ) {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)}
    (hp : p ∈ (sphere r k).marks)
    {e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier}
    (hes : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (heo : (Manifold.Orientation.euclidean 2).Preserves
      (ClosedOrientedManifold.sphere 2).orientation e)
    (he0 : e 0 = p.pt) {c : ℝ} (hc : 0 < c)
    (h1 : fderiv ℝ (fun y => (e y).1) 0 (EuclideanSpace.single 0 1) =
      c • !₂[p.pt.1 2, 0, -p.pt.1 0]) :
    0 < inner ℝ (fderiv ℝ (fun y => (e y).1) 0 (EuclideanSpace.single 1 1))
      (spaceVector p.pt p.vec) := by
  obtain ⟨hq, hq1, hv⟩ := mem_marks_sphere r k hp
  have hpos := (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (hes.mdifferentiableAt (by norm_num))).1 (heo 0)
  have hfam : (Fin.cons (e 0).1 fun j : Fin 2 =>
      fderiv ℝ (fun y => (e y).1) 0 (EuclideanSpace.single j (1 : ℝ)) :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      Fin.cons p.pt.1 ![c • !₂[p.pt.1 2, 0, -p.pt.1 0],
        fderiv ℝ (fun y => (e y).1) 0 (EuclideanSpace.single 1 1)] := by
    rw [he0, ← h1]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [hfam, det_cons_circle hq hq1] at hpos
  rw [hv, EuclideanSpace.inner_single_right]
  simpa using (pos_iff_pos_of_mul_pos hpos).1 hc

end Framing

section Class

variable (k : ℤ) {y : ↥(MarkedPoint.pt '' (sphere r k).marks)ᶜ} {γ : Path y y}

/-- **The class of `Ŝ_k` takes the value `-(r - 1)` on every positive loop around the first
point**, which is positive and of degree `r - 1`. -/
theorem evalLoop_left
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      (MarkedPoint.pt '' (sphere r k).marks) leftPole γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' Set.range (sphere r k).base) γ (sphere r k).cohomologyClass =
      -(((r : ℂ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rw [← (sphereRightMark_fields r).2.2.2.1]
  exact h.evalLoop_polarClass_left (rightPole_mem_sphereMarks r k) (leftPole_mem_sphereMarks r k) _
    (subsingleton_preimage_range_const bottomPole) _

/-- **The class of `Ŝ_k` takes the value `r - 1` on every positive loop around the last point**,
which is negative and of degree `r - 1`. -/
theorem evalLoop_right
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      (MarkedPoint.pt '' (sphere r k).marks) rightPole γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' Set.range (sphere r k).base) γ (sphere r k).cohomologyClass =
      (((r : ℂ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rw [← (sphereRightMark_fields r).2.2.2.1]
  exact h.evalLoop_polarClass_right (rightPole_mem_sphereMarks r k) (leftPole_mem_sphereMarks r k)
    _ (subsingleton_preimage_range_const bottomPole) _

/-- **The class of `Ŝ_k` vanishes on every positive loop around the middle point**, which is
coloured by `σ^k`, of degree `0`. -/
theorem evalLoop_top
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      (MarkedPoint.pt '' (sphere r k).marks) topPole γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' Set.range (sphere r k).base) γ (sphere r k).cohomologyClass = 0 :=
  h.evalLoop_polarClass_of_ne (rightPole_mem_sphereMarks r k) (leftPole_mem_sphereMarks r k) _
    (subsingleton_preimage_range_const bottomPole) _ topPole_ne_rightPole topPole_ne_leftPole

end Class

end Sanity

end Sphere

end CGP
