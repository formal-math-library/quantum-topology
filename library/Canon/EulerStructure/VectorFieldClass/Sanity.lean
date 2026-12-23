/-
Tests for the set of smooth Euler structures of a manifold.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.EulerStructure.Smooth.Sanity
import Canon.Lemmas.EulerStructure.IntervalField
import Canon.Lemmas.FurtherNotions.AnnulusClasses

/-!
# Tests for the set `vect(M)` of smooth Euler structures

* Two relative vector fields have the same class exactly when they are homologous, and every
  element of `vect(M)` is the class of a relative vector field.
* The circle, a compact manifold of dimension one: the two invariant fields `v` and `-v` have
  different classes.
* The torus `S¹ × S¹`: the invariant fields along the two circles have the same class.  The
  three-dimensional torus has a smooth Euler structure.
* The 3-sphere has exactly one smooth Euler structure, and so has the disjoint union of two
  3-spheres: one point is taken out of each component.
* The torus `ℝ² / ℤ²`: the classes of the unit fields with winding numbers `n` in `ℤ²` are
  pairwise different and exhaust `vect`, which is thus in bijection with `ℤ²`.
* Outside the compact case: in the plane the constant fields `e₀` and `-e₀` have the same class,
  on the line the constant fields `1` and `-1` have different classes.
* A one-point manifold, of dimension zero, has no smooth Euler structure.
* A manifold with boundary: the half-line `[0, ∞)` has exactly one smooth Euler structure.  It
  is the class of the fields pointing in the negative direction, out of the half-line at its end
  point, and of no other field: the constant field `-e₀` has a class, the constant field `e₀`,
  directed into the half-line, has none.
* Compact manifolds with boundary: the interval `[0, 1]` has no smooth Euler structure, the
  annulus `S¹ × [0, 1]` and the thickened torus `S¹ × S¹ × [0, 1]`, a compact 3-manifold whose
  boundary is two tori, have one.  Two fields on the annulus which fields without zeros join have
  different classes, as these do not all point out of the annulus.
-/

namespace Manifold.VectorFieldClass

open scoped Manifold Topology
open SmoothEulerStructure

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Two relative vector fields have the same class in `vect(M)` exactly when they are
homologous. -/
theorem mk_eq_mk_iff {u v : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u)
    (hv : IsRelativeVectorField I v) : mk u hu = mk v hv ↔ Homologous I u v :=
  SmoothEulerStructure.mk_eq_mk_iff hu hv

/-- Every element of `vect(M)` is the class of a relative vector field. -/
theorem exists_mk_eq (e : VectorFieldClass I M) :
    ∃ (u : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u), mk u hu = e :=
  SmoothEulerStructure.exists_mk_eq e

end General

section Compact

/-- On the circle, the classes of the invariant fields `v` and `-v` are different: a field
without zeros on an arc cannot turn round. -/
theorem mk_circle_ne_mk_neg (v : GroupLieAlgebra (𝓡 1) Circle)
    (h : IsRelativeVectorField (𝓡 1) (mulInvariantVectorField v))
    (h' : IsRelativeVectorField (𝓡 1) (mulInvariantVectorField (-v))) :
    mk (mulInvariantVectorField v) h ≠ mk (mulInvariantVectorField (-v)) h' := fun heq =>
  not_homologous_circle_neg v ((mk_eq_mk_iff h h').1 heq)

/-- On the torus `S¹ × S¹`, the invariant fields along the second and along the first circle
have the same class: a rotation of the tangent planes carries one to the other. -/
theorem mk_torusSecond_eq_mk_torusFirst
    (h : IsRelativeVectorField ((𝓡 1).prod (𝓡 1)) (mulInvariantVectorField torusFirst)) :
    mk (mulInvariantVectorField torusSecond) isRelativeVectorField_torusSecond =
      mk (mulInvariantVectorField torusFirst) h :=
  (mk_eq_mk_iff _ _).2 homologous_torusSecond_torusFirst

/-- The three-dimensional torus, a closed 3-manifold, has a smooth Euler structure. -/
theorem nonempty_torusThree :
    Nonempty (VectorFieldClass (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ((Circle × Circle) × Circle)) :=
  ⟨mk _ isRelativeVectorField_torusThreeLast⟩

/-- The 3-sphere, a closed 3-manifold with `H₁ = 0`, has exactly one smooth Euler structure.  Fields
are compared with one point removed; over the whole sphere their homotopy classes form a copy of
`ℤ`. -/
theorem nonempty_unique_sphereThree :
    Nonempty (Unique (VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  SmoothEulerStructure.nonempty_unique_sphereThree

/-- **One point is taken out of each component**: the disjoint union of two 3-spheres has exactly
one smooth Euler structure. -/
theorem nonempty_unique_twoSpheres :
    Nonempty (Unique (VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  SmoothEulerStructure.nonempty_unique_twoSpheres

/-- On the torus `ℝ² / ℤ²`, the unit fields `w n` and `w m` which turn `n 0` and `m 0` times
along the first coordinate circle, `n 1` and `m 1` times along the second, have the same class
only when `n = m`. -/
theorem mk_windingField_eq_iff (n m : Fin 2 → ℤ) :
    mk (windingField n) (isRelativeVectorField_windingField n) =
      mk (windingField m) (isRelativeVectorField_windingField m) ↔ n = m :=
  SmoothEulerStructure.mk_windingField_eq_iff n m

/-- The smooth Euler structures of the torus `ℝ² / ℤ²` are the classes of the fields `w n`, one
for each `n` in `ℤ² = H₁(T²)`. -/
theorem bijective_mk_windingField :
    Function.Bijective fun n : Fin 2 → ℤ =>
      mk (windingField n) (isRelativeVectorField_windingField n) :=
  SmoothEulerStructure.bijective_mk_windingField

end Compact

section VectorSpace

/-- In the plane, the constant fields `e₀` and `-e₀` have the same class: a rotation joins
them. -/
theorem mk_plane_single_eq_mk_neg
    (h : IsRelativeVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun _ : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.single 0 (1 : ℝ)))
    (h' : IsRelativeVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun _ : EuclideanSpace ℝ (Fin 2) => -EuclideanSpace.single 0 (1 : ℝ))) :
    mk (fun _ : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.single 0 (1 : ℝ)) h =
      mk (fun _ : EuclideanSpace ℝ (Fin 2) => -EuclideanSpace.single 0 (1 : ℝ)) h' :=
  SmoothEulerStructure.mk_plane_single_eq_mk_neg h h'

/-- On the real line, the constant fields `1` and `-1` have different classes. -/
theorem mk_real_one_ne_mk_neg_one
    (h : IsRelativeVectorField 𝓘(ℝ, ℝ) (fun _ : ℝ => (1 : ℝ)))
    (h' : IsRelativeVectorField 𝓘(ℝ, ℝ) (fun _ : ℝ => (-1 : ℝ))) :
    mk (fun _ : ℝ => (1 : ℝ)) h ≠ mk (fun _ : ℝ => (-1 : ℝ)) h' :=
  SmoothEulerStructure.mk_real_one_ne_mk_neg_one h h'

/-- The one-point manifold `ℝ⁰` has no smooth Euler structure: it has no nonzero tangent
vector. -/
theorem isEmpty_point :
    IsEmpty (VectorFieldClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))) :=
  SmoothEulerStructure.isEmpty_point

end VectorSpace

section HalfLine

/-- The half-line `[0, ∞)`, whose boundary is its end point, has exactly one smooth Euler
structure: every relative vector field points in the negative direction, out of the half-line at
the end point. -/
theorem nonempty_unique_halfLine :
    Nonempty (Unique (VectorFieldClass (𝓡∂ 1) (EuclideanHalfSpace 1))) :=
  SmoothEulerStructure.nonempty_unique_halfLine

/-- **Directed out of the half-line, not into it.**  A vector field `V` of the half-line
`[0, ∞)` has a class, which is then the smooth Euler structure of the half-line, exactly when it
is continuous and points in the negative direction at every point.  At the end point `0`, the
boundary of the half-line, the negative direction is the one that leaves the half-line. -/
theorem exists_forall_eq_mk_halfLine_iff (V : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1)) :
    (∃ h : IsRelativeVectorField (𝓡∂ 1) (fun x : EuclideanHalfSpace 1 => V x),
        ∀ e : VectorFieldClass (𝓡∂ 1) (EuclideanHalfSpace 1), e = mk _ h) ↔
      Continuous V ∧ ∀ x, V x 0 < 0 :=
  ⟨fun ⟨h, _⟩ => (isRelativeVectorField_halfLine_iff V).1 h, fun hV =>
    ⟨(isRelativeVectorField_halfLine_iff V).2 hV, fun e =>
      (eq_mk_halfLine_neg isRelativeVectorField_halfLine_neg e).trans
        (eq_mk_halfLine_neg isRelativeVectorField_halfLine_neg _).symm⟩⟩

/-- The smooth Euler structure of the half-line is the class of the constant field `-e₀`, which
at the end point is directed out of the half-line. -/
theorem exists_forall_eq_mk_halfLine_neg :
    ∃ h : IsRelativeVectorField (𝓡∂ 1)
        (fun _ : EuclideanHalfSpace 1 => -EuclideanSpace.single 0 (1 : ℝ)),
      ∀ e : VectorFieldClass (𝓡∂ 1) (EuclideanHalfSpace 1), e = mk _ h :=
  ⟨isRelativeVectorField_halfLine_neg, eq_mk_halfLine_neg _⟩

/-- The constant field `e₀` of the half-line, which at the end point is directed into the
half-line, is not a relative vector field: no smooth Euler structure is its class. -/
theorem not_exists_eq_mk_halfLine_pos (e : VectorFieldClass (𝓡∂ 1) (EuclideanHalfSpace 1)) :
    ¬ ∃ h : IsRelativeVectorField (𝓡∂ 1)
        (fun _ : EuclideanHalfSpace 1 => EuclideanSpace.single 0 (1 : ℝ)), e = mk _ h :=
  fun ⟨h, _⟩ => not_isRelativeVectorField_halfLine_pos h

end HalfLine

section CompactBoundary

/-- The interval `[0, 1]`, a compact manifold whose boundary is its two end points, has no smooth
Euler structure: a continuous vector field directed out of the interval at both end points has a
zero. -/
theorem isEmpty_unitInterval : IsEmpty (VectorFieldClass (𝓡∂ 1) unitInterval) :=
  ⟨fun e => by
    obtain ⟨u, hu, -⟩ := exists_mk_eq e
    exact not_isRelativeVectorField_unitInterval u hu⟩

/-- The annulus `S¹ × [0, 1]`, a compact surface whose boundary is the two circles `S¹ × {0}`
and `S¹ × {1}`, has a smooth Euler structure: the class of the field with the invariant field of
the circle as component along `S¹` and `(2 t - 1) ∂/∂t` as component along `[0, 1]`, which is
directed out of the annulus along both boundary circles. -/
theorem nonempty_annulus :
    Nonempty (VectorFieldClass ((𝓡 1).prod (𝓡∂ 1)) (Circle × unitInterval)) :=
  ⟨mk _ (isRelativeVectorField_cylinderField isRelativeVectorField_circle)⟩

/-- **The fields of a homotopy point out of the manifold too.**  On the annulus `S¹ × [0, 1]` the
fields `w + (2 t - 1) ∂/∂t` and `-w + (2 t - 1) ∂/∂t`, where `w` is the unit field of the circle,
have different classes, although fields without zeros join them. -/
theorem mk_annulus_ne :
    ∃ (h : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 1))
          (cylinderField (FlatTorus.torusFrame (0 : Fin 1))))
        (h' : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 1))
          (cylinderField fun p => -FlatTorus.torusFrame (0 : Fin 1) p)), mk _ h ≠ mk _ h' :=
  ⟨isRelativeVectorField_annulus.1, isRelativeVectorField_annulus.2, fun h =>
    not_homologous_annulus ((SmoothEulerStructure.mk_eq_mk_iff _ _).1 h)⟩

/-- The thickened torus `S¹ × S¹ × [0, 1]`, a compact 3-manifold whose boundary is the two tori
`S¹ × S¹ × {0}` and `S¹ × S¹ × {1}`, has a smooth Euler structure: the class of the field with
the invariant field along the second circle as component along the torus and `(2 t - 1) ∂/∂t`
as component along `[0, 1]`. -/
theorem nonempty_thickenedTorus :
    Nonempty (VectorFieldClass (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
      ((Circle × Circle) × unitInterval)) :=
  ⟨mk _ (isRelativeVectorField_cylinderField isRelativeVectorField_torusSecond)⟩

end CompactBoundary

end Manifold.VectorFieldClass
