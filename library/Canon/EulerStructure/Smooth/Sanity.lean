/-
Tests for smooth Euler structures.
-/
import Canon.EulerStructure.Smooth
import Canon.EulerStructure.RelativeVectorField.Sanity
import Canon.Lemmas.ComplementaryLemmas.EulerStructure.SphereTwo
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Lemmas.EulerStructure.TorusWinding
import Canon.Lemmas.FurtherTheory.ChargeChern.ZeroSurgeryEuler
import Canon.Lemmas.FurtherTheory.SpinClass.SphereFields

/-!
# Tests for smooth Euler structures

* Two relative vector fields have the same class exactly when they are homologous; every smooth
  Euler structure is the class of a relative vector field.
* A field chosen from the class of `u` is homologous to `u`.
* On the torus the fields along the two circles give one class.
* The plane: the constant fields `e₀` and `-e₀` have the same class.  The line: the constant
  fields `1` and `-1` have different classes.
* A one-point manifold and the 2-sphere, with Euler characteristics one and two, have no smooth
  Euler structure.
* A manifold with boundary: on the half-line `[0, ∞)` the relative vector fields are the
  continuous fields pointing in the negative direction, out of the half-line at its end point,
  and there is exactly one smooth Euler structure, while the line has at least two.
* The torus `ℝ² / ℤ²`, a closed manifold with Euler characteristic zero: the unit vector field
  which turns `n 0` times along the first coordinate circle and `n 1` times along the second
  has a class for every `n` in `ℤ²`; the classes for `n` and `m` are equal only when `n = m`,
  the winding numbers being invariants of the homology class; and every smooth Euler structure
  of the torus is one of these classes.  So the smooth Euler structures of the torus are in
  bijection with `ℤ² = H₁(T²)`, and there are infinitely many of them.
* The 3-sphere, a manifold of dimension three with `H₁ = 0`, has exactly one smooth Euler
  structure, although not all of its fields without zeros are homotopic on the whole sphere.
* On `S¹ × S²`, a closed 3-manifold with `H₁ = ℤ`, first homology acts freely and transitively on
  the smooth Euler structures.
-/

namespace SmoothEulerStructure

open scoped Manifold Topology
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Two relative vector fields define the same smooth Euler structure exactly when they are
homologous. -/
theorem mk_eq_mk_iff {u v : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u)
    (hv : IsRelativeVectorField I v) : mk u hu = mk v hv ↔ Homologous I u v :=
  Quotient.eq

/-- A field chosen from the class `[u]` is homologous to `u` itself, and not only to a field
derived from `u`, such as the opposite field. -/
theorem homologous_out_mk {u : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u) :
    Homologous I (Quotient.out (mk u hu)).1 u :=
  Quotient.mk_out (s := relativeVectorFieldSetoid I M) ⟨u, hu⟩

/-- Every smooth Euler structure is the class of a relative vector field. -/
theorem exists_mk_eq (e : SmoothEulerStructure I M) :
    ∃ (u : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u), mk u hu = e := by
  induction e using Quotient.inductionOn with
  | h u => exact ⟨u.1, u.2, rfl⟩

end General

section Torus

/-- The distinguished smooth Euler structure of the torus `S¹ × S¹`: the class of the
left-invariant field along the second circle. -/
noncomputable def torusClass : SmoothEulerStructure ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  mk (mulInvariantVectorField torusSecond) isRelativeVectorField_torusSecond

/-- The distinguished smooth Euler structure of the torus is also the class of the
left-invariant field along the first circle. -/
theorem torusClass_eq_mk_torusFirst
    (h : IsRelativeVectorField ((𝓡 1).prod (𝓡 1)) (mulInvariantVectorField torusFirst)) :
    torusClass = mk (mulInvariantVectorField torusFirst) h :=
  (mk_eq_mk_iff _ _).2 homologous_torusSecond_torusFirst

/-- The three-dimensional torus, a closed 3-manifold, has a smooth Euler structure. -/
theorem nonempty_torusThree :
    Nonempty (SmoothEulerStructure (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ((Circle × Circle) × Circle)) :=
  ⟨mk _ isRelativeVectorField_torusThreeLast⟩

end Torus

section VectorSpace

/-- In the plane, the constant fields `e₀` and `-e₀` define the same smooth Euler structure. -/
theorem mk_plane_single_eq_mk_neg
    (h : IsRelativeVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun _ : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.single 0 (1 : ℝ)))
    (h' : IsRelativeVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun _ : EuclideanSpace ℝ (Fin 2) => -EuclideanSpace.single 0 (1 : ℝ))) :
    mk (fun _ : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.single 0 (1 : ℝ)) h =
      mk (fun _ : EuclideanSpace ℝ (Fin 2) => -EuclideanSpace.single 0 (1 : ℝ)) h' :=
  (mk_eq_mk_iff _ _).2 homologous_const_neg_plane

/-- On the real line, the constant fields `1` and `-1` define different smooth Euler
structures. -/
theorem mk_real_one_ne_mk_neg_one
    (h : IsRelativeVectorField 𝓘(ℝ, ℝ) (fun _ : ℝ => (1 : ℝ)))
    (h' : IsRelativeVectorField 𝓘(ℝ, ℝ) (fun _ : ℝ => (-1 : ℝ))) :
    mk (fun _ : ℝ => (1 : ℝ)) h ≠ mk (fun _ : ℝ => (-1 : ℝ)) h' := fun heq =>
  not_homologous_const_neg_real ((mk_eq_mk_iff _ _).1 heq)

/-- The one-point manifold `ℝ⁰` has no smooth Euler structure: it has no nonzero tangent
vector. -/
theorem isEmpty_point :
    IsEmpty (SmoothEulerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨u, hu, -⟩ := exists_mk_eq e
  exact hu.2.1 0 (@Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) _ (u 0) 0)

end VectorSpace

section HalfLine

/-- **Relative vector fields of the half-line.**  On the half-line `[0, ∞)`, whose boundary is
the end point `0`, the relative vector fields are exactly the continuous vector fields pointing
in the negative direction at every point: such a field points out of the half-line at the end
point and has no zero, and a field with these two properties cannot change its direction. -/
theorem isRelativeVectorField_halfLine_iff
    (V : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1)) :
    IsRelativeVectorField (𝓡∂ 1) (fun x : EuclideanHalfSpace 1 => V x) ↔
      Continuous V ∧ ∀ x, V x 0 < 0 := by
  constructor
  · intro hu
    have h1 : Continuous V := Manifold.continuous_tangent_modelSpace_iff.1 hu.1
    have hc : Continuous fun y : EuclideanHalfSpace 1 => V y 0 :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp h1
    have h0 : V 0 0 < 0 :=
      (isOutward_halfSpace_iff 0 rfl _).1
        (hu.2.2 0 ((Manifold.euclideanHalfSpace_mem_boundary_iff 0).2 rfl))
    refine ⟨h1, fun x => ?_⟩
    by_contra hx
    push Not at hx
    obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value₂
      (mem_univ (0 : EuclideanHalfSpace 1)) (mem_univ x) hc.continuousOn
      (continuousOn_const (c := (0 : ℝ))) h0.le hx
    refine hu.2.1 y ?_
    show V y = 0
    ext i
    rw [Subsingleton.elim i 0]
    exact hy
  · rintro ⟨h1, h2⟩
    refine ⟨Manifold.continuous_tangent_modelSpace_iff.2 h1, fun x h0 => ?_, fun x hx =>
      (isOutward_halfSpace_iff x ((Manifold.euclideanHalfSpace_mem_boundary_iff x).1 hx) _).2
        (h2 x)⟩
    have h3 : V x = 0 := h0
    have h4 := h2 x
    rw [h3] at h4
    simp at h4

/-- **The half-line has exactly one smooth Euler structure**: the class of the constant field
`-e₀`, which points out of the half-line at its end point.  Any two relative vector fields point
in the negative direction, so the straight homotopy between them has no zero and points outward
at the end point.  On the whole line, which has no boundary, the fields `1` and `-1` give two
different structures. -/
theorem eq_mk_halfLine_neg
    (h : IsRelativeVectorField (𝓡∂ 1)
      (fun _ : EuclideanHalfSpace 1 => -EuclideanSpace.single 0 (1 : ℝ)))
    (e : SmoothEulerStructure (𝓡∂ 1) (EuclideanHalfSpace 1)) :
    e = mk (fun _ : EuclideanHalfSpace 1 => -EuclideanSpace.single 0 (1 : ℝ)) h := by
  obtain ⟨u, hu, rfl⟩ := exists_mk_eq e
  let V : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1) := fun x => u x
  obtain ⟨h1, h2⟩ := (isRelativeVectorField_halfLine_iff V).1 hu
  let F : ℝ → EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1) := fun t y =>
    (1 - t) • V y + t • (-EuclideanSpace.single 0 (1 : ℝ))
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, F t y 0 < 0 := by
    intro t ht y
    have h4 := h2 y
    have h5 : F t y 0 = (1 - t) * V y 0 - t := by
      simp [F, sub_eq_add_neg]
    rw [h5]
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa using h4
    · nlinarith [ht.2, mul_nonneg (sub_nonneg.2 ht.2) (neg_nonneg.2 h4.le)]
  refine (mk_eq_mk_iff hu _).2 fun x => ⟨fun t y => F t y, ?_, fun t ht y _ => ⟨fun h0 => ?_,
    fun hb => (isOutward_halfSpace_iff y
      ((Manifold.euclideanHalfSpace_mem_boundary_iff y).1 hb) _).2 (hF t ht y)⟩,
    fun y _ => ⟨?_, ?_⟩⟩
  · refine Manifold.continuousOn_tangent_modelSpace_iff.2 ⟨continuous_snd.continuousOn, ?_⟩
    have h3 : Continuous fun p : ℝ × EuclideanHalfSpace 1 => F p.1 p.2 :=
      ((continuous_const.sub continuous_fst).smul (h1.comp continuous_snd)).add
        (continuous_fst.smul continuous_const)
    exact h3.continuousOn
  · have h3 := hF t ht y
    have h5 : F t y = 0 := h0
    rw [h5] at h3
    simp at h3
  · show F 0 y = V y
    simp [F]
  · show F 1 y = _
    simp [F]

/-- The set of smooth Euler structures of the half-line is a single point. -/
theorem nonempty_unique_halfLine :
    Nonempty (Unique (SmoothEulerStructure (𝓡∂ 1) (EuclideanHalfSpace 1))) :=
  ⟨⟨⟨mk _ isRelativeVectorField_halfLine_neg⟩, eq_mk_halfLine_neg _⟩⟩

end HalfLine

section WindingField

open Manifold Manifold.FlatTorus

/-- **Smooth Euler structures of the torus with different winding numbers are different.**  On
the flat torus `ℝ² / ℤ²` let `w n` be the unit vector field whose direction at the image of `x`
has the angle `2 π (n 0 * x 0 + n 1 * x 1)`: it turns `n 0` times along the first coordinate
circle and `n 1` times along the second (`SmoothEulerStructure.windingField`).  The classes of
`w n` and `w m` are equal exactly when `n = m`: a homotopy through fields without zeros on the
complement of a point cannot change a winding number.  So `n ↦ [w n]` is an injection of
`ℤ² = H₁(T²)` into the set of smooth Euler structures of the torus. -/
theorem mk_windingField_eq_iff (n m : Fin 2 → ℤ) :
    mk (windingField n) (isRelativeVectorField_windingField n) =
      mk (windingField m) (isRelativeVectorField_windingField m) ↔ n = m :=
  ⟨fun h => eq_of_homologous_windingField ((mk_eq_mk_iff _ _).1 h), fun h => by subst h; rfl⟩

/-- The winding field with both winding numbers zero is the first coordinate field of the
torus, the constant field `e₀`. -/
theorem windingField_zero : windingField 0 = torusFrame (0 : Fin 2) := by
  funext q
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [windingField_proj]
  show (!₂[Real.cos (2 * Real.pi * (((0 : Fin 2 → ℤ) 0 : ℤ) * x 0 + ((0 : Fin 2 → ℤ) 1 : ℤ) * x 1)),
    Real.sin (2 * Real.pi * (((0 : Fin 2 → ℤ) 0 : ℤ) * x 0 + ((0 : Fin 2 → ℤ) 1 : ℤ) * x 1))] :
      EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 (1 : ℝ)
  ext i
  fin_cases i <;> simp

/-- **The smooth Euler structures of the torus.**  The map `n ↦ [w n]`, from `ℤ²` to the set of
smooth Euler structures of the torus `ℝ² / ℤ²`, is a bijection: besides being injective, it is
onto, since every vector field without zeros on the torus is homologous to the winding field
with its own winding numbers.  This is the bijection between `H₁(T) = ℤ²` and `vect(T)` of the
source, with the class of the constant field `w 0` as the distinguished element. -/
theorem bijective_mk_windingField :
    Function.Bijective fun n : Fin 2 → ℤ =>
      mk (windingField n) (isRelativeVectorField_windingField n) := by
  refine ⟨fun n m h => (mk_windingField_eq_iff n m).1 h, fun e => ?_⟩
  obtain ⟨u, hu, rfl⟩ := exists_mk_eq e
  obtain ⟨n, hn⟩ := exists_homologous_windingField hu
  exact ⟨n, ((mk_eq_mk_iff hu _).2 hn).symm⟩

/-- The torus `ℝ² / ℤ²` has infinitely many smooth Euler structures: the classes of the winding
fields are pairwise different. -/
theorem infinite_flatTorus : Infinite (SmoothEulerStructure (𝓡 2) (FlatTorus 2)) :=
  Infinite.of_injective
    (fun n : Fin 2 → ℤ => mk (windingField n) (isRelativeVectorField_windingField n))
    fun n m h => (mk_windingField_eq_iff n m).1 h

/-- On the torus the class of the first coordinate field differs from the class of the field
which turns once along the first coordinate circle. -/
theorem mk_torusFrame_zero_ne_mk_windingField
    (h : IsRelativeVectorField (𝓡 2) (torusFrame (0 : Fin 2))) :
    mk (torusFrame (0 : Fin 2)) h ≠
      mk (windingField ![1, 0]) (isRelativeVectorField_windingField ![1, 0]) := by
  intro heq
  have h1 : mk (windingField 0) (isRelativeVectorField_windingField 0) =
      mk (windingField ![1, 0]) (isRelativeVectorField_windingField ![1, 0]) := by
    rw [← heq]
    congr 1
    exact windingField_zero
  have h2 := congrFun ((mk_windingField_eq_iff 0 ![1, 0]).1 h1) 0
  simp at h2

end WindingField

section SphereTwo

open Metric

/-- The 2-sphere has no smooth Euler structure: by the hairy ball theorem every vector field on it
has a zero. -/
theorem isEmpty_sphereTwo :
    IsEmpty (SmoothEulerStructure (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨fun e => let ⟨u, hu, _⟩ := exists_mk_eq e
    ComplementaryLemmas.not_isRelativeVectorField_sphereTwo u hu⟩

end SphereTwo

section SphereThree

open Metric

/-- **The 3-sphere has exactly one smooth Euler structure**: a point is removed before fields are
compared up to homotopy, which kills the Hopf invariant of their coefficients. -/
theorem nonempty_unique_sphereThree :
    Nonempty (Unique (SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  ⟨{  default := mk _ Manifold3.isRelativeVectorField_quatFrame_single
      uniq := fun e => by
        obtain ⟨u, hu, rfl⟩ := exists_mk_eq e
        exact (mk_eq_mk_iff hu Manifold3.isRelativeVectorField_quatFrame_single).2
          (Manifold.homologous_sphere_three hu Manifold3.isRelativeVectorField_quatFrame_single) }⟩

/-- **A point is taken out.**  On the 3-sphere of unit quaternions the fields `x ↦ x i` and
`x ↦ i x` define the same smooth Euler structure, although no homotopy through fields without zeros
on the whole sphere joins them: it would make the Hopf map homotopic to a constant. -/
theorem mk_hopfField_eq :
    mk _ Manifold3.isRelativeVectorField_quatFrame_single =
        mk hopfField isRelativeVectorField_hopfField ∧
      ¬ ∃ F : ℝ → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x,
        ContinuousOn (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
            (Icc 0 1 ×ˢ univ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t x ≠ 0) ∧
        ∀ x, F 0 x = Manifold.quatFrame x (EuclideanSpace.single 0 1) ∧ F 1 x = hopfField x :=
  ⟨(mk_eq_mk_iff _ _).2 (Manifold.homologous_sphere_three
    Manifold3.isRelativeVectorField_quatFrame_single isRelativeVectorField_hopfField),
    fun ⟨_, hF, hF0, h01⟩ => not_homotopic_coeffMap_hopfField
      (homotopic_coeffMap hF hF0 (fun x => (h01 x).1) fun x => (h01 x).2)⟩

end SphereThree

section ProductOfSpheres

open scoped ContDiff
open Metric FurtherTheory.IsEulerChernClass

/-- **First homology acts freely and transitively** on the smooth Euler structures of `S¹ × S²`, the
surgery on the unknot framed by `0`: one class, and no other, carries a given structure to another.
The class of a knot turns a field over inside a solid torus about the knot. -/
theorem existsUnique_homologyAction {M : Type} [TopologicalSpace M]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o φ)
    (e e' : SmoothEulerStructure (𝓡 3) M) : ∃! h, HomologyAction h e e' :=
  FurtherTheory.ChargeChern.existsUnique_homologyAction_zeroSurgery hφ e e'

end ProductOfSpheres

end SmoothEulerStructure
