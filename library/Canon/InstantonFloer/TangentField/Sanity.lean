/-
Tests for the vector fields without zeros that are tangent to a link.
-/
import Canon.InstantonFloer.TangentField
import Canon.Knot.Standard
import Canon.Lemmas.InstantonFloer.CircleField
import Canon.Lemmas.InstantonFloer.HopfField
import Canon.Lemmas.InstantonFloer.TangentField
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Tests for `SingularInstanton.TangentField`

* In any manifold: the zero section is no such field, and the factor by which a field is a
  multiple of the velocity of the link is not zero.  A field tangent to a link is tangent to its
  sublinks and to the link with its components run through backwards, and its multiples by a
  constant that is not zero are tangent to the link.
* In `ℝ³`: a field is a smooth map.  The field `(-y, x, 1 - x² - y²)` and its negative are
  tangent to the plane circle; the constant field `(0, 0, 1)` has no zeros and is not.
* In the 3-sphere a field is the same as three functions on the unit quaternions that are smooth,
  have no common zero, give a multiple of the velocity along the link and vanish off the sphere.
  Its value at a unit quaternion `x` is `x w` for the imaginary quaternion `w` of its components,
  tangent to the sphere and not zero, and it is the image of the field under the inclusion.
* Example: the field `x ↦ x i`, with the components `(1, 0, 0)`, is tangent to the Hopf link of
  the two great circles; it is the velocity of the first circle and minus the velocity of the
  second.  The field `x ↦ x j` has no zeros and is not tangent to that link.
-/

namespace SingularInstanton

namespace TangentFieldSanity

open scoped Manifold Quaternion ContDiff RealInnerProductSpace
open Metric

noncomputable section

/-! ### Any manifold -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {L : Knot.Link I M n}

/-- What fails: on a manifold that is not empty the zero section is tangent to no link. -/
theorem not_exists_toSection_eq_zero [Nonempty M] :
    ¬ ∃ J : TangentField L, ∀ x, J.toSection x = 0 :=
  fun ⟨J, h⟩ => J.ne_zero (Classical.arbitrary M) (h _)

/-- Along the link a field is a multiple of the velocity by a factor that is not zero. -/
theorem exists_toSection_eq_smul (J : TangentField L) (i : Fin n) (t : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ J.toSection (L i t) = c • mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ) := by
  obtain ⟨c, hc⟩ := J.tangent i t
  exact ⟨c, fun h => J.ne_zero (L i t) (by rw [hc, h, zero_smul]), hc⟩

/-- A field tangent to a link is tangent to each of its sublinks. -/
def sublink {m : ℕ} (J : TangentField L) (f : Fin m ↪ Fin n) : TangentField (L.sublink f) where
  toSection := J.toSection
  contMDiff := J.contMDiff
  ne_zero := J.ne_zero
  tangent j t := J.tangent (f j) t

/-- The field of a sublink has the same values. -/
theorem sublink_toSection {m : ℕ} (J : TangentField L) (f : Fin m ↪ Fin n) :
    (sublink J f).toSection = J.toSection :=
  rfl

/-- A field tangent to a link is tangent to the link with all its components run through
backwards: the directions of the components are not used. -/
def reverse (J : TangentField L) : TangentField L.reverse where
  toSection := J.toSection
  contMDiff := J.contMDiff
  ne_zero := J.ne_zero
  tangent i t := by
    obtain ⟨c, hc⟩ := J.tangent i (-t)
    refine ⟨-c, ?_⟩
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (L i) (-t) :=
      (L.contMDiff i).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) t :=
      contDiff_neg.contMDiff.mdifferentiableAt one_ne_zero
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) t (1 : ℝ) = (-1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u : ℝ => -u) (x := t)).trans
        (hasDerivAt_neg t).deriv
    have h4 : mfderiv 𝓘(ℝ, ℝ) I (L.reverse i) t (1 : ℝ) =
        -mfderiv 𝓘(ℝ, ℝ) I (L i) (-t) (1 : ℝ) := by
      show mfderiv 𝓘(ℝ, ℝ) I (L i ∘ fun u : ℝ => -u) t (1 : ℝ) = _
      rw [mfderiv_comp t h1 h2]
      refine ((congrArg (mfderiv 𝓘(ℝ, ℝ) I (L i) (-t)) h3).trans ?_)
      exact map_neg (mfderiv 𝓘(ℝ, ℝ) I (L i) (-t)) (1 : ℝ)
    exact hc.trans ((neg_smul_neg c (mfderiv 𝓘(ℝ, ℝ) I (L i) (-t) (1 : ℝ))).symm.trans
      (congrArg ((-c) • ·) h4).symm)

/-- The field of the reversed link has the same values. -/
theorem reverse_toSection (J : TangentField L) : (reverse J).toSection = J.toSection :=
  rfl

/-- The multiple of a field tangent to a link by a constant that is not zero. -/
def scale (J : TangentField L) (r : ℝ) (hr : r ≠ 0) : TangentField L where
  toSection x := r • J.toSection x
  contMDiff := ContMDiff.smul_section (contMDiff_const (c := r)) J.contMDiff
  ne_zero x := smul_ne_zero hr (J.ne_zero x)
  tangent i t := by
    obtain ⟨c, hc⟩ := J.tangent i t
    exact ⟨r * c, by rw [hc, smul_smul]⟩

/-- The values of a multiple of a field are the multiples of its values. -/
theorem scale_toSection (J : TangentField L) (r : ℝ) (hr : r ≠ 0) (x : M) :
    (scale J r hr).toSection x = r • J.toSection x :=
  rfl

end General

/-! ### The plane circle in `ℝ³` -/

section Euclidean

open Knot

/-- A field tangent to a link of `ℝ³` is a smooth map. -/
theorem contDiff_toSection {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (J : TangentField L) :
    ContDiff ℝ ∞ fun p => (J.toSection p : EuclideanSpace ℝ (Fin 3)) :=
  contMDiff_vectorSpace_iff_contDiff.1 J.contMDiff

/-- The velocity of the plane circle is `(-sin t, cos t, 0)`. -/
theorem mfderiv_unknot (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (unknot 0) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      circleField (unknot 0 t) := by
  have hd : HasDerivAt unknotCurve !₂[-Real.sin t, Real.cos t, 0] t := by
    rw [unknotCurve_eq_xyCircle]
    exact hasDerivAt_xyCircle 0 t
  have h0 : circleField (unknot 0 t) = !₂[-Real.sin t, Real.cos t, 0] := by
    show circleField (unknotCurve t) = _
    ext i
    fin_cases i <;> simp [circleField, unknotCurve]
    linarith [Real.sin_sq_add_cos_sq t]
  rw [h0, mfderiv_eq_fderiv]
  exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := unknotCurve) (x := t)).trans hd.deriv

/-- The field `(-y, x, 1 - x² - y²)` is tangent to the plane circle; it follows its direction. -/
theorem exists_toSection_eq_circleField :
    ∃ J : TangentField unknot, ∀ p, J.toSection p = circleField p :=
  ⟨{ toSection := circleField
     contMDiff := contMDiff_vectorSpace_iff_contDiff.2 contDiff_circleField
     ne_zero := circleField_ne_zero
     tangent := fun i t => ⟨1, by
       rw [Subsingleton.elim i 0, one_smul]
       exact (mfderiv_unknot t).symm⟩ }, fun _ => rfl⟩

/-- The field `(y, -x, x² + y² - 1)`, which runs against the direction of the plane circle, is
tangent to it too. -/
theorem exists_toSection_eq_neg_circleField :
    ∃ J : TangentField unknot, ∀ p, J.toSection p = -circleField p :=
  ⟨{ toSection := fun p => -circleField p
     contMDiff := contMDiff_vectorSpace_iff_contDiff.2 contDiff_circleField.neg
     ne_zero := fun p => neg_ne_zero.2 (circleField_ne_zero p)
     tangent := fun i t => ⟨-1, by
       rw [Subsingleton.elim i 0, neg_one_smul]
       exact congrArg Neg.neg (mfderiv_unknot t).symm⟩ }, fun _ => rfl⟩

/-- What fails: the constant field `(0, 0, 1)` has no zeros and is not tangent to the plane
circle, whose velocity is horizontal. -/
theorem not_exists_toSection_eq_vertical :
    ¬ ∃ J : TangentField unknot, ∀ p, J.toSection p = (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨J, h⟩
  obtain ⟨c, hc⟩ := J.tangent 0 0
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
    ((h (unknot 0 0)).symm.trans (hc.trans (congrArg (c • ·) (mfderiv_unknot 0))))
  have h0 : (unknot 0 0 : EuclideanSpace ℝ (Fin 3)) = unknotCurve 0 := rfl
  simp [circleField, h0, unknotCurve] at h2
  exact one_ne_zero (h2.trans (mul_zero c))

end Euclidean

/-! ### The 3-sphere: components in the left-invariant frame -/

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- On the 3-sphere the fields tangent to a link are the triples of functions on the quaternions
that are smooth on the sphere, have no common zero there, combine along the link to multiples of
the velocity and vanish off the sphere: each triple is the components of exactly one field. -/
theorem existsUnique_toFun_eq (v : Fin 3 → ℍ[ℝ] → ℝ) (hv : ∀ a, SmoothOn (v a) (sphere 0 1))
    (hne : ∀ q : ℍ[ℝ], ‖q‖ = 1 → ∃ a, v a q ≠ 0)
    (htan : ∀ i t, ∃ c : ℝ, ∑ a, v a (toQuaternion (K i t)) • (toQuaternion (K i t) * imUnit a) =
      c • toQuaternion (deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) t))
    (h0 : ∀ a (q : ℍ[ℝ]), ‖q‖ ≠ 1 → v a q = 0) :
    ∃! J : TangentField K, J.toFun = v := by
  refine ⟨TangentField.ofComponents v hv hne htan, funext fun a => funext fun q => ?_, ?_⟩
  · by_cases hq : ‖q‖ = 1
    · exact TangentField.toFun_ofComponents v hv hne htan a hq
    · rw [TangentField.eq_zero _ a q hq, h0 a q hq]
  · exact fun J hJ => TangentField.ext_toFun fun a q hq => by
      rw [hJ, TangentField.toFun_ofComponents v hv hne htan a hq]

/-- The components of a field have the laws of such a triple. -/
theorem toFun_laws (J : TangentField K) :
    (∀ a, SmoothOn (J.toFun a) (sphere 0 1)) ∧
      (∀ q : ℍ[ℝ], ‖q‖ = 1 → ∃ a, J.toFun a q ≠ 0) ∧
      (∀ i t, ∃ c : ℝ, J.vector (toQuaternion (K i t)) =
        c • toQuaternion (deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) t)) ∧
      ∀ a (q : ℍ[ℝ]), ‖q‖ ≠ 1 → J.toFun a q = 0 :=
  ⟨J.smoothOn, J.exists_ne_zero, J.exists_vector_eq, J.eq_zero⟩

/-- The value of a field at `x` is `x w`, where `w = v₁ i + v₂ j + v₃ k` is the imaginary
quaternion with the three components of the field at `x`. -/
theorem vector_eq_mul (J : TangentField K) (x : ℍ[ℝ]) :
    J.vector x = x * ∑ a, J.toFun a x • imUnit a := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (mul_smul_comm _ _ _).symm

/-- The value written with the components is the value of the section, seen in `ℝ⁴`. -/
theorem vector_toQuaternion (J : TangentField K)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    J.vector (toQuaternion x) = toQuaternion
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x
        (J.toSection x)) :=
  J.vector_toQuaternion x

/-- The value of a field at a point of the sphere is not zero. -/
theorem vector_ne_zero (J : TangentField K) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : J.vector x ≠ 0 := by
  obtain ⟨p, rfl⟩ := exists_toQuaternion_eq hx
  rw [J.vector_toQuaternion, toQuaternion_eq_symm]
  exact (map_ne_zero_iff _ (LinearIsometryEquiv.injective _)).2 (J.ambient_ne_zero p)

/-- The value of a field at a point `x` of the sphere is tangent to the sphere: it is orthogonal
to `x`. -/
theorem re_star_mul_vector (J : TangentField K) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (star x * J.vector x).re = 0 := by
  rw [vector_eq_mul, ← mul_assoc, star_mul_of_norm_eq_one hx, one_mul]
  exact (sum_smul_imUnit_components fun a => J.toFun a x).1

/-- The law of tangency, for the value of the field: at every point of the link the value is a
multiple of the velocity of the link by a factor that is not zero. -/
theorem exists_vector_eq_smul (J : TangentField K) (i : Fin n) (t : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ J.vector (toQuaternion (K i t)) =
      c • toQuaternion (deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) t) := by
  obtain ⟨c, hc⟩ := J.exists_vector_eq i t
  refine ⟨c, ?_, hc⟩
  rintro rfl
  exact vector_ne_zero J (norm_toQuaternion_link K i t) (hc.trans (zero_smul _ _))

/-- The components of a multiple of a field are the multiples of its components. -/
theorem scale_toFun (J : TangentField K) (r : ℝ) (hr : r ≠ 0) :
    (scale J r hr).toFun = fun a x => r * J.toFun a x := by
  funext a q
  by_cases hq : ‖q‖ = 1
  · obtain ⟨p, rfl⟩ := exists_toQuaternion_eq hq
    rw [TangentField.toFun_toQuaternion, TangentField.toFun_toQuaternion, TangentField.ambient,
      scale_toSection, map_smul, toQuaternion_eq_symm, toQuaternion_eq_symm]
    have e : Quaternion.linearIsometryEquivTuple.symm (r • J.ambient p) =
        r • Quaternion.linearIsometryEquivTuple.symm (J.ambient p) := map_smul _ _ _
    exact (congrArg (fun w : ℍ[ℝ] => ⟪w, toQuaternion p * imUnit a⟫) e).trans
      (real_inner_smul_left _ _ r)
  · simp [TangentField.eq_zero _ a q hq]

/-! ### The Hopf link and the left-invariant fields -/

/-- The left-invariant field `e₁` is tangent to the Hopf link of the two great circles
`(cos t, sin t, 0, 0)` and `(0, 0, cos t, sin t)`. -/
def hopfField : TangentField greatLink :=
  TangentField.ofComponents (sphereField 0) (smoothOn_sphereField 0)
    (fun _ hx => ⟨0, by simp [sphereField, frameField, hx]⟩)
    (fun i t => by
      rw [sum_sphereField 0 (norm_toQuaternion_link greatLink i t)]
      fin_cases i
      · exact ⟨1, (greatCircle_zero_mul_imUnit t).trans (one_smul _ _).symm⟩
      · exact ⟨-1, greatCircle_one_mul_imUnit t⟩)

/-- The components of the field `e₁` are `(1, 0, 0)` on the sphere and zero off it. -/
theorem hopfField_toFun : hopfField.toFun = sphereField 0 := by
  funext a q
  by_cases hq : ‖q‖ = 1
  · exact TangentField.toFun_ofComponents _ _ _ _ a hq
  · rw [TangentField.eq_zero _ a q hq, sphereField_eq_zero 0 a hq]

/-- The value of the field `e₁` at a unit quaternion `x` is `x i`. -/
theorem hopfField_vector {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : hopfField.vector x = x * imUnit 0 := by
  rw [TangentField.vector, hopfField_toFun]
  exact sum_sphereField 0 hx

/-- A field with the components `(1, 0, 0)` on the sphere is tangent to the Hopf link of the two
great circles, although it runs against the direction of the second circle; its value at a unit
quaternion `x` is `x i`, both through the components and as a tangent vector of the sphere. -/
theorem exists_toFun_eq_sphereField_zero :
    ∃ J : TangentField greatLink, J.toFun = sphereField 0 ∧
      (∀ x : ℍ[ℝ], ‖x‖ = 1 → J.vector x = x * imUnit 0) ∧
      ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, toQuaternion
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
          (J.toSection p)) = toQuaternion p * imUnit 0 :=
  ⟨hopfField, hopfField_toFun, fun _ hx => hopfField_vector hx, fun p =>
    (hopfField.vector_toQuaternion p).symm.trans (hopfField_vector
      ((norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 p.2)))⟩

/-- On the first great circle the field `e₁` is the velocity of the circle. -/
theorem hopfField_vector_greatCircle_zero (t : ℝ) :
    hopfField.vector (toQuaternion (greatCircle 0 t)) =
      toQuaternion (deriv (greatCircle 0) t) := by
  rw [hopfField_vector ((norm_toQuaternion _).trans
    (mem_sphere_zero_iff_norm.1 (greatCircle_mem_sphere 0 t))), greatCircle_zero_mul_imUnit]

/-- On the second great circle the field `e₁` is minus the velocity of the circle. -/
theorem hopfField_vector_greatCircle_one (t : ℝ) :
    hopfField.vector (toQuaternion (greatCircle 1 t)) =
      (-1 : ℝ) • toQuaternion (deriv (greatCircle 1) t) := by
  rw [hopfField_vector ((norm_toQuaternion _).trans
    (mem_sphere_zero_iff_norm.1 (greatCircle_mem_sphere 1 t))), greatCircle_one_mul_imUnit]

/-- What fails: the left-invariant field `e₂`, whose value at `x` is `x j`, has no zeros but is
not tangent to the Hopf link: at the point `1` of the first great circle its value is `j`, and
the velocity of the circle there is `i`. -/
theorem not_exists_toFun_eq_sphereField_one :
    ¬ ∃ J : TangentField greatLink, J.toFun = sphereField 1 := by
  rintro ⟨J, h⟩
  obtain ⟨c, hc⟩ := J.exists_vector_eq 0 0
  rw [TangentField.vector, h, sum_sphereField 1 (norm_toQuaternion_link greatLink 0 0)] at hc
  have h1 : toQuaternion (greatLink 0 0) = 1 := by
    rw [greatLink_apply, greatCircle_zero]
    ext <;> simp [toQuaternion]
  have h3 : deriv (fun u => (greatLink 0 u : EuclideanSpace ℝ (Fin 4))) 0 =
      !₂[-Real.sin 0, Real.cos 0, 0, 0] := (hasDerivAt_greatCircle_zero 0).deriv
  rw [h1, one_mul, h3] at hc
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) hc
  have e1 : (imUnit 1).imJ = 1 := rfl
  simp only [e1, Quaternion.imJ_smul] at h2
  simp [toQuaternion] at h2

end

end TangentFieldSanity

end SingularInstanton
