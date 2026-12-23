/-
A Hopf field of the 3-sphere on the exterior of a great circle.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.Exterior
import Canon.Lemmas.Manifold.QuaternionFrameSmooth

/-!
# A Hopf field on the exterior of a great circle

The field `x ↦ x j` of the 3-sphere is tangent to the fibres of a Hopf fibration.  It is nowhere
tangent to the curves parallel to the great circle `z₂ = 0` in its tube.  On the exterior of the
tube, read in the solid torus, it is nowhere opposite to a field which on the boundary is the
direction of these curves, and which is nowhere opposite to the backward field.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.hopfField`: the field `x ↦ x j`.
* `ComplementaryLemmas.HopfExterior.linearIndependent_hopfField`: it is transverse to the parallels.
* `ComplementaryLemmas.HopfExterior.middleField`: the field between the two.
* `ComplementaryLemmas.HopfExterior.mfderiv_middleField_of_norm_eq_one`: its values on the boundary.
* `ComplementaryLemmas.HopfExterior.not_sameRay_neg_hopfField`,
  `ComplementaryLemmas.HopfExterior.not_sameRay_neg_middleField`: the fields are nowhere opposite.
-/

open Set Metric Topology Manifold.FlatTorus Function Knot.SphereTube
open ThreeSphere (S3 E3)
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The field `x ↦ x j` of the 3-sphere, tangent to the fibres of a Hopf fibration. -/
def hopfField (x : S3) : TangentSpace (𝓡 3) x :=
  Manifold.quatFrame x (EuclideanSpace.single 1 1)

/-- The Hopf field is smooth. -/
theorem contMDiff_hopfField :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, hopfField x⟩ : TangentBundle (𝓡 3) S3) :=
  Manifold.contMDiff_quatFrame _

/-- The Hopf field has no zeros. -/
theorem hopfField_ne_zero (x : S3) : hopfField x ≠ 0 := fun h => by
  have h1 := congrArg (fun v : E3 => v 1) ((Manifold.quatFrame x).map_eq_zero_iff.1 h)
  simp at h1

/-- The first coefficient of a field `A T₁ + C T₂` in the quaternion frame. -/
theorem torusCoeff_apply_zero (A C : ℝ → ℝ) (x : S3) :
    torusCoeff A (fun _ => 0) C x 0 =
      A (sndSq x) * (1 - sndSq x) - C (sndSq x) * sndSq x := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four x
  have h1 : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
      1 - sndSq x := by
    unfold sndSq
    linarith
  simp only [torusCoeff, fstRotCoeff, sndRotCoeff, zero_smul, add_zero, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  show A (sndSq x) * ((x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
    C (sndSq x) * -sndSq x = _
  rw [h1]
  ring

/-- The derivative of the tube along the circle is the field `T₁`. -/
theorem mfderiv_tube_one_zero (p : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) p ((1, 0) : ℝ × ℂ) =
      torusField (fun _ => 1) (fun _ => 0) (fun _ => 0) (tube 0 0 p) := by
  rw [torusField_tube]
  simp

/-- The Hopf field is nowhere tangent to the parallels of the great circle. -/
theorem linearIndependent_hopfField (p : ℝ × ℂ) :
    LinearIndependent ℝ ![(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) p
      ((1, 0) : ℝ × ℂ) : E3), hopfField (tube 0 0 p)] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  rw [mfderiv_tube_one_zero] at h
  have h1 : a • torusCoeff (fun _ => 1) (fun _ => 0) (fun _ => 0) (tube 0 0 p : S3) +
      b • EuclideanSpace.single 1 1 = 0 := by
    refine (Manifold.quatFrame (tube 0 0 p : S3)).map_eq_zero_iff.1 ?_
    rw [map_add, map_smul, map_smul]
    exact h
  have h2 := congrArg (fun v : E3 => v 0) h1
  have h3 : 0 < 1 - sndSq (tube 0 0 p : S3) := by
    rw [sndSq_tube, sub_pos, div_lt_one (by positivity)]
    linarith
  simp only [PiLp.add_apply, PiLp.smul_apply, torusCoeff_apply_zero] at h2
  have ha : a = 0 := by
    have h4 : a * (1 - sndSq (tube 0 0 p : S3)) = 0 := by simpa using h2
    exact (mul_eq_zero.1 h4).resolve_right h3.ne'
  subst ha
  have h5 := congrArg (fun v : E3 => v 1) h1
  exact ⟨rfl, by simpa using h5⟩

/-- The field of the solid torus between the Hopf field and the backward field. -/
def middleField : (x : SolidTorus) → TangentSpace solidModel x :=
  solidField (fun y => (1 - 2 * sndSq (exteriorMap y)) / 2 / (2 * Real.pi))
    fun y => (((3 - 2 * sndSq (exteriorMap y)) / 2 : ℝ) : ℂ) * Complex.I * y.2

/-- The field between the two is continuous. -/
theorem continuous_middleField :
    Continuous fun x => (⟨x, middleField x⟩ : TangentBundle solidModel SolidTorus) := by
  have h : Continuous fun y : SolidTorus => sndSq (exteriorMap y) :=
    continuous_sndSq.comp (continuous_subtype_val.comp contMDiff_exteriorMap.continuous)
  refine continuous_solidField (by fun_prop) ?_
  exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).mul
    (continuous_subtype_val.comp continuous_snd)

/-- The image in the 3-sphere of the field between the two. -/
theorem mfderiv_middleField (x : SolidTorus) :
    mfderiv solidModel (𝓡 3) exteriorMap x (middleField x) =
      torusField (fun q => (3 - 2 * q) / 2) (fun _ => 0) (fun q => (1 - 2 * q) / 2)
        (exteriorMap x) :=
  mfderiv_exteriorMap_solidField (fun q => (3 - 2 * q) / 2) (fun q => (1 - 2 * q) / 2) x

/-- On the boundary the field between the two is the direction of the parallels of the great
circle. -/
theorem mfderiv_middleField_of_norm_eq_one (x : SolidTorus) (t : ℝ) (w : ℂ) (hw : ‖w‖ = 1)
    (hx : exteriorMap x = tube 0 0 (t, w)) :
    (mfderiv solidModel (𝓡 3) exteriorMap x (middleField x) : E3) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (t, w) ((1, 0) : ℝ × ℂ) := by
  rw [mfderiv_middleField, mfderiv_tube_one_zero, ← hx]
  have hs : sndSq (exteriorMap x : S3) = 1 / 2 := by
    rw [hx, sndSq_tube]
    norm_num [hw]
  unfold torusField torusCoeff
  rw [hs]
  norm_num

/-- The first coefficient of the field between the two is positive. -/
theorem middleCoeff_pos (x : S3) :
    0 < torusCoeff (fun q => (3 - 2 * q) / 2) (fun _ => 0) (fun q => (1 - 2 * q) / 2) x 0 := by
  rw [torusCoeff_apply_zero]
  nlinarith [sq_nonneg (4 * sndSq x - 3)]

/-- The field between the two is nowhere opposite to the Hopf field. -/
theorem not_sameRay_neg_hopfField (x : SolidTorus) :
    ¬ SameRay ℝ (mfderiv solidModel (𝓡 3) exteriorMap x (middleField x))
      (-hopfField (exteriorMap x)) := by
  rw [mfderiv_middleField]
  have h0 := middleCoeff_pos (exteriorMap x)
  set c := torusCoeff (fun q => (3 - 2 * q) / 2) (fun _ => 0) (fun q => (1 - 2 * q) / 2)
    (exteriorMap x : S3)
  have h1 : -hopfField (exteriorMap x) =
      Manifold.quatFrame (exteriorMap x) (-EuclideanSpace.single 1 1) := (map_neg _ _).symm
  rw [h1]
  intro h
  have h2 : SameRay ℝ c (-EuclideanSpace.single 1 1) :=
    ((Manifold.quatFrame (exteriorMap x)).injective.sameRay_map_iff
      (F := EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (exteriorMap x))).1 h
  rcases h2 with h2 | h2 | ⟨r, r', hr, -, h2⟩
  · rw [h2] at h0
    exact lt_irrefl _ h0
  · have h3 := congrArg (fun v : E3 => v 1) h2
    simp at h3
  · have h3 := congrArg (fun v : E3 => v 0) h2
    have h4 : r * c 0 = 0 := by simpa using h3
    exact (mul_pos hr h0).ne' h4

/-- The backward field is nowhere opposite to the field between the two. -/
theorem not_sameRay_neg_middleField (x : SolidTorus) :
    ¬ SameRay ℝ (backwardField x) (-middleField x) := by
  have hs : 1 / 2 ≤ sndSq (exteriorMap x : S3) :=
    (mem_exterior_tube_iff 0 _).1 (range_exteriorMap ▸ mem_range_self x)
  rintro (h | h | ⟨r, r', hr, hr', h⟩)
  · exact isRelativeVectorField_backwardField.2.1 x h
  · refine not_sameRay_neg_hopfField x (Or.inl ?_)
    rw [neg_eq_zero.1 h, map_zero]
  · have h1 : r * (-1 * 1) =
        r' * -((1 - 2 * sndSq (exteriorMap x : S3)) / 2 / (2 * Real.pi) * 1) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (congrArg Prod.fst h)
    have h2 : (1 - 2 * sndSq (exteriorMap x : S3)) / 2 / (2 * Real.pi) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    nlinarith [mul_nonneg hr'.le (neg_nonneg.2 h2)]

end ComplementaryLemmas.HopfExterior
