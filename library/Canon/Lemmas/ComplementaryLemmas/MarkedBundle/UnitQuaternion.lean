import Canon.Lemmas.InstantonFloer.KleinSection
import Canon.Lemmas.Links2.Rotation.UnitQuaternion
import Mathlib.Analysis.Quaternion

/-!
# Unit quaternions and gauge transformations

The rotations act on the unit quaternions, so that a map to the unit quaternions is a gauge
transformation of determinant `1` of a trivial bundle.  The direction of a vector of four-space is
one that has no limit at the origin: with it an instanton is glued in there.
-/

open Filter Metric Published2.Rotation Topology
open scoped Quaternion

noncomputable section

namespace ComplementaryLemmas.AddedInstanton

/-- A unit quaternion times its conjugate is `1`. -/
private theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The rotation of a unit quaternion depends continuously on it. -/
theorem continuous_ofUnitQuaternion : Continuous ofUnitQuaternion := by
  refine Continuous.subtype_mk (continuous_matrix fun r c => ?_) _
  have h : Continuous fun p : sphere (0 : ℍ[ℝ]) 1 =>
      (p : ℍ[ℝ]) * imaginary (Pi.single c 1) * star (p : ℍ[ℝ]) := by fun_prop
  fin_cases r
  exacts [Quaternion.continuous_imI.comp h, Quaternion.continuous_imJ.comp h,
    Quaternion.continuous_imK.comp h]

/-- The rotation of a unit quaternion `k` turns the imaginary part of `p` as conjugation with `k`
does. -/
theorem coe_re_add_imaginary (k p : sphere (0 : ℍ[ℝ]) 1) :
    ((p : ℍ[ℝ]).re : ℍ[ℝ]) + imaginary ((ofUnitQuaternion k).1.mulVec (coordinates p)) =
      (k * p * k⁻¹ : sphere (0 : ℍ[ℝ]) 1) := by
  have hk : ((k⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = star (k : ℍ[ℝ]) :=
    inv_eq_of_mul_eq_one_right (mul_star_sphere k)
  have hp : (p : ℍ[ℝ]) = ((p : ℍ[ℝ]).re : ℍ[ℝ]) + imaginary (coordinates p) := by
    ext <;> simp [coordinates]
  have hr : (k : ℍ[ℝ]) * ((p : ℍ[ℝ]).re : ℍ[ℝ]) * star (k : ℍ[ℝ]) = ((p : ℍ[ℝ]).re : ℍ[ℝ]) := by
    rw [← Quaternion.coe_commutes, mul_assoc, mul_star_sphere, mul_one]
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, hk]
  nth_rw 3 [hp]
  rw [mul_add, add_mul, hr, ← imaginary_conjMatrix_mulVec]
  rfl

/-- A rotation acts on the unit quaternions: it turns their imaginary parts. -/
def adjoint (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : sphere (0 : ℍ[ℝ]) 1) :
    sphere (0 : ℍ[ℝ]) 1 :=
  ⟨((p : ℍ[ℝ]).re : ℍ[ℝ]) + imaginary (g.1.mulVec (coordinates p)), by
    obtain ⟨k, rfl⟩ := ofUnitQuaternion_surjective g
    rw [coe_re_add_imaginary]
    exact (k * p * k⁻¹).2⟩

/-- The rotation of the turned quaternion is conjugate to the old one. -/
theorem ofUnitQuaternion_adjoint (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p : sphere (0 : ℍ[ℝ]) 1) :
    ofUnitQuaternion (adjoint g p) = g * ofUnitQuaternion p * g⁻¹ := by
  obtain ⟨k, rfl⟩ := ofUnitQuaternion_surjective g
  rw [← map_mul, ← map_inv, ← map_mul]
  exact congrArg _ (Subtype.ext (coe_re_add_imaginary k p))

/-- The action is continuous. -/
theorem continuous_adjoint : Continuous fun q : Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
    sphere (0 : ℍ[ℝ]) 1 => adjoint q.1 q.2 := by
  have hq : Continuous fun q : Matrix.specialOrthogonalGroup (Fin 3) ℝ × sphere (0 : ℍ[ℝ]) 1 =>
      (q.2 : ℍ[ℝ]) := continuous_subtype_val.comp continuous_snd
  have hx : Continuous fun q : Matrix.specialOrthogonalGroup (Fin 3) ℝ × sphere (0 : ℍ[ℝ]) 1 =>
      q.1.1.mulVec (coordinates q.2) := by
    refine (continuous_subtype_val.comp continuous_fst).matrix_mulVec (continuous_pi fun j => ?_)
    fin_cases j
    exacts [Quaternion.continuous_imI.comp hq, Quaternion.continuous_imJ.comp hq,
      Quaternion.continuous_imK.comp hq]
  refine Continuous.subtype_mk ((Quaternion.continuous_coe.comp (Quaternion.continuous_re.comp
    hq)).add ?_) _
  exact InstantonFloer.continuous_imaginary ((continuous_apply 0).comp hx)
    ((continuous_apply 1).comp hx) ((continuous_apply 2).comp hx)

/-- The unit quaternion in the direction of a vector of four-space. -/
def direction (x : EuclideanSpace ℝ (Fin 4)) : sphere (0 : ℍ[ℝ]) 1 :=
  if h : x = 0 then 1 else ⟨‖x‖⁻¹ • Quaternion.linearIsometryEquivTuple.symm x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, LinearIsometryEquiv.norm_map, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- It depends continuously on the vector. -/
theorem continuousOn_direction : ContinuousOn direction {0}ᶜ := by
  refine Topology.IsEmbedding.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr (f := fun x =>
    ‖x‖⁻¹ • Quaternion.linearIsometryEquivTuple.symm x) ?_ fun x hx => ?_)
  · exact (continuousOn_id.norm.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul
      (Quaternion.linearIsometryEquivTuple.symm.continuous.continuousOn)
  · exact congrArg Subtype.val (dif_neg (show x ≠ 0 from hx))

/-- The norm of a positive multiple of a unit quaternion. -/
theorem norm_smul_unitQuaternion (p : sphere (0 : ℍ[ℝ]) 1) {r : ℝ} (hr : 0 < r) :
    ‖r • Quaternion.linearIsometryEquivTuple (p : ℍ[ℝ])‖ = r := by
  rw [norm_smul, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg hr.le]

/-- A positive multiple of a unit quaternion is not zero. -/
theorem smul_unitQuaternion_ne_zero (p : sphere (0 : ℍ[ℝ]) 1) {r : ℝ} (hr : 0 < r) :
    r • Quaternion.linearIsometryEquivTuple (p : ℍ[ℝ]) ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_smul_unitQuaternion p hr).trans_ne hr.ne')

/-- The direction of a positive multiple of a unit quaternion. -/
theorem direction_smul (p : sphere (0 : ℍ[ℝ]) 1) {r : ℝ} (hr : 0 < r) :
    direction (r • Quaternion.linearIsometryEquivTuple (p : ℍ[ℝ])) = p := by
  rw [direction, dif_neg (smul_unitQuaternion_ne_zero p hr)]
  refine Subtype.ext ?_
  change ‖r • Quaternion.linearIsometryEquivTuple (p : ℍ[ℝ])‖⁻¹ • _ = _
  rw [norm_smul_unitQuaternion p hr, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- The rotation of the direction has no continuous extension to the origin. -/
theorem exists_ne_ofUnitQuaternion_direction {c : EuclideanSpace ℝ (Fin 4) →
    Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hc : Continuous c) :
    ∃ x ≠ 0, c x ≠ ofUnitQuaternion (direction x) := by
  by_contra! h
  have key (p : sphere (0 : ℍ[ℝ]) 1) : c 0 = ofUnitQuaternion p := by
    have h1 : Continuous fun r : ℝ => c (r • Quaternion.linearIsometryEquivTuple (p : ℍ[ℝ])) :=
      hc.comp (continuous_id.smul continuous_const)
    have h2 := h1.tendsto 0
    rw [zero_smul] at h2
    refine tendsto_nhds_unique (h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [h _ (smul_unitQuaternion_ne_zero p hr), direction_smul p hr]
  have hI : (InstantonFloer.unitI : ℍ[ℝ]).re = 0 := rfl
  rcases ofUnitQuaternion_eq_iff.1 ((key 1).symm.trans (key InstantonFloer.unitI)) with h1 | h1 <;>
    simp [h1] at hI

end ComplementaryLemmas.AddedInstanton
