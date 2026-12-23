/-
The trace of the cube of the Maurer–Cartan form of a map to the unit quaternions.
-/
import Canon.Lemmas.Bordism.P1.CubeForm
import Canon.Lemmas.Bordism.P1.MatrixHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TwistQuaternion

/-!
# The cube of the Maurer–Cartan form of a map to the unit quaternions

A unit quaternion acts on `ℂ³ = ℂ ⊕ ℂ²` through `SU(2)` and on `ℝ³` by conjugation.  For a map to
the unit quaternions the trace of the cube of `g⁻¹ dg` in the first action is a quarter of that in
the second one.

## Main results

* `BordismB.cubeForm_quaternion`: the comparison.
-/

open Set Filter Module Manifold FurtherProofs.KuperbergFramed Manifold3.KKT
open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace

noncomputable section

namespace BordismB

open TranslationFilling

/-- The action of a quaternion on `ℂ³ = ℂ ⊕ ℂ²` which is zero on the first factor. -/
def quaternionEnd : ℍ[ℝ] →L[ℝ] ComplexEnd 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => matrixEnd 3 (Gauge.firstRowBlock 0 (Quaternion.toMatrix q))
      map_add' := fun p q => by
        rw [← map_add, map_add]
        congr 1
        ext i j
        induction i using Fin.cases <;> induction j using Fin.cases <;> simp
      map_smul' := fun r q => by
        rw [RingHom.id_apply, ← map_smul, map_smul]
        congr 1
        ext i j
        induction i using Fin.cases <;> induction j using Fin.cases <;> simp }

/-- The value of the action. -/
theorem quaternionEnd_apply (q : ℍ[ℝ]) :
    quaternionEnd q = matrixEnd 3 (Gauge.firstRowBlock 0 (Quaternion.toMatrix q)) := rfl

/-- The action is multiplicative. -/
theorem quaternionEnd_mul (p q : ℍ[ℝ]) :
    quaternionEnd (p * q) = quaternionEnd p * quaternionEnd q := by
  rw [quaternionEnd_apply, quaternionEnd_apply, quaternionEnd_apply, ← matrixEnd_mul,
    Gauge.firstRowBlock_mul, Matrix.zero_vecMul, ← map_mul]

/-- The trace of the action. -/
theorem reTrace_quaternionEnd (q : ℍ[ℝ]) : reTrace 3 (quaternionEnd q) = 2 * q.re := by
  rw [quaternionEnd_apply, reTrace_matrixEnd, Matrix.trace, Fin.sum_univ_succ]
  have h := congrArg Complex.re (Quaternion.trace_toMatrix q)
  rw [Complex.ofReal_re] at h
  rw [← h, Matrix.trace]
  simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The chain rule for a function of a map. -/
theorem mvfderiv_comp_of_hasFDerivAt {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {q : M → F} {x : M}
    (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) q x) {f : F → G} {L : F →L[ℝ] G}
    (hf : HasFDerivAt f L (q x)) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => f (q y)) x v = L (mvfderiv (𝓡 3) q x v) :=
  DFunLike.congr_fun ((hf.hasMFDerivAt.comp x hq.hasMFDerivAt).mfderiv) v

/-- The form `q⁻¹ dq` of a map to the unit quaternions. -/
def quaternionForm (q : M → ℍ[ℝ]) (x : M) (v : TangentSpace (𝓡 3) x) : ℍ[ℝ] :=
  star (q x) * mvfderiv (𝓡 3) q x v

/-- The values of the form are imaginary. -/
theorem re_quaternionForm {q : M → ℍ[ℝ]} {x : M} (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x)
    (hn : ∀ y, ‖q y‖ = 1) (v : TangentSpace (𝓡 3) x) : (quaternionForm q x v).re = 0 := by
  have h1 := mvfderiv_comp_of_hasFDerivAt hq (hasStrictFDerivAt_norm_sq (q x)).hasFDerivAt v
  have h2 : mvfderiv (𝓡 3) (fun y => ‖q y‖ ^ 2) x v = 0 := by
    simp only [hn]
    exact DFunLike.congr_fun (mfderiv_const (c := (1 : ℝ) ^ 2)) v
  rw [h2] at h1
  have h3 : ⟪q x, mvfderiv (𝓡 3) q x v⟫ = 0 := by
    simpa using h1.symm
  rw [Quaternion.inner_def] at h3
  have h4 : ∀ a b : ℍ[ℝ], (star a * b).re = (a * star b).re := fun a b => by simp
  exact (h4 _ _).trans h3

/-- The derivative of a map to the unit quaternions in terms of the form. -/
theorem mul_quaternionForm {q : M → ℍ[ℝ]} {x : M} (hn : ‖q x‖ = 1) (v : TangentSpace (𝓡 3) x) :
    q x * quaternionForm q x v = mvfderiv (𝓡 3) q x v := by
  rw [quaternionForm, ← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn]
  simp

/-- The action of a unit quaternion on `ℂ³ = ℂ ⊕ ℂ²`. -/
def unitEnd (q : ℍ[ℝ]) : ComplexEnd 3 :=
  matrixEnd 3 (Gauge.firstRowBlock (Pi.single 0 1) (Quaternion.toMatrix q))

/-- The two actions differ by a constant. -/
theorem unitEnd_eq_add (q : ℍ[ℝ]) : unitEnd q = unitEnd 0 + quaternionEnd q := by
  rw [unitEnd, unitEnd, quaternionEnd_apply, ← map_add]
  congr 1
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp

/-- The action on a product. -/
theorem unitEnd_mul (p q : ℍ[ℝ]) : unitEnd (p * q) = unitEnd p * unitEnd q := by
  rw [unitEnd, unitEnd, unitEnd, ← matrixEnd_mul, Gauge.firstRowBlock_single_mul, ← map_mul]

/-- The action on the values of the other one. -/
theorem unitEnd_mul_quaternionEnd (p q : ℍ[ℝ]) :
    unitEnd p * quaternionEnd q = quaternionEnd (p * q) := by
  rw [unitEnd, quaternionEnd_apply, quaternionEnd_apply, ← matrixEnd_mul,
    Gauge.firstRowBlock_single_mul, ← map_mul]

/-- One acts as the identity. -/
theorem unitEnd_one : unitEnd 1 = 1 := by
  have h := P1Lift.coe_quaternionBlock_one
  rw [P1Lift.coe_quaternionBlock] at h
  refine ContinuousLinearMap.ext fun c => ?_
  refine (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A.mulVec c) h).trans ?_
  exact Matrix.one_mulVec c

/-- The Maurer–Cartan form of the action on `ℂ³`. -/
theorem leftForm_unitEnd {q : M → ℍ[ℝ]} {x : M} (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x)
    (hn : ∀ y, ‖q y‖ = 1) (v : TangentSpace (𝓡 3) x) :
    leftForm (fun y => unitEnd (q y)) x v = quaternionEnd (quaternionForm q x v) := by
  have h1 : HasFDerivAt unitEnd quaternionEnd (q x) := by
    rw [show unitEnd = fun p => unitEnd 0 + quaternionEnd p from funext unitEnd_eq_add]
    exact quaternionEnd.hasFDerivAt.const_add _
  have h2 : unitEnd (star (q x)) * unitEnd (q x) = 1 := by
    rw [← unitEnd_mul, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn, one_mul,
      Quaternion.coe_one, unitEnd_one]
  have h3 : unitEnd (q x) * unitEnd (star (q x)) = 1 := by
    rw [← unitEnd_mul, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn, one_mul,
      Quaternion.coe_one, unitEnd_one]
  refine (leftForm_apply _ x v).trans ?_
  rw [mvfderiv_comp_of_hasFDerivAt hq h1, Ring.inverse_unit (⟨_, _, h3, h2⟩ : (ComplexEnd 3)ˣ)]
  exact unitEnd_mul_quaternionEnd _ _

/-- The conjugation of quaternions as a continuous linear map. -/
private def starMap : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := Quaternion.star_smul }

/-- The rotation of a vector by a quaternion. -/
theorem rotor_apply_eq_vec (p : ℍ[ℝ]) (u : VecThree) :
    rotor p u = vec (p * imag u * star p) := by
  rw [← imag_rotor, vec_imag]

/-- The rotation depends smoothly on the quaternion. -/
theorem contDiff_rotor : ContDiff ℝ ∞ rotor := contDiff_clm_apply_iff.2 fun u => by
  simp only [rotor_apply_eq_vec]
  exact vec.contDiff.comp ((contDiff_id.mul contDiff_const).mul starMap.contDiff)

/-- The derivative of the rotation of a vector by a quaternion. -/
theorem fderiv_rotor_apply (p r : ℍ[ℝ]) (u : VecThree) :
    fderiv ℝ rotor p r u = vec (r * imag u * star p + p * imag u * star r) := by
  have h1 := (contDiff_rotor.differentiable (by simp) p).hasFDerivAt.clm_apply
    (hasFDerivAt_const u p)
  simp only [rotor_apply_eq_vec] at h1
  have h2 := h1.unique (vec.hasFDerivAt.comp p (((hasFDerivAt_id p).mul_const' (imag u)).mul'
    starMap.hasFDerivAt))
  have h3 := DFunLike.congr_fun h2 r
  simpa [add_comm, starMap] using h3

/-- The Maurer–Cartan form of the conjugation. -/
theorem maurerCartan_rotor {q : M → ℍ[ℝ]} {x : M} (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x)
    (hn : ∀ y, ‖q y‖ = 1) (v : TangentSpace (𝓡 3) x) :
    maurerCartan (fun y => rotor (q y)) x v = crossMap ((2 : ℝ) • vec (quaternionForm q x v)) := by
  have hd := (contDiff_rotor.differentiable (by simp) (q x)).hasFDerivAt
  have hu : rotor (q x) * rotor (star (q x)) = 1 ∧ rotor (star (q x)) * rotor (q x) = 1 := by
    rw [← rotor_mul, ← rotor_mul, Quaternion.self_mul_star, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, hn, one_mul, Quaternion.coe_one, rotor_one]
    exact ⟨rfl, rfl⟩
  have hc : ∀ (a ξ : ℍ[ℝ]) (u : VecThree), ξ.re = 0 →
      vec (a * ξ * imag u * star a + a * imag u * star (a * ξ)) =
        rotor a (cross ((2 : ℝ) • vec ξ) u) := fun a ξ u hξ => by
    have h1 : imag (cross ((2 : ℝ) • vec ξ) u) = ξ * imag u + imag u * star ξ := by
      ext <;> simp [cross, vec_apply, hξ] <;> ring
    rw [rotor_apply_eq_vec, h1, star_mul]
    congr 1
    noncomm_ring
  refine (maurerCartan_apply _ x v).trans ?_
  rw [mvfderiv_comp_of_hasFDerivAt hq hd, Ring.inverse_unit (⟨_, _, hu.1, hu.2⟩ : EndThreeˣ)]
  have h2 : fderiv ℝ rotor (q x) (mvfderiv (𝓡 3) q x v) =
      rotor (q x) * crossMap ((2 : ℝ) • vec (quaternionForm q x v)) :=
    ContinuousLinearMap.ext fun u => by
      rw [fderiv_rotor_apply, ← mul_quaternionForm (hn x), hc _ _ _ (re_quaternionForm hq hn v)]
      rfl
  rw [h2, ← mul_assoc]
  exact (congrArg (· * _) hu.2).trans (one_mul _)

/-- **The two traces of the cube.** -/
theorem cubeForm_quaternion {q : M → ℍ[ℝ]} {x : M} (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x)
    (hn : ∀ y, ‖q y‖ = 1) :
    cubeForm (fun y => unitEnd (q y)) x = (1 / 4 : ℝ) • cubeTraceForm (fun y => rotor (q y)) x := by
  have h1 : ∀ a b c : ℍ[ℝ], a.re = 0 → b.re = 0 → c.re = 0 →
      reTrace 3 (quaternionEnd a * quaternionEnd b * quaternionEnd c) =
        1 / 4 * traceThree (crossMap ((2 : ℝ) • vec a) * crossMap ((2 : ℝ) • vec b) *
          crossMap ((2 : ℝ) • vec c)) := fun a b c ha hb hc => by
    rw [← quaternionEnd_mul, ← quaternionEnd_mul, reTrace_quaternionEnd, traceThree_crossMap]
    simp [inner_three, cross, vec_apply, ha, hb, hc]
    ring
  refine ContinuousAlternatingMap.ext fun v => (cubeForm_apply _ x v).trans ?_
  refine Eq.trans ?_ (congrArg ((1 / 4 : ℝ) * ·) (cubeTraceForm_apply _ x v)).symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [leftForm_unitEnd hq hn, leftForm_unitEnd hq hn, leftForm_unitEnd hq hn,
    maurerCartan_rotor hq hn, maurerCartan_rotor hq hn, maurerCartan_rotor hq hn,
    h1 _ _ _ (re_quaternionForm hq hn _) (re_quaternionForm hq hn _) (re_quaternionForm hq hn _)]
  ring

end BordismB
