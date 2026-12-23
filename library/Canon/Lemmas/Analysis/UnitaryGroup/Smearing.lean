import Canon.Lemmas.Analysis.UnitaryGroup.Calculus

/-!
# Smearing along a unitary group and Weyl relations

Operators given by Bochner integrals along a group agree with the functional calculus, and
operators that commute with a group up to a phase shift the argument of the calculus.

## Main results

* `UnitaryGroup.integral_smul_eq_calculus`: `∫ g(t) U(t) dt = f(A)` for `f = ∫ g(t) exp (i t ·)`.
* `UnitaryGroup.weyl_calculus`: covariance under a Weyl relation.
* `UnitaryGroup.calculus_mem_unitary`: functions of modulus one give unitary operators.
-/

open scoped InnerProductSpace BoundedContinuousFunction Topology
open MeasureTheory Filter

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

namespace UnitaryGroup

/-- A Bochner integral along the group is the calculus of the inverse Fourier integral of its
weight. -/
theorem integral_smul_eq_calculus (hU : UnitaryGroup U) {g : ℝ → ℂ} (hg : Integrable g)
    {f : ℝ →ᵇ ℂ} (hf : ∀ x, f x = ∫ t, g t * Complex.exp ((t * x : ℝ) * Complex.I)) (v : H) :
    ∫ t, g t • U t v = hU.calculus f v := by
  let L : H →ₗ[ℂ] H :=
    { toFun := fun w => ∫ t, g t • U t w
      map_add' := fun u w => by
        simp only [_root_.map_add, smul_add]
        exact integral_add (hU.integrable_smul hg u) (hU.integrable_smul hg w)
      map_smul' := fun a w => by
        simp only [map_smul, RingHom.id_apply, smul_comm _ a, integral_smul] }
  let T : H →L[ℂ] H := L.mkContinuous (∫ t, ‖g t‖) (hU.norm_integral_smul_le g)
  suffices h : T = hU.calculus f from DFunLike.congr_fun h v
  refine hU.eq_calculus_of_inner fun w => ?_
  have hT : T w = ∫ t, g t • U t w := rfl
  rw [hT, ← integral_inner (hU.integrable_smul hg w) w]
  simp only [inner_smul_right, ← hU.integral_char, hf, TrigPoly.char_apply, ← integral_const_mul]
  refine integral_integral_swap ((hg.norm.mul_prod
    (integrable_const (μ := hU.spectralMeasure w) (1 : ℝ))).mono' ?_ (.of_forall fun z => ?_))
  · exact (hg.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (by fun_prop)
  · simp only [Function.uncurry_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]

/-- If `W U(t) = exp (i c t) U(t) W`, then `W f(A) = f(A + c) W`. -/
theorem weyl_calculus (hU : UnitaryGroup U) (c : ℝ) (W : H →L[ℂ] H)
    (hW : ∀ t v, W (U t v) = Complex.exp ((c * t : ℝ) * Complex.I) • U t (W v))
    (f : ℝ →ᵇ ℂ) (v : H) :
    W (hU.calculus f v) =
      hU.calculus (f.compContinuous ⟨fun x => x + c, by fun_prop⟩) (W v) := by
  rw [hU.intertwine_calculus (hU.affine 1 c) W (fun t w => by simpa using hW t w) f v,
    hU.calculus_affine]
  congr 2
  ext x
  simp

/-- An operator commuting with the group commutes with its calculus. -/
theorem commute_calculus (hU : UnitaryGroup U) {W : H →L[ℂ] H} (hW : ∀ t, Commute W (U t))
    (f : ℝ →ᵇ ℂ) : Commute W (hU.calculus f) :=
  ContinuousLinearMap.ext fun v =>
    hU.intertwine_calculus hU W (fun t w => DFunLike.congr_fun (hW t).eq w) f v

/-- The calculi of commuting groups commute. -/
theorem commute_calculus_calculus {V : ℝ → H →L[ℂ] H} (hU : UnitaryGroup U)
    (hV : UnitaryGroup V) (h : ∀ s t, Commute (U s) (V t)) (f g : ℝ →ᵇ ℂ) :
    Commute (hU.calculus f) (hV.calculus g) :=
  hV.commute_calculus (fun t => (hU.commute_calculus (fun s => (h s t).symm) f).symm) g

/-- A function of modulus one gives a unitary operator. -/
theorem calculus_mem_unitary (hU : UnitaryGroup U) {f : ℝ →ᵇ ℂ} (hf : ∀ x, ‖f x‖ = 1) :
    hU.calculus f ∈ unitary (H →L[ℂ] H) := by
  have h1 : star f * f = 1 := by
    ext x
    rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.star_apply, RCLike.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hf]
    simp
  refine Unitary.map_mem hU.calculus (Unitary.mem_iff.2 ⟨h1, ?_⟩)
  rw [mul_comm, h1]

end UnitaryGroup
