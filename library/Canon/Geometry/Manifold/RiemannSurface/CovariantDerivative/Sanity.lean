import Canon.Geometry.Manifold.RiemannSurface.CovariantDerivative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Trace

open scoped InnerProductSpace ComplexConjugate
open Complex

attribute [local instance] Complex.finrank_real_complex_fact

namespace CovariantDerivativeSanity

section Surface

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- `∂A` is complex-linear: it commutes with the rotation `i`. -/
theorem rightAngleRotation_comp_del (A : V →ₗ[ℝ] V) :
    (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ o.del A =
      o.del A ∘ₗ (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V) := by
  refine LinearMap.ext fun v => ?_
  simp only [Orientation.del, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, map_smul, map_sub, map_neg,
    Orientation.rightAngleRotation_rightAngleRotation]
  module

/-- `∂̄A` is conjugate-linear: it anticommutes with the rotation `i`. -/
theorem rightAngleRotation_comp_delBar (A : V →ₗ[ℝ] V) :
    (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ o.delBar A =
      -(o.delBar A ∘ₗ (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V)) := by
  refine LinearMap.ext fun v => ?_
  simp only [Orientation.delBar, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, map_smul,
    map_add, map_neg, Orientation.rightAngleRotation_rightAngleRotation]
  module

end Surface

/-- On `ℂ`: multiplication by `w` is complex-linear (`∂ = id`, `∂̄ = 0`), and conjugation is
conjugate-linear (`∂ = 0`, `∂̄ = id`). -/
theorem del_delBar_complex (w : ℂ) :
    Complex.orientation.del (LinearMap.mulLeft ℝ w) = LinearMap.mulLeft ℝ w ∧
    Complex.orientation.delBar (LinearMap.mulLeft ℝ w) = 0 ∧
    Complex.orientation.del conjAe.toLinearMap = 0 ∧
    Complex.orientation.delBar conjAe.toLinearMap = conjAe.toLinearMap := by
  refine ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_,
    LinearMap.ext fun v => ?_⟩
  all_goals simp only [Orientation.del, Orientation.delBar, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, Complex.rightAngleRotation, LinearMap.mulLeft_apply,
    AlgEquiv.toLinearMap_apply, conjAe_coe, map_mul, conj_I, Complex.real_smul]
  all_goals push_cast
  · linear_combination (-(2 : ℂ)⁻¹ * w * v) * I_sq
  · linear_combination ((2 : ℂ)⁻¹ * w * v) * I_sq
  · linear_combination ((2 : ℂ)⁻¹ * conj v) * I_sq
  · linear_combination (-(2 : ℂ)⁻¹ * conj v) * I_sq

/-- An example of the notation: for `f(z) = z̄`, `f_z = 0` and `f_z̄ = 1`. -/
theorem wirtinger_conj (z : ℂ) :
    wirtingerDeriv (fun z => conj z) z = 0 ∧ wirtingerDerivConj (fun z => conj z) z = 1 := by
  have hf : (fun z : ℂ => conj z) = ⇑conjCLE := funext fun _ => rfl
  simp only [wirtingerDeriv, wirtingerDerivConj]
  rw [hf]
  simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one,
    conj_I]
  constructor
  · linear_combination (2 : ℂ)⁻¹ * I_sq
  · linear_combination (-(2 : ℂ)⁻¹) * I_sq

/-- Cauchy–Riemann: for `f` complex-differentiable at `z` with derivative `f'`, `f_z = f'` and
`f_z̄ = 0`. -/
theorem wirtinger_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    wirtingerDeriv f z = f' ∧ wirtingerDerivConj f z = 0 := by
  have hd := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [wirtingerDeriv, wirtingerDerivConj, hd, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  constructor
  · linear_combination (-(2 : ℂ)⁻¹ * f') * I_sq
  · linear_combination ((2 : ℂ)⁻¹ * f') * I_sq

/-- `∂f = f_z dz` and `∂̄f = f_z̄ dz̄` are the Dolbeault operators of `df` on `ℂ`. -/
theorem del_delBar_eq_orientation (f : ℂ → ℂ) (z : ℂ) :
    Complex.del f z = Complex.orientation.del (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) ∧
    Complex.delBar f z = Complex.orientation.delBar (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) := by
  have hI : fderiv ℝ f z (I * I) = -fderiv ℝ f z 1 := by rw [I_mul_I, map_neg]
  constructor <;> refine basisOneI.ext fun i => ?_ <;> fin_cases i <;>
  simp only [Complex.del, Complex.delBar, wirtingerDeriv, wirtingerDerivConj, Orientation.del,
    Orientation.delBar, coe_basisOneI, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, Complex.rightAngleRotation, LinearMap.mulLeft_apply,
    AlgEquiv.toLinearMap_apply, conjAe_coe, map_one, conj_I, mul_one, ContinuousLinearMap.coe_coe,
    hI, Complex.real_smul] <;>
  push_cast <;>
  first
  | ring1
  | linear_combination (-(2 : ℂ)⁻¹ * fderiv ℝ f z I) * I_sq

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma trace_star (A : V →ₗ[ℝ] V) [FiniteDimensional ℝ V] :
    LinearMap.trace ℝ V (star A) = LinearMap.trace ℝ V A := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right, real_inner_comm]

private lemma trace_selfAdjointPart (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V (selfAdjointPart ℝ A : V →ₗ[ℝ] V) = LinearMap.trace ℝ V A := by
  rw [selfAdjointPart_apply_coe, map_smul, map_add, trace_star, smul_eq_mul, invOf_eq_inv]
  ring

/-- The trace-free symmetric part is symmetric. -/
theorem isSelfAdjoint_traceFreeSymmPart (A : V →ₗ[ℝ] V) :
    IsSelfAdjoint A.traceFreeSymmPart := by
  refine (selfAdjointPart ℝ A).2.sub (IsSelfAdjoint.smul (IsSelfAdjoint.all _) ?_)
  rw [← Module.End.one_eq_id]
  exact IsSelfAdjoint.one _

/-- The trace-free symmetric part has trace zero, in every dimension. -/
theorem trace_traceFreeSymmPart (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V A.traceFreeSymmPart = 0 := by
  rcases eq_or_ne (Module.finrank ℝ V) 0 with h | h
  · have : Subsingleton V := Module.finrank_zero_iff.mp h
    rw [show A.traceFreeSymmPart = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _, map_zero]
  · rw [LinearMap.traceFreeSymmPart, map_sub, map_smul, LinearMap.trace_id, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h), sub_self]

/-- The three components of the decomposition add up to `∇X`, in every dimension. -/
theorem rotationDilationShear_sum (A : V →ₗ[ℝ] V) :
    (A.rotationDilationShear.1 : V →ₗ[ℝ] V) + A.rotationDilationShear.2.1 • LinearMap.id +
      A.rotationDilationShear.2.2 = A := by
  simp only [LinearMap.rotationDilationShear, LinearMap.traceFreeSymmPart, trace_selfAdjointPart]
  conv_rhs => rw [← StarModule.selfAdjointPart_add_skewAdjointPart ℝ A]
  abel

end General

private lemma star_mulLeft (w : ℂ) :
    star (LinearMap.mulLeft ℝ w) = LinearMap.mulLeft ℝ (conj w) := by
  rw [LinearMap.star_eq_adjoint, eq_comm, LinearMap.eq_adjoint_iff]
  intro x y
  simp only [LinearMap.mulLeft_apply, Complex.inner, map_mul, conj_conj]
  ring_nf

private lemma star_conj : star conjAe.toLinearMap = (conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) := by
  rw [LinearMap.star_eq_adjoint, eq_comm, LinearMap.eq_adjoint_iff]
  intro x y
  simp only [AlgEquiv.toLinearMap_apply, conjAe_coe, Complex.inner, conj_conj]
  rw [← conj_re, map_mul]

private lemma trace_complex (A : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.trace ℝ ℂ A = ⟪(1 : ℂ), A 1⟫_ℝ + ⟪I, A I⟫_ℝ := by
  rw [LinearMap.trace_eq_sum_inner _ orthonormalBasisOneI, Fin.sum_univ_two]
  simp [coe_orthonormalBasisOneI]

/-- On `ℂ`, reflection in the real axis is pure shear: its trace-free symmetric part is itself. -/
theorem traceFreeSymmPart_conj :
    (conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ).traceFreeSymmPart = conjAe.toLinearMap := by
  have hs : (selfAdjointPart ℝ (conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      conjAe.toLinearMap := by
    rw [selfAdjointPart_apply_coe, star_conj, ← two_smul ℝ, smul_smul, invOf_mul_self, one_smul]
  rw [LinearMap.traceFreeSymmPart, hs, trace_complex]
  simp

/-- On `ℂ`, multiplication by `w` is rotation by `i Im w` plus dilation at rate `Re w`, with no
shear. -/
theorem rotationDilationShear_mulLeft (w : ℂ) :
    ((LinearMap.mulLeft ℝ w).rotationDilationShear.1 : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.mulLeft ℝ ((w.im : ℂ) * I) ∧
      (LinearMap.mulLeft ℝ w).rotationDilationShear.2.1 = w.re ∧
      (LinearMap.mulLeft ℝ w).rotationDilationShear.2.2 = 0 := by
  have htr : LinearMap.trace ℝ ℂ (LinearMap.mulLeft ℝ w) = 2 * w.re := by
    rw [trace_complex]; simp [Complex.inner]; ring
  have htrs : LinearMap.trace ℝ ℂ
      (selfAdjointPart ℝ (LinearMap.mulLeft ℝ w) : ℂ →ₗ[ℝ] ℂ) = 2 * w.re := by
    rw [selfAdjointPart_apply_coe, map_smul, map_add, star_mulLeft, htr, trace_complex]
    simp [Complex.inner, invOf_eq_inv]; ring
  refine ⟨LinearMap.ext fun v => ?_, ?_, LinearMap.ext fun v => ?_⟩
  · simp only [LinearMap.rotationDilationShear, skewAdjointPart_apply_coe, star_mulLeft,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply, invOf_eq_inv]
    apply Complex.ext <;> simp <;> ring
  · simp only [LinearMap.rotationDilationShear, htr, finrank_real_complex]
    push_cast; ring
  · simp only [LinearMap.rotationDilationShear]
    rw [LinearMap.traceFreeSymmPart, htrs, finrank_real_complex]
    simp only [selfAdjointPart_apply_coe, star_mulLeft, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.id_apply,
      LinearMap.zero_apply, invOf_eq_inv]
    apply Complex.ext <;> simp <;> ring

section ThreeDim

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 3)] (o : Orientation ℝ V (Fin 3))

/-- In the positively oriented frame `e`, the unit rotation about `e₂` (`e₀ ↦ e₁ ↦ -e₀`,
`e₂ ↦ 0`) has curl `2 e₂`. -/
theorem curl_rotation :
    o.curl ((innerₛₗ ℝ (o.finOrthonormalBasis three_pos Fact.out 0)).smulRight
          (o.finOrthonormalBasis three_pos Fact.out 1) -
        (innerₛₗ ℝ (o.finOrthonormalBasis three_pos Fact.out 1)).smulRight
          (o.finOrthonormalBasis three_pos Fact.out 0)) =
      (2 : ℝ) • o.finOrthonormalBasis three_pos Fact.out 2 := by
  simp [Orientation.curl, Fin.sum_univ_three, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
    inner_sub_left, OrthonormalBasis.inner_eq_ite]
  norm_num

/-- The curl sees only the antisymmetric part: `curl (∇ᵃX) = curl X`. -/
theorem curl_skewAdjointPart [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) :
    o.curl (skewAdjointPart ℝ A : V →ₗ[ℝ] V) = o.curl A := by
  simp only [Orientation.curl]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [skewAdjointPart_apply_coe, LinearMap.smul_apply, LinearMap.sub_apply,
    real_inner_smul_left, inner_sub_left, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_left,
    invOf_eq_inv]
  rw [real_inner_comm (A _) (_ : V), real_inner_comm (A (_ : V)) (_ : V)]
  ring

end ThreeDim

/-- `∂` of a complex-linear map is the map itself: on `ℂ`, `∂ id = id`, so `∂ id 1 = 1`. This
catches a `∂` that is not the projection `½ (A − i A i)` onto the complex-linear part (a wrong
factor gives a multiple of `1`; the sign-flipped `∂̄` gives `0`).
Catalogue: qt-def-dolbeault-operators. -/
theorem del_id_one : Complex.orientation.del LinearMap.id 1 = 1 := by
  simp only [Orientation.del, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    Complex.rightAngleRotation, mul_one, I_mul_I, sub_neg_eq_add, Complex.real_smul]
  norm_num

section Agreement

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Mathlib's `selfAdjointPart ℝ A` and `skewAdjointPart ℝ A` on `V →ₗ[ℝ] V` are the source's
symmetric and antisymmetric parts of `A = ∇X_x`:
`∇ˢ_Y X · Y' = ½ (∇_Y X · Y' + ∇_{Y'} X · Y)` and `∇ᵃ_Y X · Y' = ½ (∇_Y X · Y' − ∇_{Y'} X · Y)`.
Catalogue: qt-def-symmetric-and-antisymmetric-parts-of-the-covariant-derivativ. -/
theorem selfAdjointPart_skewAdjointPart_agreement (A : V →ₗ[ℝ] V) (Y Y' : V) :
    ⟪(selfAdjointPart ℝ A : V →ₗ[ℝ] V) Y, Y'⟫_ℝ = (2 : ℝ)⁻¹ * (⟪A Y, Y'⟫_ℝ + ⟪A Y', Y⟫_ℝ) ∧
      ⟪(skewAdjointPart ℝ A : V →ₗ[ℝ] V) Y, Y'⟫_ℝ =
        (2 : ℝ)⁻¹ * (⟪A Y, Y'⟫_ℝ - ⟪A Y', Y⟫_ℝ) := by
  simp only [selfAdjointPart_apply_coe, skewAdjointPart_apply_coe, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, real_inner_smul_left, inner_add_left,
    inner_sub_left, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_left, invOf_eq_inv]
  rw [real_inner_comm Y (A Y')]
  exact ⟨rfl, rfl⟩

end Agreement

/-- In an oriented plane `i A i = A* − (tr A) I`, where `i` is the rotation by a right
angle. -/
private lemma rightAngleRotation_comp_comp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)] [FiniteDimensional ℝ V]
    (o : Orientation ℝ V (Fin 2)) (A : V →ₗ[ℝ] V) :
    (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ A ∘ₗ
        (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V) =
      star A - LinearMap.trace ℝ V A • LinearMap.id := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [Fact.out (p := Module.finrank ℝ V = 2)]; norm_num)
  obtain ⟨x, hx⟩ := exists_norm_eq V zero_le_one
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hJx : ⟪o.rightAngleRotation x, x⟫_ℝ = 0 := o.inner_rightAngleRotation_self x
  have hxJ : ⟪x, o.rightAngleRotation x⟫_ℝ = 0 := by rw [real_inner_comm, hJx]
  have hJJ : ⟪o.rightAngleRotation x, o.rightAngleRotation x⟫_ℝ = 1 := by
    rw [o.inner_comp_rightAngleRotation, hxx]
  have hon : Orthonormal ℝ (o.basisRightAngleRotation x hx0) := by
    rw [o.coe_basisRightAngleRotation, orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        hxx, hJx, hxJ, hJJ, Fin.reduceEq, ↓reduceIte]
  have htr : LinearMap.trace ℝ V A =
      ⟪x, A x⟫_ℝ + ⟪o.rightAngleRotation x, A (o.rightAngleRotation x)⟫_ℝ := by
    rw [LinearMap.trace_eq_sum_inner A ((o.basisRightAngleRotation x hx0).toOrthonormalBasis hon),
      Fin.sum_univ_two, Module.Basis.coe_toOrthonormalBasis, o.coe_basisRightAngleRotation]
    rfl
  refine (o.basisRightAngleRotation x hx0).ext fun i => ?_
  refine InnerProductSpace.ext_inner_left_basis (o.basisRightAngleRotation x hx0) fun j => ?_
  simp only [o.coe_basisRightAngleRotation, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, real_inner_smul_right, LinearMap.star_eq_adjoint,
    LinearMap.adjoint_inner_right, o.inner_rightAngleRotation_swap (_ : V) (A _), htr]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      o.rightAngleRotation_rightAngleRotation, map_neg, inner_neg_left, inner_neg_right, neg_neg,
      hxx, hJx, hxJ, hJJ, mul_one, mul_zero, sub_zero]
  · rw [real_inner_comm (A x) x]; ring
  · exact real_inner_comm _ _
  · exact real_inner_comm _ _
  · rw [real_inner_comm (A (o.rightAngleRotation x))]; ring

/-- On an oriented plane `∂A` is the rotation plus the dilation of `A` and `∂̄A` is its shear, that
is `∂A = ∇ᵃ + ½ (tr A) I` and `∂̄A = ∇ˢ₀`, so neither depends on the orientation: tests
`Orientation.del` and `Orientation.delBar` against `LinearMap.rotationDilationShear` (third
component `LinearMap.traceFreeSymmPart`) at `n = 2`.
Catalogue: qt-def-dolbeault-operators. -/
theorem del_delBar_eq_rotationDilationShear {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)] [FiniteDimensional ℝ V]
    (o : Orientation ℝ V (Fin 2)) (A : V →ₗ[ℝ] V) :
    o.del A =
        (A.rotationDilationShear.1 : V →ₗ[ℝ] V) + A.rotationDilationShear.2.1 • LinearMap.id ∧
      o.delBar A = A.rotationDilationShear.2.2 := by
  have h2 : ((Module.finrank ℝ V : ℕ) : ℝ) = 2 := by
    rw [Fact.out (p := Module.finrank ℝ V = 2)]; norm_num
  simp only [LinearMap.rotationDilationShear, LinearMap.traceFreeSymmPart,
    trace_selfAdjointPart, h2]
  simp only [Orientation.del, Orientation.delBar, rightAngleRotation_comp_comp o A,
    selfAdjointPart_apply_coe, skewAdjointPart_apply_coe, invOf_eq_inv]
  constructor
  · module
  · module

/-- The curl is the vector `c` with `vol(c, Y, Z) = ⟪A Y, Z⟫ − ⟪A Z, Y⟫` for Mathlib's
`Orientation.volumeForm` (the triple product `⟪c × Y, Z⟫`), that is `∇ᵃ_Y X = ½ c × Y`, with no
frame on the right-hand side: tests `Orientation.curl`. The equation for all `Y`, `Z` fixes all
three components of the curl, where `curl_rotation` has only the term `i = 0` of the sum non-zero
and `curl_skewAdjointPart` concerns only the coefficients.
Catalogue: qt-def-curl. -/
theorem volumeForm_curl {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 3)] (o : Orientation ℝ V (Fin 3)) (A : V →ₗ[ℝ] V) (Y Z : V) :
    o.volumeForm ![o.curl A, Y, Z] = ⟪A Y, Z⟫_ℝ - ⟪A Z, Y⟫_ℝ := by
  have hvol := o.volumeForm_robust _
    (o.finOrthonormalBasis_orientation three_pos (Fact.out : Module.finrank ℝ V = 3))
  simp only [Orientation.curl]
  generalize o.finOrthonormalBasis three_pos (Fact.out : Module.finrank ℝ V = 3) = e at hvol ⊢
  have hA : ∀ W : V, A W = ∑ i, ⟪e i, W⟫_ℝ • A (e i) := by
    intro W
    conv_lhs => rw [← e.sum_repr' W]
    rw [map_sum]
    simp only [map_smul]
  have hin : ∀ W W' : V,
      ⟪A W, W'⟫_ℝ = ∑ i, ∑ j, ⟪e i, W⟫_ℝ * ⟪e j, W'⟫_ℝ * ⟪A (e i), e j⟫_ℝ := by
    intro W W'
    rw [hA W, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, ← e.sum_inner_mul_inner (A (e i)) W', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hvol, Module.Basis.det_apply, Matrix.det_fin_three, hin Y Z, hin Z Y]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    inner_add_right, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
  simp only [Fin.isValue, Fin.reduceAdd, zero_add, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    add_zero]
  ring

/-- For `f(z) = z z̄ = |z|²`, neither holomorphic nor antiholomorphic, `∂f = z̄ dz` and
`∂̄f = z dz̄`, that is `f_z = z̄` and `f_z̄ = z`: tests `Complex.del` and `Complex.delBar`, and
through them `Complex.wirtingerDeriv` and `Complex.wirtingerDerivConj`.
Catalogue: qt-not-wirtinger-derivatives. -/
theorem del_delBar_mul_conj (z v : ℂ) :
    Complex.del (fun w => w * conj w) z v = conj z * v ∧
      Complex.delBar (fun w => w * conj w) z v = z * conj v := by
  have hd : HasFDerivAt (fun w : ℂ => w * conj w)
      (z • (Complex.conjCLE : ℂ →L[ℝ] ℂ) + conj z • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).mul Complex.conjCLE.hasFDerivAt
  simp only [Complex.del, Complex.delBar, Complex.wirtingerDeriv, Complex.wirtingerDerivConj,
    hd.fderiv, LinearMap.mulLeft_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Complex.conjAe_coe, add_apply, smul_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_one, Complex.conj_I]
  constructor
  · linear_combination (2 : ℂ)⁻¹ * (z - conj z) * v * Complex.I_sq
  · linear_combination (-(2 : ℂ)⁻¹) * (z - conj z) * conj v * Complex.I_sq

end CovariantDerivativeSanity

attribute [local simp] Orientation.del

namespace RiemannSurfaceCovariantDerivativeFallback

/-- On `ℂ`, the trace-free symmetric part of the identity `mulLeft 1` is `0`, while the
fallback `selfAdjointPart ℝ (mulLeft 1)` is the identity. -/
theorem traceFreeSymmPart_mulLeft_one_ne_fallback :
    (LinearMap.mulLeft ℝ (1 : ℂ)).traceFreeSymmPart ≠
      (selfAdjointPart ℝ (LinearMap.mulLeft ℝ (1 : ℂ)) : ℂ →ₗ[ℝ] ℂ) := by
  intro h
  have h0 : (LinearMap.mulLeft ℝ (1 : ℂ)).traceFreeSymmPart = 0 :=
    (CovariantDerivativeSanity.rotationDilationShear_mulLeft 1).2.2
  have hs : (selfAdjointPart ℝ (LinearMap.mulLeft ℝ (1 : ℂ)) : ℂ →ₗ[ℝ] ℂ) = 1 := by
    rw [selfAdjointPart_apply_coe, LinearMap.mulLeft_one, ← Module.End.one_eq_id, star_one,
      ← two_smul ℝ, smul_smul, invOf_mul_self, one_smul]
  have h1 := LinearMap.congr_fun (h0.symm.trans (h.trans hs)) 1
  simp at h1

/-- On `ℂ`, the dilation rate of the identity `mulLeft 1` is `1`, while the fallback
`(skewAdjointPart ℝ A, 0, A.traceFreeSymmPart)` has dilation rate `0`. -/
theorem rotationDilationShear_mulLeft_one_ne_fallback :
    (LinearMap.mulLeft ℝ (1 : ℂ)).rotationDilationShear ≠
      (skewAdjointPart ℝ (LinearMap.mulLeft ℝ (1 : ℂ)), 0,
        (LinearMap.mulLeft ℝ (1 : ℂ)).traceFreeSymmPart) := by
  intro h
  have h1 := (CovariantDerivativeSanity.rotationDilationShear_mulLeft 1).2.1
  rw [h] at h1
  simp at h1

end RiemannSurfaceCovariantDerivativeFallback
