import Canon.Algebra.Lie.Bialgebra.TangentPair
import Canon.Lemmas.ComplementaryLemmas.DualPoissonGL2.LinearPart
import Canon.Lemmas.ComplementaryLemmas.DualPoissonGL2.Subgroup
import Canon.Lemmas.Lie.GeneralLinearTwoExample

/-!
# The Lie algebra of the dual Poisson–Lie group of `GL₂`

For the standard r-matrix of `GL₂` the dual Poisson–Lie group consists of the pairs of an upper and
a lower triangular matrix with inverse diagonals.

## Main results

* `ComplementaryLemmas.DualPoissonGL2.lie_iff`: its Lie algebra is the image of the dual of the Lie algebra
  of `GL₂`.
* `ComplementaryLemmas.DualPoissonGL2.exists_bracket`: the Poisson bracket.
* `ComplementaryLemmas.DualPoissonGL2.quotientDifferential_bracket`: its linear part is the Lie bracket.
-/

noncomputable section

open TensorProduct HopfAlgebra HopfAlgebra.GLTwoExample

namespace ComplementaryLemmas.DualPoissonGL2

/-- The matrix entries are coordinates on `GL₂`. -/
theorem isGLTwo_u : IsGLTwo (u : Fin 2 → Fin 2 → O) where
  comul_eq := comul_u
  counit_eq := counit_u
  hom_ext h := algHom_ext_u h
  exists_hom v hv := ⟨HopfPoint.GLTwo.lift v hv, HopfPoint.GLTwo.lift_x v hv⟩

/-- The ideal of the pairs of triangular matrices with inverse diagonals. -/
def ideal : Ideal (O ⊗[ℚ] O) := Ideal.span (IsGLTwo.equations u)

instance : ideal.IsHopfIdeal ℚ := isGLTwo_u.isHopfIdeal

/-- A pair of tangent vectors on the functions of the two matrices. -/
theorem tangentPair_tmul (X Y : gl) (f g : O) : tangentPair GL2 X Y (f ⊗ₜ g) =
    TangentLieAlgebra.toDual ℚ GL2 X f * Coalgebra.counit (R := ℚ) g +
      Coalgebra.counit (R := ℚ) f * TangentLieAlgebra.toDual ℚ GL2 Y g := rfl

/-- A pair of tangent vectors is a derivation at the unit. -/
theorem tangentPair_mul (X Y : gl) (F G : O ⊗[ℚ] O) : tangentPair GL2 X Y (F * G) =
    Coalgebra.counit (R := ℚ) F * tangentPair GL2 X Y G +
      Coalgebra.counit (R := ℚ) G * tangentPair GL2 X Y F := by
  have h : ∀ (Z : gl) (f g : O), TangentLieAlgebra.toDual ℚ GL2 Z (f * g) =
      Coalgebra.counit (R := ℚ) f * TangentLieAlgebra.toDual ℚ GL2 Z g +
        TangentLieAlgebra.toDual ℚ GL2 Z f * Coalgebra.counit (R := ℚ) g := fun Z => Z.2
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
  | tmul a b =>
    induction G using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, tangentPair_tmul, tangentPair_tmul,
        tangentPair_tmul, h, h, Bialgebra.counit_mul, Bialgebra.counit_mul,
        TensorProduct.counit_tmul, TensorProduct.counit_tmul, smul_eq_mul, smul_eq_mul]
      ring

/-- A tangent vector is zero on the constants. -/
theorem toDual_one (Z : gl) : TangentLieAlgebra.toDual ℚ GL2 Z 1 = 0 := by
  have h : ∀ f g, TangentLieAlgebra.toDual ℚ GL2 Z (f * g) =
      Coalgebra.counit (R := ℚ) f * TangentLieAlgebra.toDual ℚ GL2 Z g +
        TangentLieAlgebra.toDual ℚ GL2 Z f * Coalgebra.counit (R := ℚ) g := Z.2
  simpa using h 1 1

/-- The values of a pair of tangent vectors on the equations. -/
theorem forall_mem_ideal_iff (X Y : gl) : (∀ f ∈ ideal, tangentPair GL2 X Y f = 0) ↔
    TangentLieAlgebra.toDual ℚ GL2 X (u 1 0) = 0 ∧ TangentLieAlgebra.toDual ℚ GL2 Y (u 0 1) = 0 ∧
      TangentLieAlgebra.toDual ℚ GL2 X (u 0 0) + TangentLieAlgebra.toDual ℚ GL2 Y (u 0 0) = 0 ∧
      TangentLieAlgebra.toDual ℚ GL2 X (u 1 1) + TangentLieAlgebra.toDual ℚ GL2 Y (u 1 1) = 0 := by
  have hone : tangentPair GL2 X Y 1 = 0 := by
    rw [Algebra.TensorProduct.one_def, tangentPair_tmul, toDual_one, toDual_one, zero_mul, mul_zero,
      add_zero]
  have hgen : (∀ f ∈ IsGLTwo.equations u, tangentPair GL2 X Y f = 0) ↔
      TangentLieAlgebra.toDual ℚ GL2 X (u 1 0) = 0 ∧ TangentLieAlgebra.toDual ℚ GL2 Y (u 0 1) = 0 ∧
        TangentLieAlgebra.toDual ℚ GL2 X (u 0 0) + TangentLieAlgebra.toDual ℚ GL2 Y (u 0 0) = 0 ∧
          TangentLieAlgebra.toDual ℚ GL2 X (u 1 1) +
            TangentLieAlgebra.toDual ℚ GL2 Y (u 1 1) = 0 := by
    simp only [IsGLTwo.equations, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, map_sub, tangentPair_tmul, hone, toDual_one, counit_u, Bialgebra.counit_one]
    simp
  rw [← hgen]
  refine ⟨fun h f hf => h f (Ideal.subset_span hf), fun h f hf => ?_⟩
  have hc : ∀ f ∈ IsGLTwo.equations u, Coalgebra.counit (R := ℚ) f = 0 := fun f hf =>
    isGLTwo_u.isHopfIdeal.toIsCoideal.counit_eq_zero (Ideal.subset_span hf)
  suffices h2 : Coalgebra.counit (R := ℚ) f = 0 ∧ tangentPair GL2 X Y f = 0 from h2.2
  refine Submodule.span_induction (p := fun f _ => Coalgebra.counit (R := ℚ) f = 0 ∧
    tangentPair GL2 X Y f = 0) (fun f hf => ⟨hc f hf, h f hf⟩) ⟨map_zero _, map_zero _⟩
    (fun f g _ _ hf hg => ⟨by rw [map_add, hf.1, hg.1, add_zero],
      by rw [map_add, hf.2, hg.2, add_zero]⟩) (fun k f _ hf => ⟨?_, ?_⟩) hf
  · exact (Bialgebra.counit_mul (R := ℚ) k f).trans (by rw [hf.1, mul_zero])
  · rw [smul_eq_mul, tangentPair_mul, hf.1, hf.2, mul_zero, zero_mul, add_zero]

/-- The first component of the embedding of the dual of the Lie algebra. -/
theorem rplus (ξ : Module.Dual ℚ gl) : TensorProduct.lid ℚ gl (ξ.rTensor gl rStd) =
    (1 / 2 * ξ (E 0 0)) • E 0 0 + (1 / 2 * ξ (E 1 1)) • E 1 1 + ξ (E 1 0) • E 0 1 := by
  simp [rStd, mul_smul]

/-- The second component of the embedding of the dual of the Lie algebra, up to sign. -/
theorem rminus (ξ : Module.Dual ℚ gl) : TensorProduct.rid ℚ gl (ξ.lTensor gl rStd) =
    (1 / 2 * ξ (E 0 0)) • E 0 0 + (1 / 2 * ξ (E 1 1)) • E 1 1 + ξ (E 0 1) • E 1 0 := by
  simp [rStd, mul_smul]

/-- **The Lie algebra of the subgroup** is the image of the dual of the Lie algebra of `GL₂`. -/
theorem lie_iff (X Y : gl) : (∀ f ∈ ideal, tangentPair GL2 X Y f = 0) ↔
    ∃ ξ : Module.Dual ℚ gl, X = TensorProduct.lid ℚ gl (ξ.rTensor gl rStd) ∧
      Y = -TensorProduct.rid ℚ gl (ξ.lTensor gl rStd) := by
  rw [forall_mem_ideal_iff]
  let e : Fin 2 → Fin 2 → Module.Dual ℚ gl := fun i j =>
    LinearMap.applyₗ (u i j) ∘ₗ TangentLieAlgebra.toDual ℚ GL2
  have he : ∀ i j a b, e i j (E a b) = if i = a ∧ j = b then 1 else 0 := fun i j a b =>
    toDual_E a b i j
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(2 * TangentLieAlgebra.toDual ℚ GL2 X (u 0 0)) • e 0 0 +
      (2 * TangentLieAlgebra.toDual ℚ GL2 X (u 1 1)) • e 1 1 +
      TangentLieAlgebra.toDual ℚ GL2 X (u 0 1) • e 1 0 -
      TangentLieAlgebra.toDual ℚ GL2 Y (u 1 0) • e 0 1, ?_, ?_⟩
    · rw [rplus]
      refine ext_u fun i j => ?_
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, he, map_add,
        map_smul, toDual_E]
      fin_cases i <;> fin_cases j <;> simp [h1]
    · rw [rminus]
      refine ext_u fun i j => ?_
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, he, map_add,
        map_neg, map_smul, LinearMap.neg_apply, toDual_E]
      fin_cases i <;> fin_cases j <;> simp [h2] <;> linarith
  · rintro ⟨ξ, rfl, rfl⟩
    rw [rplus, rminus]
    simp [toDual_E]

/-- The differential at the unit of a function of two matrices, an element of the Lie algebra. -/
def differential : O ⊗[ℚ] O →ₗ[ℚ] gl :=
  (1 / 2 : ℚ) • (tangentPair GL2 (E 0 0) (-E 0 0)).smulRight (E 0 0) +
    (1 / 2 : ℚ) • (tangentPair GL2 (E 1 1) (-E 1 1)).smulRight (E 1 1) +
    (tangentPair GL2 (E 0 1) 0).smulRight (E 1 0) - (tangentPair GL2 0 (E 1 0)).smulRight (E 0 1)

/-- A linear form on the Lie algebra has the value of its tangent vector on the differential. -/
theorem dual_differential (ξ : Module.Dual ℚ gl) (f : O ⊗[ℚ] O) : ξ (differential f) =
    tangentPair GL2 (TensorProduct.lid ℚ gl (ξ.rTensor gl rStd))
      (-TensorProduct.rid ℚ gl (ξ.lTensor gl rStd)) f := by
  rw [rplus, rminus]
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | tmul f g =>
    simp only [differential, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, tangentPair_tmul, map_add, map_sub, map_neg, map_smul,
      LinearMap.neg_apply, map_zero, LinearMap.zero_apply, smul_eq_mul]
    ring

/-- The product rule for the differential. -/
theorem differential_mul (F G : O ⊗[ℚ] O) :
    differential (F * G) = Coalgebra.counit (R := ℚ) F • differential G +
      Coalgebra.counit (R := ℚ) G • differential F := by
  simp only [differential, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, tangentPair_mul]
  module

/-- The differentials of the coordinates. -/
theorem differential_u : differential (u 0 0 ⊗ₜ 1) = (1 / 2 : ℚ) • E 0 0 ∧
    differential (u 1 1 ⊗ₜ 1) = (1 / 2 : ℚ) • E 1 1 ∧ differential (u 0 1 ⊗ₜ 1) = E 1 0 ∧
      differential (1 ⊗ₜ u 1 0) = -E 0 1 := by
  simp [differential, tangentPair_tmul, toDual_E, toDual_one, counit_u]

/-- The differential of a function that vanishes on the subgroup is zero. -/
theorem differential_eq_zero {f : O ⊗[ℚ] O} (hf : f ∈ ideal) : differential f = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ξ => ?_
  rw [dual_differential]
  exact (lie_iff _ _).2 ⟨ξ, rfl, rfl⟩ f hf

/-- The differential of a function on the subgroup. -/
def quotientDifferential : (O ⊗[ℚ] O) ⧸ ideal →ₗ[ℚ] gl :=
  (ideal.restrictScalars ℚ).liftQ differential (fun _ => differential_eq_zero) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℚ ideal).symm.toLinearMap

/-- The coordinates on the subgroup. -/
def coordinates : BorelPair ((O ⊗[ℚ] O) ⧸ ideal) := isGLTwo_u.borelPair

/-- There is a Poisson bracket on the subgroup with the standard values. -/
theorem exists_bracket :
    ∃ B : PoissonHopfAlgebra ℚ ((O ⊗[ℚ] O) ⧸ ideal), coordinates.IsStandard B.bracket :=
  BorelPair.exists_poissonHopfAlgebra (Q := (O ⊗[ℚ] O) ⧸ ideal) coordinates
    isGLTwo_u.isMultiplicative

/-- The linear part of such a bracket is the Lie bracket. -/
theorem quotientDifferential_bracket {B : PoissonAlgebra ℚ ((O ⊗[ℚ] O) ⧸ ideal)}
    (hB : coordinates.IsStandard B.bracket) (x y : (O ⊗[ℚ] O) ⧸ ideal) :
    quotientDifferential (B.bracket x y) = ⁅quotientDifferential x, quotientDifferential y⁆ := by
  obtain ⟨ha, hd, hb, hc⟩ : quotientDifferential coordinates.a = (1 / 2 : ℚ) • E 0 0 ∧
      quotientDifferential coordinates.d = (1 / 2 : ℚ) • E 1 1 ∧
        quotientDifferential coordinates.b = E 1 0 ∧ quotientDifferential coordinates.c = -E 0 1 :=
    differential_u
  have hε : ∀ f g : O, Bialgebra.counitAlgHom ℚ ((O ⊗[ℚ] O) ⧸ ideal)
      (Ideal.Quotient.mk ideal (f ⊗ₜ g)) =
        Coalgebra.counit (R := ℚ) g * Coalgebra.counit (R := ℚ) f := fun f g => rfl
  refine coordinates.map_bracket hB (ε := Bialgebra.counitAlgHom ℚ ((O ⊗[ℚ] O) ⧸ ideal))
    ((hε _ _).trans ?_) ((hε _ _).trans ?_) ((hε _ _).trans ?_) ((hε _ _).trans ?_)
    quotientDifferential (fun x y => ?_) ?_ ?_ ?_ ?_ ?_ ?_ x y
  · simp [counit_u]
  · simp [counit_u]
  · simp [counit_u]
  · simp [counit_u]
  · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact differential_mul F G
  · simp [ha, hd, lie_E]
  · simp [ha, hb, lie_E]
  · simp [ha, hc, lie_E]
  · simp [hd, hb, lie_E]
  · simp [hd, hc, lie_E]
  · simp [ha, hb, hc, hd, lie_E, smul_sub]

end ComplementaryLemmas.DualPoissonGL2

end
