import Canon.Algebra.Lie.WAlgebra.Finite
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Standard
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Separable

noncomputable section

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteWAlgebraSanity

section GrothendieckSpringer

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (β : LinearMap.BilinForm K L)
  (hβ : β.lieInvariant L) (hnd : β.Nondegenerate)

/-- For the class `{𝔤}` (`𝔲_𝔤 = 0`) the forgetful map `g̃*_{𝔤} → 𝔤*` is a bijection: `g̃* = 𝔤*`.
Catalogue: rt-con-grothendieck-springer-resolution. -/
theorem coadjointGrothendieckSpringerMap_top_bijective :
    Function.Bijective (LieSubalgebra.coadjointGrothendieckSpringerMap β hβ hnd {⊤}) := by
  have mem (p : Module.Dual K L × LieSubalgebra K L) :
      p ∈ LieSubalgebra.coadjointGrothendieckSpringer β hβ hnd {⊤} ↔ p.2 = ⊤ := by
    rw [LieSubalgebra.coadjointGrothendieckSpringer, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    intro h
    rw [h, Submodule.mem_dualAnnihilator]
    intro w hw
    rw [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff] at hw
    rw [hnd.2 w fun n => hw.2 n (by simp), map_zero]
  exact ⟨fun p q h => Subtype.ext (Prod.ext h (((mem _).1 p.2).trans ((mem _).1 q.2).symm)),
    fun Z => ⟨⟨(Z, ⊤), (mem _).2 rfl⟩, rfl⟩⟩

/-- `0 ∈ 𝔤*` is `𝒬`-regular iff `𝒬` is finite: `0` lies in every `𝔲_𝔮^⊥`.
Catalogue: rt-con-grothendieck-springer-resolution. -/
theorem isCoadjointRegular_zero_iff (Q : Set (LieSubalgebra K L)) :
    LieSubalgebra.IsCoadjointRegular β hβ hnd Q 0 ↔ Q.Finite := by
  simp [LieSubalgebra.IsCoadjointRegular, LieSubalgebra.coadjointGrothendieckSpringer]

/-- The fibre condition is `Z ∈ 𝔲_𝔮^⊥` for `𝔲_𝔮 = LieSubalgebra.nilpotentRadical β 𝔮`
(`AffineHecke.Standard`): `g̃*_𝒬 = {(Z, 𝔮) | 𝔮 ∈ 𝒬, Z ∈ (nilpotentRadical 𝔮)^⊥}`.
Catalogue: rt-con-grothendieck-springer-resolution. -/
theorem coadjointGrothendieckSpringer_eq_nilpotentRadical (Q : Set (LieSubalgebra K L)) :
    LieSubalgebra.coadjointGrothendieckSpringer β hβ hnd Q =
      {p | p.2 ∈ Q ∧ p.1 ∈ (LieSubalgebra.nilpotentRadical β hβ hnd p.2).dualAnnihilator} :=
  rfl

end GrothendieckSpringer

section Differential

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (x : V) (ℓ : Module.Dual K V)

/-- The differential of a linear function `ℓ` at any point is `ℓ`.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem differentialAt_ι :
    Module.PolynomialFunctions.differentialAt x (SymmetricAlgebra.ι K _ ℓ) = ℓ := by
  simp [Module.PolynomialFunctions.differentialAt, TrivSqZeroExt.algebraMap_eq_inl']

/-- Leibniz at `x`: `d(ℓ²)(x) = ℓ(x) ℓ + ℓ(x) ℓ = 2 ℓ(x) ℓ`.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem differentialAt_sq :
    Module.PolynomialFunctions.differentialAt x
      (SymmetricAlgebra.ι K _ ℓ * SymmetricAlgebra.ι K _ ℓ) = ℓ x • ℓ + ℓ x • ℓ := by
  simp [Module.PolynomialFunctions.differentialAt, TrivSqZeroExt.algebraMap_eq_inl']

/-- `d` kills the constants: `d(1) = 0`.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem principalDifferential_one {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L]
    [LieAlgebra K L] [Module.IsReflexive K L] {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H) :
    b.principalDifferential 1 = 0 := by
  simp [LieAlgebra.Basis.principalDifferential, Module.PolynomialFunctions.differentialAt]

/-- Evaluation at `x ∈ V` of `K[V][ε]`, `K[V][ε] → K[ε]` (test helper). -/
def dualNumberEval {V : Type*} [AddCommGroup V] [Module K V] (x : V) :
    DualNumber (Module.PolynomialFunctions K V) →ₐ[K] DualNumber K :=
  TrivSqZeroExt.lift ((TrivSqZeroExt.inlAlgHom K K K).comp
      (SymmetricAlgebra.lift (Module.Dual.eval K V x)))
    (TrivSqZeroExt.inrHom K K ∘ₗ (SymmetricAlgebra.lift (Module.Dual.eval K V x)).toLinearMap)
    (fun _ _ => TrivSqZeroExt.inr_mul_inr _ _ _)
    (fun r m => by
      show TrivSqZeroExt.inr (SymmetricAlgebra.lift (Module.Dual.eval K V x) (r * m)) =
        TrivSqZeroExt.inl (SymmetricAlgebra.lift (Module.Dual.eval K V x) r) *
          TrivSqZeroExt.inr (SymmetricAlgebra.lift (Module.Dual.eval K V x) m)
      rw [map_mul, TrivSqZeroExt.inl_mul_inr, smul_eq_mul])
    (fun r m => by
      show TrivSqZeroExt.inr (SymmetricAlgebra.lift (Module.Dual.eval K V x) (m * r)) =
        TrivSqZeroExt.inr (SymmetricAlgebra.lift (Module.Dual.eval K V x) m) *
          TrivSqZeroExt.inl (SymmetricAlgebra.lift (Module.Dual.eval K V x) r)
      rw [map_mul, TrivSqZeroExt.inr_mul_inl, op_smul_eq_mul])

theorem dualNumberEval_inl {V : Type*} [AddCommGroup V] [Module K V] (x : V)
    (P : Module.PolynomialFunctions K V) :
    dualNumberEval x (TrivSqZeroExt.inl P) =
      TrivSqZeroExt.inl (SymmetricAlgebra.lift (Module.Dual.eval K V x) P) :=
  TrivSqZeroExt.lift_apply_inl _ _ _ _ _ _

theorem dualNumberEval_inr {V : Type*} [AddCommGroup V] [Module K V] (x : V)
    (P : Module.PolynomialFunctions K V) :
    dualNumberEval x (TrivSqZeroExt.inr P) =
      TrivSqZeroExt.inr (SymmetricAlgebra.lift (Module.Dual.eval K V x) P) :=
  TrivSqZeroExt.lift_apply_inr _ _ _ _ _ _

/-- For a coadjoint invariant `P`, `dP(x)` lies in the stabiliser `𝔤(x) = {y | x ⁅y, ·⁆ = 0}` of the
principal nilpotent `x = b.pinningNilpotent` (`𝔤(x) = 𝔞`).
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem principalDifferential_mem_stabilizer {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra K L] [Module.IsReflexive K L] {H : LieSubalgebra K L}
    (b : LieAlgebra.Basis ι H) (P : LieAlgebra.coadjointInvariants K L) (z : L) :
    b.pinningNilpotent ⁅b.principalDifferential P, z⁆ = 0 := by
  have hw : Module.PolynomialFunctions.differentialAt b.pinningNilpotent P.1 =
      Module.Dual.eval K L (b.principalDifferential P) := by
    rw [← Module.evalEquiv_apply]
    exact (LinearEquiv.apply_symm_apply _ _).symm
  have step (y : L) : b.pinningNilpotent ⁅y, b.principalDifferential P⁆ = 0 := by
    have hy := congrArg (fun t => (dualNumberEval b.pinningNilpotent t).snd)
      ((AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 P.2 y))
    have hchain : (dualNumberEval b.pinningNilpotent).comp (SymmetricAlgebra.lift
        ((TrivSqZeroExt.inlAlgHom K _ _).toLinearMap ∘ₗ SymmetricAlgebra.ι K _ +
          (TrivSqZeroExt.inrHom _ _).restrictScalars K ∘ₗ SymmetricAlgebra.ι K _ ∘ₗ
            LieModule.toEnd K L (Module.Dual K (Module.Dual K L)) y :
          Module.Dual K (Module.Dual K L) →ₗ[K]
            DualNumber (Module.PolynomialFunctions K (Module.Dual K L)))) =
        (TrivSqZeroExt.map (Module.Dual.eval K (Module.Dual K L)
            (-⁅y, b.pinningNilpotent⁆))).comp
          (SymmetricAlgebra.lift
            (Algebra.linearMap K (TrivSqZeroExt K (Module.Dual K (Module.Dual K L))) ∘ₗ
                Module.Dual.eval K (Module.Dual K L) b.pinningNilpotent +
              TrivSqZeroExt.inrHom K (Module.Dual K (Module.Dual K L)))) := by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ => ?_)
      show dualNumberEval _ (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι K _ φ)) =
        TrivSqZeroExt.map _ (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι K _ φ))
      simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.coe_restrictScalars,
        TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.inlAlgHom_apply, map_add, dualNumberEval_inl,
        dualNumberEval_inr, Algebra.linearMap_apply, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, Module.Dual.eval_apply,
        LieModule.toEnd_apply_apply, Module.Dual.lie_apply, map_neg, AlgHom.toLinearMap_apply,
        LinearMap.neg_apply]
    have h2 := congrArg (fun t => t.snd) (DFunLike.congr_fun hchain P.1)
    simp only [AlgHom.comp_apply, TrivSqZeroExt.snd_map] at h2
    simp only [TrivSqZeroExt.inlAlgHom_apply, dualNumberEval_inl, TrivSqZeroExt.snd_inl] at hy
    have h4 : Module.PolynomialFunctions.differentialAt b.pinningNilpotent P.1
        (-⁅y, b.pinningNilpotent⁆) = 0 := (hy.symm.trans h2).symm
    rw [hw, Module.Dual.eval_apply, LinearMap.neg_apply, Module.Dual.lie_apply, neg_neg] at h4
    exact h4
  rw [← lie_skew, map_neg, step, neg_zero]

end Differential

section Primitive

/-- A linear element `ι v` of `Sym M` is primitive: `Δ(ι v) = 1 ⊗ ι v + ι v ⊗ 1`.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem ι_mem_primitive {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (v : M) :
    SymmetricAlgebra.ι K M v ∈ Bialgebra.primitive K (SymmetricAlgebra K M) := by
  simp [IsSkewPrimitiveElem, add_comm]

/-- The trivial bialgebra `K` has no nonzero primitive element (`Δh = 1 ⊗ h`).
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem primitive_self (K : Type*) [Field K] : Bialgebra.primitive K K = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  have h1 : (1 : K) ⊗ₜ[K] h = 1 ⊗ₜ[K] h + h ⊗ₜ[K] 1 := hh
  have h2 := congrArg (TensorProduct.rid K K) h1
  rw [Submodule.mem_bot]
  simpa using h2

end Primitive

section SlTwoModel

open Matrix

/-- `𝔰𝔩₂(ℚ)`, the trace-zero `2 × 2` matrices. -/
abbrev SlTwo : Type := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

theorem trace_conj (g : SpecialLinearGroup (Fin 2) ℚ) (X : Matrix (Fin 2) (Fin 2) ℚ) :
    trace ((g : Matrix (Fin 2) (Fin 2) ℚ) * X * ((g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ)) = trace X := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- The adjoint representation of `SL₂(ℚ)` on `𝔰𝔩₂(ℚ)`: conjugation `X ↦ g X g⁻¹`. -/
def slTwoConj : Representation ℚ (SpecialLinearGroup (Fin 2) ℚ) SlTwo where
  toFun g :=
    { toFun := fun X => ⟨(g : Matrix (Fin 2) (Fin 2) ℚ) * X *
          ((g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ), by
        show Matrix.traceLinearMap (Fin 2) ℚ ℚ _ = 0
        rw [Matrix.traceLinearMap_apply, trace_conj]
        exact X.2⟩
      map_add' := fun X Y => Subtype.ext (by
        show (g : Matrix (Fin 2) (Fin 2) ℚ) * (X + Y : Matrix (Fin 2) (Fin 2) ℚ) * _ = _ * _ * _ +
          _ * _ * _
        rw [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r X => Subtype.ext (by
        show (g : Matrix (Fin 2) (Fin 2) ℚ) * (r • (X : Matrix (Fin 2) (Fin 2) ℚ)) * _ =
          r • (_ * _ * _)
        rw [Matrix.mul_smul, Matrix.smul_mul]) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by
    show ((1 : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * X *
      (((1 : SpecialLinearGroup (Fin 2) ℚ)⁻¹ : SpecialLinearGroup (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = X
    rw [inv_one, SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one])
  map_mul' g h := LinearMap.ext fun X => Subtype.ext (by
    show ((g * h : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * X *
      (((g * h)⁻¹ : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        (g : Matrix (Fin 2) (Fin 2) ℚ) * ((h : Matrix (Fin 2) (Fin 2) ℚ) * X *
          ((h⁻¹ : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) *
          ((g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)
    rw [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc])

/-- The entry `X_{ij}` as a linear function on `𝔰𝔩₂(ℚ)`. -/
def slTwoEntry (i j : Fin 2) : Module.Dual ℚ SlTwo where
  toFun X := (X : Matrix (Fin 2) (Fin 2) ℚ) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slTwo_trace (X : SlTwo) :
    (X : Matrix (Fin 2) (Fin 2) ℚ) 0 0 + (X : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := by
  have h : Matrix.traceLinearMap (Fin 2) ℚ ℚ X = 0 := X.2
  rwa [Matrix.traceLinearMap_apply, Matrix.trace_fin_two] at h

theorem slTwoEntry_conj_00 (k : SpecialLinearGroup (Fin 2) ℚ) :
    (slTwoConj k).dualMap (slTwoEntry 0 0) =
      (k 0 0 * k 1 1 + k 0 1 * k 1 0) • slTwoEntry 0 0 - (k 0 0 * k 1 0) • slTwoEntry 0 1 +
        (k 0 1 * k 1 1) • slTwoEntry 1 0 := by
  refine LinearMap.ext fun X => ?_
  have hX := slTwo_trace X
  simp only [LinearMap.dualMap_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  show ((k : Matrix (Fin 2) (Fin 2) ℚ) * X * ((k⁻¹ : SpecialLinearGroup (Fin 2) ℚ) :
    Matrix (Fin 2) (Fin 2) ℚ)) 0 0 = _
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, slTwoEntry]
  linear_combination (-(k 0 1 * k 1 0)) * hX

theorem slTwoEntry_conj_01 (k : SpecialLinearGroup (Fin 2) ℚ) :
    (slTwoConj k).dualMap (slTwoEntry 0 1) =
      (-(2 * k 0 0 * k 0 1)) • slTwoEntry 0 0 + (k 0 0 * k 0 0) • slTwoEntry 0 1 -
        (k 0 1 * k 0 1) • slTwoEntry 1 0 := by
  refine LinearMap.ext fun X => ?_
  have hX := slTwo_trace X
  simp only [LinearMap.dualMap_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  show ((k : Matrix (Fin 2) (Fin 2) ℚ) * X * ((k⁻¹ : SpecialLinearGroup (Fin 2) ℚ) :
    Matrix (Fin 2) (Fin 2) ℚ)) 0 1 = _
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, slTwoEntry]
  linear_combination (k 0 0 * k 0 1) * hX

theorem slTwoEntry_conj_10 (k : SpecialLinearGroup (Fin 2) ℚ) :
    (slTwoConj k).dualMap (slTwoEntry 1 0) =
      (2 * k 1 0 * k 1 1) • slTwoEntry 0 0 - (k 1 0 * k 1 0) • slTwoEntry 0 1 +
        (k 1 1 * k 1 1) • slTwoEntry 1 0 := by
  refine LinearMap.ext fun X => ?_
  have hX := slTwo_trace X
  simp only [LinearMap.dualMap_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  show ((k : Matrix (Fin 2) (Fin 2) ℚ) * X * ((k⁻¹ : SpecialLinearGroup (Fin 2) ℚ) :
    Matrix (Fin 2) (Fin 2) ℚ)) 1 0 = _
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, slTwoEntry]
  linear_combination (-(k 1 0 * k 1 1)) * hX

/-- `½ tr(X²) = X₀₀² + X₀₁ X₁₀` on `𝔰𝔩₂(ℚ)`: the quadratic Casimir invariant. -/
def slTwoCasimir : Module.PolynomialFunctions ℚ SlTwo :=
  SymmetricAlgebra.ι ℚ _ (slTwoEntry 0 0) * SymmetricAlgebra.ι ℚ _ (slTwoEntry 0 0) +
    SymmetricAlgebra.ι ℚ _ (slTwoEntry 0 1) * SymmetricAlgebra.ι ℚ _ (slTwoEntry 1 0)

theorem slTwoCasimir_mem : slTwoCasimir ∈ slTwoConj.polynomialFunctionInvariants := by
  rw [Representation.polynomialFunctionInvariants, Algebra.mem_iInf]
  intro g
  rw [AlgHom.mem_equalizer, AlgHom.id_apply]
  have hdet : (g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) 0 0 * (g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) 1 1 -
      (g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) 0 1 * (g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) 1 0 = 1 := by
    have := (g⁻¹ : SpecialLinearGroup (Fin 2) ℚ).2
    rwa [Matrix.det_fin_two] at this
  have hS := congrArg (algebraMap ℚ (Module.PolynomialFunctions ℚ SlTwo)) hdet
  simp only [map_sub, map_mul, map_one] at hS
  simp only [slTwoCasimir, map_add, map_mul, Representation.polynomialFunctionAction,
    SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, slTwoEntry_conj_00, slTwoEntry_conj_01,
    slTwoEntry_conj_10, map_sub, map_smul, Algebra.smul_def, map_neg, map_mul, map_ofNat]
  linear_combination
    (algebraMap ℚ _ ((g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) 0 0) *
        algebraMap ℚ _ ((g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) 1 1) -
      algebraMap ℚ _ ((g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) 0 1) *
        algebraMap ℚ _ ((g⁻¹ : SpecialLinearGroup (Fin 2) ℚ) 1 0) + 1) *
      (SymmetricAlgebra.ι ℚ _ (slTwoEntry 0 0) * SymmetricAlgebra.ι ℚ _ (slTwoEntry 0 0) +
        SymmetricAlgebra.ι ℚ _ (slTwoEntry 0 1) * SymmetricAlgebra.ι ℚ _ (slTwoEntry 1 0)) * hS

/-- The principal nilpotent `e = E₀₁ ∈ 𝔰𝔩₂(ℚ)`. -/
def slTwoE : SlTwo := ⟨!![0, 1; 0, 0], by
  show Matrix.traceLinearMap (Fin 2) ℚ ℚ _ = 0
  simp [Matrix.trace_fin_two]⟩

/-- The opposite nilpotent `f = E₁₀ ∈ 𝔰𝔩₂(ℚ)`. -/
def slTwoF : SlTwo := ⟨!![0, 0; 1, 0], by
  show Matrix.traceLinearMap (Fin 2) ℚ ℚ _ = 0
  simp [Matrix.trace_fin_two]⟩

theorem slTwoEntry_apply (i j : Fin 2) (X : SlTwo) :
    slTwoEntry i j X = (X : Matrix (Fin 2) (Fin 2) ℚ) i j := rfl

theorem slTwoE_coe : (slTwoE : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 1; 0, 0] := rfl

theorem slTwoF_coe : (slTwoF : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 0; 1, 0] := rfl

/-- `diag(s⁻¹, s) ∈ SL₂(ℚ)`. -/
def slTwoDiag (s : ℚ) (hs : s ≠ 0) : SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![s⁻¹, 0; 0, s], by simp [Matrix.det_fin_two, hs]⟩

/-- `diag(s⁻¹, s)` contracts `e`: conjugation by its inverse sends `e` to `s² e`. -/
theorem slTwoConj_diag_e (s : ℚ) (hs : s ≠ 0) :
    slTwoConj (slTwoDiag s hs)⁻¹ slTwoE = (s ^ 2) • slTwoE := by
  refine Subtype.ext ?_
  change (((slTwoDiag s hs)⁻¹ : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
      !![0, 1; 0, 0] * (((slTwoDiag s hs)⁻¹⁻¹ : SpecialLinearGroup (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = (s ^ 2) • !![0, 1; 0, 0]
  rw [inv_inv, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slTwoDiag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Invariant polynomials take the same value at the nilpotent `e` and at `0`: `P(s² e) = P(e)`. -/
theorem slTwo_eval_e (P : slTwoConj.polynomialFunctionInvariants) :
    SymmetricAlgebra.lift (Module.Dual.eval ℚ SlTwo slTwoE) P.1 =
      SymmetricAlgebra.lift (0 : Module.Dual ℚ SlTwo →ₗ[ℚ] ℚ) P.1 := by
  let p : Polynomial ℚ := SymmetricAlgebra.lift
    (LinearMap.toSpanSingleton ℚ (Polynomial ℚ) Polynomial.X ∘ₗ Module.Dual.eval ℚ SlTwo slTwoE) P.1
  have hp (t : ℚ) :
      p.eval t = SymmetricAlgebra.lift (Module.Dual.eval ℚ SlTwo (t • slTwoE)) P.1 := by
    have h : (Polynomial.aeval t).comp (SymmetricAlgebra.lift
        (LinearMap.toSpanSingleton ℚ (Polynomial ℚ) Polynomial.X ∘ₗ
          Module.Dual.eval ℚ SlTwo slTwoE)) =
        SymmetricAlgebra.lift (Module.Dual.eval ℚ SlTwo (t • slTwoE)) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ => by simp [mul_comm])
    rw [← Polynomial.coe_aeval_eq_eval]
    exact congr($h P.1)
  have hinv (s : ℚ) (hs : s ≠ 0) : p.eval (s ^ 2) = p.eval 1 := by
    have hP := (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 P.2 (slTwoDiag s hs))
    have h : (SymmetricAlgebra.lift (Module.Dual.eval ℚ SlTwo slTwoE)).comp
        (slTwoConj.polynomialFunctionAction (slTwoDiag s hs)) =
        SymmetricAlgebra.lift (Module.Dual.eval ℚ SlTwo ((s ^ 2) • slTwoE)) := by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ => ?_)
      show SymmetricAlgebra.lift _ (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι ℚ _ ℓ)) =
        SymmetricAlgebra.lift _ (SymmetricAlgebra.ι ℚ _ ℓ)
      simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, Module.Dual.eval_apply,
        LinearMap.dualMap_apply]
      rw [slTwoConj_diag_e s hs]
    have := congr($h P.1)
    rw [AlgHom.comp_apply, hP, AlgHom.id_apply] at this
    rw [hp, hp, one_smul, ← this]
  have hconst : p = Polynomial.C (p.eval 1) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    have hmono : StrictMono fun n : ℕ => ((n : ℚ) + 1) ^ 2 :=
      strictMono_nat_of_lt_succ fun n => by
        have : (0 : ℚ) ≤ n := n.cast_nonneg
        push_cast; nlinarith
    refine Set.infinite_of_injective_forall_mem hmono.injective fun n => ?_
    show p.eval _ = (Polynomial.C (p.eval 1)).eval _
    rw [Polynomial.eval_C, hinv _ (by positivity)]
  have h0 := congrArg (Polynomial.eval 0) hconst
  rw [Polynomial.eval_C, hp, hp, zero_smul, one_smul, map_zero] at h0
  exact h0.symm

/-- The `1`-jet at `e` in the direction `f`: `P ↦ P(e) + ε·dP(e)(f)`, `Sym(𝔰𝔩₂*) → ℚ[ε]`. -/
def slTwoJet : Module.PolynomialFunctions ℚ SlTwo →ₐ[ℚ] DualNumber ℚ :=
  SymmetricAlgebra.lift (Algebra.linearMap ℚ (DualNumber ℚ) ∘ₗ Module.Dual.eval ℚ SlTwo slTwoE +
    TrivSqZeroExt.inrHom ℚ ℚ ∘ₗ Module.Dual.eval ℚ SlTwo slTwoF)

/-- `diag(s⁻¹, s)` expands `f`: conjugation by its inverse sends `f` to `s⁻² f`. -/
theorem slTwoConj_diag_f (s : ℚ) (hs : s ≠ 0) :
    slTwoConj (slTwoDiag s hs)⁻¹ slTwoF = (s ^ 2)⁻¹ • slTwoF := by
  refine Subtype.ext ?_
  change (((slTwoDiag s hs)⁻¹ : SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
      !![0, 0; 1, 0] * (((slTwoDiag s hs)⁻¹⁻¹ : SpecialLinearGroup (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = (s ^ 2)⁻¹ • !![0, 0; 1, 0]
  rw [inv_inv, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slTwoDiag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The `1`-jet at `x` in the direction `y`: `P ↦ P(x) + ε·dP(x)(y)` (`slTwoJet` at `(e, f)`). -/
def slTwoJetAt (x y : SlTwo) : Module.PolynomialFunctions ℚ SlTwo →ₐ[ℚ] DualNumber ℚ :=
  SymmetricAlgebra.lift (Algebra.linearMap ℚ (DualNumber ℚ) ∘ₗ Module.Dual.eval ℚ SlTwo x +
    TrivSqZeroExt.inrHom ℚ ℚ ∘ₗ Module.Dual.eval ℚ SlTwo y)

theorem slTwoJet_eq : slTwoJet = slTwoJetAt slTwoE slTwoF := rfl

theorem slTwoJetAt_action (x y : SlTwo) (g : SpecialLinearGroup (Fin 2) ℚ)
    (P : Module.PolynomialFunctions ℚ SlTwo) :
    slTwoJetAt x y (slTwoConj.polynomialFunctionAction g P) =
      slTwoJetAt (slTwoConj g⁻¹ x) (slTwoConj g⁻¹ y) P := by
  have h : (slTwoJetAt x y).comp (slTwoConj.polynomialFunctionAction g) =
      slTwoJetAt (slTwoConj g⁻¹ x) (slTwoConj g⁻¹ y) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ => by
      simp [slTwoJetAt, Representation.polynomialFunctionAction])
  exact congr($h P)

theorem slTwoJetAt_smul_right_snd (x y : SlTwo) (c : ℚ) (P : Module.PolynomialFunctions ℚ SlTwo) :
    (slTwoJetAt x (c • y) P).snd = c * (slTwoJetAt x y P).snd := by
  have h : slTwoJetAt x (c • y) =
      (TrivSqZeroExt.map (c • LinearMap.id : ℚ →ₗ[ℚ] ℚ)).comp (slTwoJetAt x y) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ => by
      ext <;> simp [slTwoJetAt, TrivSqZeroExt.algebraMap_eq_inl, mul_comm])
  rw [h, AlgHom.comp_apply, TrivSqZeroExt.snd_map, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul]

/-- A polynomial function of degree `d` is homogeneous: `P(cx + εcy) = c^d P(x + εy)`. -/
theorem slTwoJetAt_smul_smul (x y : SlTwo) (c : ℚ) (d : ℕ) (P : Module.PolynomialFunctions ℚ SlTwo)
    (hP : P ∈ Module.PolynomialFunctions.degree ℚ SlTwo d) :
    slTwoJetAt (c • x) (c • y) P = c ^ d • slTwoJetAt x y P := by
  induction d generalizing P with
  | zero =>
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hP
    simp
  | succ d ih =>
    rw [Module.PolynomialFunctions.degree, pow_succ'] at hP
    refine Submodule.mul_induction_on hP (fun m hm q hq => ?_) (fun a b ha hb => ?_)
    · obtain ⟨ℓ, rfl⟩ := hm
      have hℓ : slTwoJetAt (c • x) (c • y) (SymmetricAlgebra.ι ℚ _ ℓ) =
          c • slTwoJetAt x y (SymmetricAlgebra.ι ℚ _ ℓ) := by
        ext <;> simp [slTwoJetAt, TrivSqZeroExt.algebraMap_eq_inl]
      rw [map_mul, map_mul, hℓ, ih q hq, smul_mul_smul_comm, pow_succ']
    · rw [map_add, map_add, ha, hb, smul_add]

/-- Torus weights: for an invariant `P` of degree `n + 1 ≠ 2`, `dP(e)(f) = 0`, since
`diag(2⁻¹, 2)` scales it by `2^{2n−2}`. -/
theorem slTwoJet_snd_eq_zero (n : ℕ) (hn : n ≠ 1) (P : slTwoConj.polynomialFunctionInvariants)
    (hP : P.1 ∈ Module.PolynomialFunctions.degree ℚ SlTwo (n + 1)) :
    (slTwoJet P.1).snd = 0 := by
  have hfix := (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 P.2 (slTwoDiag 2 two_ne_zero))
  rw [AlgHom.id_apply] at hfix
  have hf : ((2 : ℚ) ^ 2)⁻¹ • slTwoF = (16 : ℚ)⁻¹ • ((2 : ℚ) ^ 2 • slTwoF) := by
    rw [smul_smul]; norm_num
  have key := congrArg TrivSqZeroExt.snd (slTwoJetAt_action slTwoE slTwoF
    (slTwoDiag 2 two_ne_zero) P.1)
  rw [hfix, slTwoConj_diag_e, slTwoConj_diag_f, hf, slTwoJetAt_smul_right_snd,
    slTwoJetAt_smul_smul _ _ _ _ _ hP, TrivSqZeroExt.snd_smul, smul_eq_mul, ← slTwoJet_eq] at key
  have h4 : ((2 : ℚ) ^ 2) ^ (n + 1) ≠ 16 := by
    intro h
    have h' : (4 : ℚ) ^ (n + 1) = 4 ^ 2 := by norm_num at h ⊢; exact h
    exact hn (by simpa using pow_right_injective₀ (by norm_num : (0 : ℚ) < 4) (by norm_num) h')
  have h16 : ((2 : ℚ) ^ 2) ^ (n + 1) / 16 - 1 ≠ 0 := by
    rw [sub_ne_zero, ne_eq, div_eq_one_iff_eq (by norm_num)]; exact h4
  have : (((2 : ℚ) ^ 2) ^ (n + 1) / 16 - 1) * (slTwoJet P.1).snd = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, div_eq_inv_mul, mul_assoc]; exact key.symm
  exact (mul_eq_zero.1 this).resolve_left h16

/-- The part of the jet along `ε` is the differential: `dP(x)(y)`.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem slTwoJetAt_snd (x y : SlTwo) (P : Module.PolynomialFunctions ℚ SlTwo) :
    (slTwoJetAt x y P).snd = Module.PolynomialFunctions.differentialAt x P y := by
  have h : slTwoJetAt x y = (TrivSqZeroExt.map (Module.Dual.eval ℚ SlTwo y)).comp
      (SymmetricAlgebra.lift (Algebra.linearMap ℚ (TrivSqZeroExt ℚ (Module.Dual ℚ SlTwo)) ∘ₗ
        Module.Dual.eval ℚ SlTwo x + TrivSqZeroExt.inrHom ℚ (Module.Dual ℚ SlTwo))) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ => by
      ext <;> simp [slTwoJetAt, TrivSqZeroExt.algebraMap_eq_inl])
  rw [h, AlgHom.comp_apply, TrivSqZeroExt.snd_map]
  rfl

/-- The differential at `e` of the invariant `½ tr(X²)` is not zero: its value at `f` is `1`.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem differentialAt_slTwoCasimir :
    Module.PolynomialFunctions.differentialAt slTwoE slTwoCasimir slTwoF = 1 := by
  rw [← slTwoJetAt_snd, ← slTwoJet_eq]
  simp [slTwoJet, slTwoCasimir, TrivSqZeroExt.algebraMap_eq_inl, slTwoEntry_apply, slTwoE_coe,
    slTwoF_coe]

/-- The differential at `e` of an invariant of another degree than two is zero at `f`.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem differentialAt_slTwoF_eq_zero (n : ℕ) (hn : n ≠ 1)
    (P : slTwoConj.polynomialFunctionInvariants)
    (hP : P.1 ∈ Module.PolynomialFunctions.degree ℚ SlTwo (n + 1)) :
    Module.PolynomialFunctions.differentialAt slTwoE P.1 slTwoF = 0 := by
  rw [← slTwoJetAt_snd, ← slTwoJet_eq]
  exact slTwoJet_snd_eq_zero n hn P hP

end SlTwoModel

section WhittakerIdeal

/-- `D = ň⁻ = ℚ`, `l = r = ψ = id`: `r(1) + ψ(1) = 2` is a unit, so `I_ψ = D`.
Catalogue: rt-def-left-ideal-i. -/
theorem leftRightWhittakerIdeal_rat_eq_top :
    LieAlgebra.leftRightWhittakerIdeal (R := ℚ) (D := ℚ) LinearMap.id LinearMap.id LinearMap.id =
      ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨1, rfl⟩)) ?_
  norm_num

/-- `l = ψ`, `r = -ψ` (through `R → D`): every generator vanishes and `I_ψ = 0`.
Catalogue: rt-def-left-ideal-i. -/
theorem leftRightWhittakerIdeal_eq_bot {R D n : Type*} [CommRing R] [Ring D] [Algebra R D]
    [AddCommGroup n] [Module R n] (ψ : Module.Dual R n) :
    LieAlgebra.leftRightWhittakerIdeal (Algebra.linearMap R D ∘ₗ ψ)
      (-(Algebra.linearMap R D ∘ₗ ψ)) ψ = ⊥ := by
  simp only [LieAlgebra.leftRightWhittakerIdeal, LieAlgebra.whittakerIdeal, sup_eq_bot_iff,
    Submodule.span_eq_bot]
  constructor <;> rintro _ ⟨u, rfl⟩ <;> simp

end WhittakerIdeal

section FiniteW

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (𝔫 : LieSubalgebra K L)

/-- `1̄ ∈ Ψ_fin(U𝔤)` is a Whittaker vector: `x · 1̄ = ψ(x) 1̄` for `x ∈ 𝔫`.
Catalogue: rt-def-finite-w-algebra. -/
theorem whittakerVector (ψ : Module.Dual K 𝔫) (x : 𝔫) :
    UniversalEnvelopingAlgebra.ι K (x : L) •
      (Submodule.Quotient.mk 1 : LieAlgebra.WhittakerModule K L 𝔫 ψ) =
      ψ x • Submodule.Quotient.mk 1 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨x, by simp [Algebra.smul_def]⟩

/-- `Ψ_fin(U𝔤) ≠ 0` when `ψ` is the restriction of a character `χ` of `𝔤`: it maps onto `K_χ`.
Catalogue: rt-def-finite-w-algebra. -/
theorem whittakerModule_nontrivial (χ : L →ₗ⁅K⁆ K) :
    Nontrivial (LieAlgebra.WhittakerModule K L 𝔫 (χ.toLinearMap ∘ₗ 𝔫.incl.toLinearMap)) := by
  rw [Submodule.Quotient.nontrivial_iff, Ideal.ne_top_iff_one]
  intro h
  have hle : LieAlgebra.whittakerIdeal
      ((UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap ∘ₗ 𝔫.incl.toLinearMap)
      (χ.toLinearMap ∘ₗ 𝔫.incl.toLinearMap) ≤ RingHom.ker (UniversalEnvelopingAlgebra.lift K χ) :=
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; simp)
  simpa using hle h

/-- `𝔫 = 0`: the Whittaker ideal is `0`, so `Ψ_fin(U𝔤) = U𝔤` (and `W_fin ≅ (U𝔤)ᵐᵒᵖ`,
`finiteWAlgebra_bot_algEquiv`).
Catalogue: rt-def-finite-w-algebra. -/
theorem whittakerIdeal_bot (ψ : Module.Dual K (⊥ : LieSubalgebra K L)) :
    LieAlgebra.whittakerIdeal ((UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap ∘ₗ
      (⊥ : LieSubalgebra K L).incl.toLinearMap) ψ = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨x, rfl⟩
  obtain rfl : x = 0 := Subtype.ext ((LieSubalgebra.mem_bot _).1 x.2)
  simp

/-- `𝔫 = 0`: `W_fin = End_{U𝔤}(U𝔤) ≅ (U𝔤)ᵐᵒᵖ` as `K`-algebras (right multiplications).
Catalogue: rt-def-finite-w-algebra. -/
theorem finiteWAlgebra_bot_algEquiv (ψ : Module.Dual K (⊥ : LieSubalgebra K L)) :
    Nonempty (LieAlgebra.FiniteWAlgebra K L ⊥ ψ ≃ₐ[K] (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ) :=
  ⟨((Submodule.quotEquivOfEqBot _ (whittakerIdeal_bot ψ)).conjAlgEquiv K).trans
    (AlgEquiv.moduleEndSelf K).symm⟩

/-- Evaluation at `1̄` is injective on `W_fin` and lands in the Whittaker vectors: a
`U𝔤`-endomorphism is determined by `f(1̄)`, and `x · f(1̄) = ψ(x) f(1̄)` for `x ∈ 𝔫`.
Catalogue: rt-def-finite-w-algebra. -/
theorem finiteWAlgebra_eval_one (ψ : Module.Dual K 𝔫) :
    Function.Injective
        (fun f : LieAlgebra.FiniteWAlgebra K L 𝔫 ψ => f (Submodule.Quotient.mk 1)) ∧
      ∀ (f : LieAlgebra.FiniteWAlgebra K L 𝔫 ψ) (x : 𝔫),
        UniversalEnvelopingAlgebra.ι K (x : L) • f (Submodule.Quotient.mk 1) =
          ψ x • f (Submodule.Quotient.mk 1) := by
  refine ⟨fun f g h => LinearMap.ext fun m => ?_, fun f x => ?_⟩
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have hu : (Submodule.Quotient.mk u : LieAlgebra.WhittakerModule K L 𝔫 ψ) =
        u • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hu, map_smul, map_smul]
    exact congrArg _ h
  · rw [← map_smul, whittakerVector, LinearMap.map_smul_of_tower]

end FiniteW

section Poisson

/-- `1` is first class: `{μ(x), 1} = 0` by Leibniz, so `N` is unital.
Catalogue: rt-def-gelfand-dickey-bracket. -/
theorem one_mem_firstClass {R A n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup n] [Module R n] (P : PoissonAlgebra R A) (μ : n →ₗ[R] A)
    (l : Module.Dual R n) : (1 : A) ∈ P.firstClass μ l :=
  Subalgebra.one_mem _

/-- An empty level set (`μ = 0`, `l(x) ≠ 0`) has zero reduction.
Catalogue: rt-def-gelfand-dickey-bracket. -/
theorem reduction_subsingleton {K A n : Type*} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup n] [Module K n] (P : PoissonAlgebra K A) (l : Module.Dual K n) (x : n)
    (hx : l x ≠ 0) : Subsingleton (P.Reduction 0 l) := by
  have hI : PoissonAlgebra.constraintIdeal (0 : n →ₗ[K] A) l = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨x, rfl⟩) ?_
    simpa using hx.isUnit.map (algebraMap K A)
  rw [Ideal.Quotient.subsingleton_iff, hI, Ideal.comap_top]

/-- Test helper (the definition unfolded): the reduced bracket of classes of first-class `a, b`
is the class of `{a, b}`. -/
theorem reducedBracket_mk {R A n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup n] [Module R n] (P : PoissonAlgebra R A) (μ : n →ₗ[R] A) (l : Module.Dual R n)
    (a b : P.firstClass μ l) (hab : P.bracket a b ∈ P.firstClass μ l) :
    (P.reducedBracket μ l).bracket (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ ⟨P.bracket a b, hab⟩ :=
  rfl

open MvPolynomial

/-- Mixed partials commute on `ℚ[x, y]`: the commutator derivation `⁅∂ₓ, ∂_y⁆` kills `x, y`. -/
theorem pderiv_zero_pderiv_one (f : MvPolynomial (Fin 2) ℚ) :
    pderiv 0 (pderiv 1 f) = pderiv 1 (pderiv 0 f) := by
  have h : ⁅(pderiv (0 : Fin 2) : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)),
      pderiv (1 : Fin 2)⁆ = 0 :=
    derivation_ext fun i : Fin 2 => by
      rw [Derivation.commutator_apply]
      fin_cases i <;> simp [pderiv_X]
  have := congr($h f)
  rwa [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this

/-- The canonical bracket `{f, g} = ∂ₓf ∂_yg − ∂_yf ∂ₓg` on `ℚ[x, y]` (`x = X 0`, `y = X 1`): the
symplectic plane `(T*𝔸¹, dx ∧ dy)` over `ℚ`, `{x, y} = 1`. -/
def planeBracket : PoissonAlgebra ℚ (MvPolynomial (Fin 2) ℚ) where
  bracket := LinearMap.mk₂ ℚ
    (fun f g => pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g)
    (fun f f' g => by simp only [map_add]; ring)
    (fun c f g => by
      rw [Derivation.map_smul, Derivation.map_smul, smul_mul_assoc, smul_mul_assoc, smul_sub])
    (fun f g g' => by simp only [map_add]; ring)
    (fun c f g => by
      rw [Derivation.map_smul, Derivation.map_smul, mul_smul_comm, mul_smul_comm, smul_sub])
  bracket_self a := by simp only [LinearMap.mk₂_apply]; ring
  jacobi a b c := by
    simp only [LinearMap.mk₂_apply, map_sub, LinearMap.sub_apply, Derivation.leibniz,
      smul_eq_mul, pderiv_zero_pderiv_one]
    ring
  leibniz a b c := by
    simp only [LinearMap.mk₂_apply, Derivation.leibniz, smul_eq_mul]
    ring

/-- `{x, y} = 1`. -/
theorem planeBracket_X_X : planeBracket.bracket (X 0) (X 1) = 1 := by
  simp [planeBracket, pderiv_X]

/-- For `μ = 0`, `l = 0` every function is first class. -/
theorem mem_firstClass_zero (a : MvPolynomial (Fin 2) ℚ) :
    a ∈ planeBracket.firstClass (0 : ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ) 0 := fun x => by
  simp only [LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  exact zero_mem _

/-- The reduced bracket is the bracket of representatives and keeps its sign: for `μ = 0`, `l = 0`
(`N = A`, `I = 0`), `{[x], [y]} = [1] = 1` in the reduction of the symplectic plane.
Catalogue: rt-def-gelfand-dickey-bracket. -/
theorem reducedBracket_plane_X_X :
    (planeBracket.reducedBracket 0 0).bracket
        (Ideal.Quotient.mk _ ⟨X 0, mem_firstClass_zero _⟩)
        (Ideal.Quotient.mk _ ⟨X 1, mem_firstClass_zero _⟩) = 1 := by
  rw [reducedBracket_mk _ _ _ _ _ (mem_firstClass_zero _), ← map_one (Ideal.Quotient.mk _)]
  exact congrArg _ (Subtype.ext planeBracket_X_X)

/-- The moment map `t ↦ t·x` of the translations of `T*𝔸¹` in the `y`-direction. -/
abbrev planeMoment : ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ := LinearMap.toSpanSingleton ℚ _ (X 0)

/-- Restriction to the line `x = c`: `ℚ[x, y] → ℚ[y]`. -/
abbrev planeRestrict (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval ![Polynomial.C c, Polynomial.X]

theorem planeRestrict_pderiv_one (c : ℚ) (g : MvPolynomial (Fin 2) ℚ) :
    planeRestrict c (pderiv 1 g) = Polynomial.derivative (planeRestrict c g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, ← hp, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, add_comm]
    fin_cases i <;> simp [pderiv_X, mul_comm]

theorem mem_constraintIdeal_iff (c : ℚ) (g : MvPolynomial (Fin 2) ℚ) :
    g ∈ PoissonAlgebra.constraintIdeal planeMoment (c • LinearMap.id) ↔ planeRestrict c g = 0 := by
  set I := PoissonAlgebra.constraintIdeal planeMoment (c • LinearMap.id)
  have hX : X 0 - C c ∈ I := by
    have : planeMoment 1 - algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
        ((c • LinearMap.id : Module.Dual ℚ ℚ) 1) ∈ I := Ideal.subset_span ⟨1, rfl⟩
    simpa [MvPolynomial.algebraMap_eq] using this
  constructor
  · intro hg
    refine (Ideal.span_le (I := RingHom.ker (planeRestrict c).toRingHom)).2 ?_ hg
    rintro _ ⟨t, rfl⟩
    simp [MvPolynomial.algebraMap_eq, mul_comm]
  · intro hg
    have hcomp : (Ideal.Quotient.mkₐ ℚ I).comp ((Polynomial.aeval (X 1)).comp (planeRestrict c)) =
        Ideal.Quotient.mkₐ ℚ I := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simpa [Ideal.Quotient.mk_eq_mk_iff_sub_mem] using I.neg_mem hX
      · simp
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ, ← hcomp]
    simp [hg]

/-- The reduction of the symplectic plane `T*𝔸¹` by the translations `y ↦ y + t` (moment map
`μ = x`) at the level `c` is a point: `Reduction ≅ ℚ`, through `f ↦ f(c, 0)`.
Catalogue: rt-def-gelfand-dickey-bracket. -/
theorem planeReduction_equiv (c : ℚ) :
    Nonempty (planeBracket.Reduction planeMoment (c • LinearMap.id) ≃ₐ[ℚ] ℚ) := by
  set N := planeBracket.firstClass planeMoment (c • LinearMap.id)
  let ev : N →ₐ[ℚ] ℚ := ((Polynomial.aeval (0 : ℚ)).comp (planeRestrict c)).comp N.val
  have hsurj : Function.Surjective ev := fun r =>
    ⟨algebraMap ℚ N r, by simp [ev]⟩
  have hker : (PoissonAlgebra.constraintIdeal planeMoment (c • LinearMap.id)).comap N.val =
      RingHom.ker ev := by
    ext g
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (g : MvPolynomial (Fin 2) ℚ) ∈ _ ↔ _
    rw [mem_constraintIdeal_iff]
    constructor
    · intro h
      show Polynomial.aeval 0 (planeRestrict c g) = 0
      rw [h, map_zero]
    · intro h
      have hg := g.2 1
      rw [mem_constraintIdeal_iff] at hg
      have hd : Polynomial.derivative (planeRestrict c g) = 0 := by
        rw [← planeRestrict_pderiv_one, ← hg]
        simp [planeBracket, pderiv_X]
      have h' : Polynomial.eval 0 (planeRestrict c g) = 0 := by
        simpa [ev, Polynomial.coe_aeval_eq_eval] using h
      rw [Polynomial.eq_C_of_derivative_eq_zero hd, Polynomial.coeff_zero_eq_eval_zero, h',
        map_zero]
  exact ⟨(Ideal.quotientEquivAlgOfEq ℚ hker).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩

end Poisson

end FiniteWAlgebraSanity

