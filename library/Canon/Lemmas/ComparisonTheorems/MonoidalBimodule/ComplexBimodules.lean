/-
The finite-dimensional complex bimodules over the real numbers: a rigid monoidal category whose
tensor product is real linear and not complex linear.
-/
import Canon.Lemmas.Checks.TensorCat.BimoduleMultitensor
import Canon.TensorCat.LinearFunctor
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex bimodules over the real numbers

Etingof, Gelaki, Nikshych and Ostrik (*Tensor categories*, Remark 4.2.2 on page 83) take the
finite-dimensional complex bimodules on which the real numbers act in the same way from both sides.
The complex numbers act on them from the left, and so this is a finite abelian category over the
complex numbers. It is rigid monoidal, so its tensor product is additive and exact in each variable.
But on the bimodule whose two actions differ by the complex conjugation the tensor product takes a
complex multiple of a map to the conjugate multiple. It is bilinear over the real numbers only.

## Main results

* `ComparisonTheorems.MonoidalBimodule.isMultifusion_complexBimodule`: over the real numbers.
* `ComparisonTheorems.MonoidalBimodule.isFiniteAbelian_complexLinear`,
  `ComparisonTheorems.MonoidalBimodule.not_isRightExactBilinear_complexLinear`: over the complex numbers.
-/

open CategoryTheory Limits MonoidalCategory TensorCat
open scoped MonObj TensorProduct ComplexConjugate

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

/-- The complex numbers as an algebra of real vector spaces. -/
def complexAlgebra : Mon (FGModuleCat.{0} ℝ) :=
  letI : MonObj (FGModuleCat.of ℝ ℂ) :=
    { one := ObjectProperty.homMk (ModuleCat.monObjOfAlgebra ℝ ℂ).one
      mul := ObjectProperty.homMk (ModuleCat.monObjOfAlgebra ℝ ℂ).mul
      one_mul := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra ℝ ℂ).one_mul
      mul_one := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra ℝ ℂ).mul_one
      mul_assoc := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra ℝ ℂ).mul_assoc }
  Mon.mk (FGModuleCat.of ℝ ℂ)

/-- The complex numbers are a special Frobenius algebra, with twice the real part as form. -/
theorem isSpecialFrobenius_complexAlgebra : IsSpecialFrobenius complexAlgebra.X := by
  let t : ℂ ⊗[ℝ] ℂ := (1 : ℂ) ⊗ₜ (1 / 2 : ℂ) - Complex.I ⊗ₜ (Complex.I / 2)
  let ε : FGModuleCat.of ℝ ℂ ⟶ 𝟙_ (FGModuleCat.{0} ℝ) :=
    ObjectProperty.homMk (ModuleCat.ofHom ((2 : ℝ) • Complex.reLm))
  let b : 𝟙_ (FGModuleCat.{0} ℝ) ⟶ FGModuleCat.of ℝ ℂ ⊗ FGModuleCat.of ℝ ℂ :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ (ℂ ⊗[ℝ] ℂ) t))
  refine ⟨ε, b, ?_, ?_, ?_, ?_⟩
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    change LinearMap.lTensor ℂ ((2 : ℝ) • Complex.reLm) ((1 : ℝ) • t) = (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)
    simp [t, ← TensorProduct.tmul_smul]
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    change LinearMap.rTensor ℂ ((2 : ℝ) • Complex.reLm) ((1 : ℝ) • t) = (1 : ℝ) ⊗ₜ[ℝ] (1 : ℂ)
    simp [t, ← TensorProduct.tmul_smul]
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (Complex.basisOneI.ext fun i ↦ ?_))
    change LinearMap.lTensor ℂ (LinearMap.mul' ℝ ℂ)
      (TensorProduct.assoc ℝ ℂ ℂ ℂ (((1 : ℝ) • t) ⊗ₜ Complex.basisOneI i)) =
        LinearMap.rTensor ℂ (LinearMap.mul' ℝ ℂ)
          ((TensorProduct.assoc ℝ ℂ ℂ ℂ).symm (Complex.basisOneI i ⊗ₜ ((1 : ℝ) • t)))
    fin_cases i
    · simp [t, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    · have h : (2⁻¹ : ℂ) * Complex.I * Complex.I = -2⁻¹ := by
        linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
      simp [t, TensorProduct.sub_tmul, TensorProduct.tmul_sub, div_eq_inv_mul, h,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg, add_comm]
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    change LinearMap.mul' ℝ ℂ ((1 : ℝ) • t) = 1
    simp only [t, one_smul, map_sub, LinearMap.mul'_apply]
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I

attribute [local instance] Checks.BimoduleMultitensor.preservesColimits_tensorLeft
  Checks.BimoduleMultitensor.preservesColimits_tensorRight

/-- The finite-dimensional complex bimodules on which the real numbers act in the same way from both
sides, with the tensor product over the complex numbers. -/
abbrev ComplexBimodule : Type 1 := BimodCatB complexAlgebra

instance : MonoidalCategory ComplexBimodule := BimodCatB.monoidalCategory complexAlgebra

/-- The complex bimodules are a multifusion category over the real numbers. -/
theorem isMultifusion_complexBimodule : IsMultifusion ℝ ComplexBimodule :=
  have : IsFusion ℝ (FGModuleCat.{0} ℝ) := fgModuleCat_isFusion
  Checks.BimoduleMultitensor.isMultifusion_bimodCatB ℝ _ isSpecialFrobenius_complexAlgebra

variable {M N : ComplexBimodule}

/-- The product of a complex number and an element of a complex bimodule. -/
def lsmul (r : ℂ) (x : M.X) : M.X := M.actLeft.hom.hom (r ⊗ₜ[ℝ] x)

theorem mul_lsmul (r s : ℂ) (x : M.X) : lsmul (r * s) x = lsmul r (lsmul s x) :=
  congrArg (fun f ↦ f.hom.hom ((r ⊗ₜ[ℝ] s) ⊗ₜ[ℝ] x)) M.left_assoc

theorem one_lsmul (x : M.X) : lsmul 1 x = x :=
  (congrArg (fun f ↦ f.hom.hom ((1 : ℝ) ⊗ₜ[ℝ] x)) M.one_actLeft).trans (one_smul ℝ x)

theorem add_lsmul (r s : ℂ) (x : M.X) : lsmul (r + s) x = lsmul r x + lsmul s x :=
  (congrArg M.actLeft.hom.hom (TensorProduct.add_tmul r s x)).trans (map_add _ _ _)

theorem map_lsmul (f : M ⟶ N) (r : ℂ) (x : M.X) :
    (Bimod.Hom.hom f).hom.hom (lsmul r x) = lsmul r ((Bimod.Hom.hom f).hom.hom x) :=
  congrArg (fun f ↦ f.hom.hom (r ⊗ₜ[ℝ] x)) (Bimod.Hom.left_act_hom f)

theorem bimod_hom_ext {f g : M ⟶ N}
    (h : ∀ x, (Bimod.Hom.hom f).hom.hom x = (Bimod.Hom.hom g).hom.hom x) : f = g :=
  Bimod.hom_ext _ _ (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext h)))

variable (M) in
/-- The action of a complex number from the left. -/
def leftMul (r : ℂ) : M ⟶ M :=
  show Bimod.Hom (A := complexAlgebra) (B := complexAlgebra) M M from
  { hom := ObjectProperty.homMk (ModuleCat.ofHom
      (M.actLeft.hom.hom ∘ₗ TensorProduct.mk ℝ ℂ M.X r))
    left_act_hom := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
      fun (a : ℂ) (x : M.X) ↦ (mul_lsmul r a x).symm.trans
        ((congrArg (lsmul · x) (mul_comm r a)).trans (mul_lsmul a r x))))
    right_act_hom := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
      fun (x : M.X) (a : ℂ) ↦
        (congrArg (fun f ↦ f.hom.hom ((r ⊗ₜ[ℝ] x) ⊗ₜ[ℝ] a)) M.middle_assoc).symm)) }

theorem leftMul_apply (r : ℂ) (x : M.X) :
    (Bimod.Hom.hom (leftMul M r)).hom.hom x = lsmul r x := rfl

/-- The complex bimodules form a complex linear category: complex numbers act on a map by their
action from the left on the values. -/
@[reducible]
def complexLinear : Linear ℂ ComplexBimodule where
  homModule _ N :=
    { smul r f := f ≫ leftMul N r
      one_smul _ := bimod_hom_ext fun _ ↦ one_lsmul _
      mul_smul r s _ := bimod_hom_ext fun _ ↦ mul_lsmul r s _
      smul_zero _ := zero_comp
      smul_add _ f g := Preadditive.add_comp _ _ _ f g _
      add_smul r s _ := bimod_hom_ext fun _ ↦ add_lsmul r s _
      zero_smul _ := bimod_hom_ext fun _ ↦
        (congrArg N.actLeft.hom.hom (TensorProduct.zero_tmul _ _)).trans (map_zero _) }
  smul_comp _ _ _ r _ g := bimod_hom_ext fun _ ↦ map_lsmul g r _
  comp_smul _ _ _ f _ g := (Category.assoc f g _).symm

theorem smul_lsmul (t : ℝ) (r : ℂ) (x : M.X) : lsmul (t • r) x = t • lsmul r x :=
  LinearMap.map_smul₂ ((TensorProduct.mk ℝ ℂ M.X).compr₂ M.actLeft.hom.hom) t r x

/-- The complex bimodules form a finite abelian category over the complex numbers. -/
theorem isFiniteAbelian_complexLinear : @IsFiniteAbelian ℂ _ ComplexBimodule _ _ complexLinear := by
  have h : IsFiniteAbelian ℝ ComplexBimodule :=
    have := isMultifusion_complexBimodule
    inferInstance
  let := complexLinear
  exact
    { abelian := h.abelian
      finite_hom M N :=
        have := h.finite_hom M N
        have : IsScalarTower ℝ ℂ (M ⟶ N) :=
          ⟨fun t r _ ↦ bimod_hom_ext fun _ ↦ smul_lsmul t r _⟩
        Module.Finite.of_restrictScalars_finite ℝ ℂ (M ⟶ N)
      hasFiniteLength := h.hasFiniteLength
      enoughProjectives := h.enoughProjectives
      finite_simples := h.finite_simples }

/-- The complex numbers as a bimodule on which a complex number acts from the right by its
conjugate. -/
def conjLine : ComplexBimodule :=
  show Bimod complexAlgebra complexAlgebra from
  { X := FGModuleCat.of ℝ ℂ
    actLeft := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mul' ℝ ℂ))
    actRight := ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift
      ((LinearMap.mul ℝ ℂ).compl₂ Complex.conjAe.toLinearMap)))
    one_actLeft := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
      fun (t : ℝ) (x : ℂ) ↦ (Algebra.smul_def t x).symm))
    left_assoc := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold
      fun (a b x : ℂ) ↦ mul_assoc a b x))
    actRight_one := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
      fun (x : ℂ) (t : ℝ) ↦ (congrArg (x * ·) (Complex.conj_ofReal t)).trans
        ((mul_comm x t).trans (Algebra.smul_def t x).symm)))
    right_assoc := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold'
      fun (x a b : ℂ) ↦ (congrArg (x * ·) (map_mul (starRingEnd ℂ) a b)).trans
        (mul_assoc x (conj a) (conj b)).symm))
    middle_assoc := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold
      fun (a x b : ℂ) ↦ mul_assoc a x (conj b))) }

/-- Over the complex numbers the tensor product of complex bimodules is not linear in the second
variable. -/
theorem not_whiskerLeft_smul :
    letI := complexLinear
    conjLine ◁ (Complex.I • 𝟙 (𝟙_ ComplexBimodule)) ≠
      Complex.I • 𝟙 (conjLine ⊗ 𝟙_ ComplexBimodule) := by
  intro h
  let _ := complexLinear
  have h₁ : conjLine ◁ (Complex.I • 𝟙 (𝟙_ ComplexBimodule)) ≫ (ρ_ conjLine).hom =
      Complex.I • (ρ_ conjLine).hom := by
    rw [h, Linear.smul_comp, Category.id_comp]
  have h₂ (f : 𝟙_ ComplexBimodule ⟶ 𝟙_ ComplexBimodule) :
      Bimod.tensorπ conjLine (Bimod.regular complexAlgebra) ≫
        Bimod.Hom.hom (conjLine ◁ f ≫ (ρ_ conjLine).hom) =
      conjLine.X ◁ Bimod.Hom.hom f ≫ conjLine.actRight :=
    (Bimod.tensorπ_whiskerLeft_hom_assoc conjLine f _).trans
      (congrArg (_ ≫ ·) (Bimod.tensorπ_rightUnitor_hom conjLine))
  have h₃ : Bimod.tensorπ conjLine (Bimod.regular complexAlgebra) ≫
      Bimod.Hom.hom (Complex.I • (ρ_ conjLine).hom) =
      conjLine.actRight ≫ Bimod.Hom.hom (leftMul conjLine Complex.I) :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Bimod.tensorπ_rightUnitor_hom conjLine))
  have h₄ := congrArg (fun f ↦ f.hom.hom ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)))
    ((h₂ _).symm.trans ((congrArg (fun f ↦ Bimod.tensorπ conjLine (Bimod.regular complexAlgebra) ≫
      Bimod.Hom.hom f) h₁).trans h₃))
  have h₅ : (1 : ℂ) * conj (Complex.I * 1) = Complex.I * (1 * conj 1) := h₄
  simp [neg_eq_iff_add_eq_zero] at h₅

/-- Over the complex numbers the tensor product of complex bimodules is not bilinear. -/
theorem not_isRightExactBilinear_complexLinear :
    letI := complexLinear
    ¬ IsRightExactBilinear ℂ (curriedTensor ComplexBimodule) := by
  let _ := complexLinear
  intro h
  have := (h.1 conjLine).2.1
  exact not_whiskerLeft_smul ((((curriedTensor ComplexBimodule).obj conjLine).map_smul _ _).trans
    (congrArg (Complex.I • ·) (((curriedTensor ComplexBimodule).obj conjLine).map_id _)))

end ComparisonTheorems.MonoidalBimodule
