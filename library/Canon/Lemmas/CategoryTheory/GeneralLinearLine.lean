import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric
import Canon.Lemmas.PrTensor.IndCompletion
import Canon.PrTensor.IndCompletion
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.Coevaluation

/-!
# The rational line and commutative algebras of rational vector spaces

Computations for the general linear group scheme of the unit object `ℚ` of the
finite-dimensional rational vector spaces, whose dual is the linear dual `ℚ*`:

* the object `ℚ* ⊗ ℚ` is spanned by `id ⊗ 1`, and the morphism `δ = id ⊗ coev ⊗ id` sends
  `id ⊗ 1` to its tensor square, so that both relations between two morphisms `x`, `y` from
  `ℚ* ⊗ ℚ` to a commutative algebra compare the product of their values at `id ⊗ 1` with `1`;
* commutative rational algebras are commutative algebras of the category of rational vector
  spaces, and homomorphisms of algebras are the morphisms between them;
* the polynomials in two variables and the Laurent polynomials.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

namespace CategoryTheory.GeneralLinearLine

/-- The inclusion of the finite-dimensional rational vector spaces in all rational vector
spaces. -/
abbrev vecι : FGModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ := (ModuleCat.isFG ℚ).ι

/-- The inclusion of the finite-dimensional rational vector spaces exhibits the category of all
rational vector spaces as their ind-completion. -/
theorem isIndCompletion_vecι : PrTensor.IsIndCompletion vecι where
  full := inferInstanceAs (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).Full
  faithful := inferInstanceAs (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).Faithful
  isFinitelyPresentable_obj X := PrTensorLemmas.isFinitelyPresentable_of_finite ℚ X.obj
  hasFilteredColimits := inferInstance
  exists_isColimit Y := by
    obtain ⟨J, hJ, hJ', F, c, hc, h⟩ := PrTensorLemmas.exists_filtered_isColimit_fgModuleCat ℚ Y
    exact ⟨J, hJ, hJ', F, c, hc, ⟨CategoryTheory.eqToIso h⟩⟩

/-- The rational line, the unit object of the finite-dimensional rational vector spaces. -/
abbrev line : FGModuleCat.{0} ℚ := 𝟙_ (FGModuleCat.{0} ℚ)

/-- The coevaluation of the line sends `1` to `1 ⊗ id`. -/
theorem coevaluation_self :
    coevaluation ℚ ℚ 1 = (1 : ℚ) ⊗ₜ[ℚ] (LinearMap.id : Module.Dual ℚ ℚ) := by
  apply (TensorProduct.lid ℚ (Module.Dual ℚ ℚ)).injective
  rw [coevaluation_apply_one, map_sum]
  simp only [TensorProduct.lid_tmul]
  refine LinearMap.ext_ring ?_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, LinearMap.id_apply]
  have := (Module.Basis.ofVectorSpace ℚ ℚ).sum_repr 1
  simpa [mul_comm] using this

/-- The element `id ⊗ 1` of `ℚ* ⊗ ℚ`. -/
def idTmulOne : Module.Dual ℚ ℚ ⊗[ℚ] ℚ :=
  (LinearMap.id : Module.Dual ℚ ℚ) ⊗ₜ[ℚ] (1 : ℚ)

/-- Every element of `ℚ* ⊗ ℚ` is a multiple of `id ⊗ 1`, by its contraction. -/
theorem eq_contractLeft_smul (t : Module.Dual ℚ ℚ ⊗[ℚ] ℚ) :
    t = contractLeft ℚ ℚ t • idTmulOne := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ v =>
    have hφ : φ = φ 1 • (LinearMap.id : Module.Dual ℚ ℚ) := LinearMap.ext_ring (by simp)
    have hv : v = v • (1 : ℚ) := by simp
    rw [contractLeft_apply, idTmulOne]
    conv_lhs => rw [hφ, hv]
    rw [TensorProduct.smul_tmul_smul]
    congr 1
    conv_rhs => rw [hv, map_smul]
    simp [mul_comm]
  | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]

/-- A morphism out of `ℚ* ⊗ ℚ` is determined by its value at `id ⊗ 1`. -/
theorem hom_ext_line {M : ModuleCat.{0} ℚ} {f g : vecι.obj (lineᘁ ⊗ line) ⟶ M}
    (h : f.hom idTmulOne = g.hom idTmulOne) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  exact (congrArg f.hom (eq_contractLeft_smul t)).trans
    (((map_smul f.hom _ _).trans (congrArg (_ • ·) h)).trans
      ((map_smul g.hom _ _).symm.trans (congrArg g.hom (eq_contractLeft_smul t).symm)))

/-- The linear map `δ = id ⊗ coev ⊗ id` of the line sends `id ⊗ 1` to its tensor square. -/
theorem glComul_line_aux :
    ((TensorProduct.assoc ℚ (Module.Dual ℚ ℚ) ℚ (Module.Dual ℚ ℚ ⊗[ℚ] ℚ)).symm.toLinearMap ∘ₗ
      LinearMap.lTensor (Module.Dual ℚ ℚ)
        ((TensorProduct.assoc ℚ ℚ (Module.Dual ℚ ℚ) ℚ).toLinearMap ∘ₗ
          LinearMap.rTensor ℚ (coevaluation ℚ ℚ) ∘ₗ (TensorProduct.lid ℚ ℚ).symm.toLinearMap))
      idTmulOne = idTmulOne ⊗ₜ[ℚ] idTmulOne := by
  simp only [idTmulOne, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, coevaluation_self,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul]

/-- The morphism `δ` of the line sends `id ⊗ 1` to its tensor square. -/
theorem map_glComul_line :
    (vecι.map (glComul line)).hom idTmulOne = idTmulOne ⊗ₜ[ℚ] idTmulOne :=
  glComul_line_aux

/-- The first relation of the general linear group scheme of the line, at `id ⊗ 1`: the product
of the values of `x` and `y`. -/
theorem comul_mul_apply (B : CommMon (ModuleCat.{0} ℚ))
    (x y : vecι.obj (lineᘁ ⊗ line) ⟶ B.X) :
    (vecι.map (glComul line) ≫ Functor.OplaxMonoidal.δ vecι _ _ ≫ (x ⊗ₘ y) ≫
      μ[B.X]).hom idTmulOne = x.hom idTmulOne * y.hom idTmulOne := by
  change μ[B.X].hom ((x ⊗ₘ y).hom ((vecι.map (glComul line)).hom idTmulOne)) = _
  rw [map_glComul_line]
  rfl

/-- The second relation of the general linear group scheme of the line, at `id ⊗ 1`: the
product of the values of `x` and `y`. -/
theorem comul_braiding_mul_apply (B : CommMon (ModuleCat.{0} ℚ))
    (x y : vecι.obj (lineᘁ ⊗ line) ⟶ B.X) :
    (vecι.map (glComul line ≫ (β_ _ _).hom) ≫ Functor.OplaxMonoidal.δ vecι _ _ ≫ (x ⊗ₘ y) ≫
      μ[B.X]).hom idTmulOne = x.hom idTmulOne * y.hom idTmulOne := by
  change μ[B.X].hom ((x ⊗ₘ y).hom
    ((β_ (vecι.obj (lineᘁ ⊗ line)) (vecι.obj (lineᘁ ⊗ line))).hom.hom
      ((vecι.map (glComul line)).hom idTmulOne))) = _
  rw [map_glComul_line]
  rfl

/-- The evaluation of the line followed by the unit of a commutative algebra sends `id ⊗ 1` to
`1`. -/
theorem evaluation_one_apply (B : CommMon (ModuleCat.{0} ℚ)) :
    (vecι.map (ε_ line lineᘁ) ≫ Functor.OplaxMonoidal.η vecι ≫ η[B.X]).hom idTmulOne =
      (1 : B.X) := by
  change η[B.X].hom (contractLeft ℚ ℚ idTmulOne) = η[B.X].hom 1
  rw [idTmulOne, contractLeft_apply, LinearMap.id_apply]

/-- A morphism of commutative algebras of the category of rational vector spaces preserves
products. -/
theorem hom_mul {A B : CommMon (ModuleCat.{0} ℚ)} (ψ : A ⟶ B) (p q : A.X) :
    ψ.hom.hom.hom (p * q) = ψ.hom.hom.hom p * ψ.hom.hom.hom q :=
  congrArg (fun f => f.hom (p ⊗ₜ[ℚ] q)) (IsMonHom.mul_hom ψ.hom.hom)

/-- A morphism of commutative algebras of the category of rational vector spaces preserves
`1`. -/
theorem hom_one {A B : CommMon (ModuleCat.{0} ℚ)} (ψ : A ⟶ B) :
    ψ.hom.hom.hom (1 : A.X) = 1 :=
  congrArg (fun f => f.hom (1 : ℚ)) (IsMonHom.one_hom ψ.hom.hom)

/-- The commutative ring of a commutative algebra of the category of rational vector spaces. -/
abbrev commRingOfCommMon (B : CommMon (ModuleCat.{0} ℚ)) : CommRing B.X :=
  { (inferInstance : Ring B.X) with
    mul_comm := fun a b => congrArg (fun f => f.hom (b ⊗ₜ[ℚ] a)) (IsCommMonObj.mul_comm B.X) }

/-- A commutative rational algebra as a commutative algebra of the category of rational vector
spaces. -/
abbrev ofAlgebra (A : Type) [CommRing A] [Algebra ℚ A] : CommMon (ModuleCat.{0} ℚ) :=
  letI : MonObj (ModuleCat.of ℚ A) :=
    ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ A)
  letI : IsCommMonObj (ModuleCat.of ℚ A) :=
    ⟨ModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm b a)⟩
  ⟨ModuleCat.of ℚ A⟩

/-- A homomorphism of rational algebras as a morphism of commutative algebras of the category of
rational vector spaces. -/
def homOfAlgHom {A : Type} [CommRing A] [Algebra ℚ A] (B : CommMon (ModuleCat.{0} ℚ))
    (f : A →ₐ[ℚ] B.X) : ofAlgebra A ⟶ B :=
  CommMon.homMk (Mon.Hom.mk' (ModuleCat.ofHom f.toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change f (algebraMap ℚ A 1) = η[B.X].hom 1
      rw [map_one, map_one]
      rfl)))
    (ModuleCat.hom_ext (TensorProduct.ext' fun p q => map_mul f p q)))

/-- A morphism of commutative algebras of the category of rational vector spaces as a
homomorphism of rational algebras. -/
def algHomOfHom {A : Type} [CommRing A] [Algebra ℚ A] (B : CommMon (ModuleCat.{0} ℚ))
    (g : ofAlgebra A ⟶ B) : A →ₐ[ℚ] B.X :=
  AlgHom.ofLinearMap g.hom.hom.hom
    (by
      have h := congrArg (fun f => f.hom (1 : ℚ)) (IsMonHom.one_hom g.hom.hom)
      change g.hom.hom.hom (algebraMap ℚ A 1) = η[B.X].hom 1 at h
      rw [map_one] at h
      exact h)
    (fun p q => congrArg (fun f => f.hom (p ⊗ₜ[ℚ] q)) (IsMonHom.mul_hom g.hom.hom))

/-- Two morphisms of commutative algebras with the same homomorphism of algebras are equal. -/
theorem hom_ext_of_algHomOfHom {A : Type} [CommRing A] [Algebra ℚ A]
    {B : CommMon (ModuleCat.{0} ℚ)} {g g' : ofAlgebra A ⟶ B}
    (h : algHomOfHom B g = algHomOfHom B g') : g = g' := by
  ext1
  exact ModuleCat.hom_ext (congrArg AlgHom.toLinearMap h)

/-- A homomorphism of commutative rational algebras as a morphism of commutative algebras of
the category of rational vector spaces. -/
def mapOfAlgHom {A A' : Type} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A']
    (f : A →ₐ[ℚ] A') : ofAlgebra A ⟶ ofAlgebra A' :=
  CommMon.homMk (Mon.Hom.mk' (ModuleCat.ofHom f.toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change f (algebraMap ℚ A 1) = algebraMap ℚ A' 1
      rw [map_one, map_one, map_one])))
    (ModuleCat.hom_ext (TensorProduct.ext' fun p q => map_mul f p q)))

/-- The homomorphism of algebras from the polynomials in two variables to a commutative algebra
that sends the variables to `a` and `b`. -/
def polyLift (B : CommMon (ModuleCat.{0} ℚ)) (a b : B.X) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] B.X :=
  letI := commRingOfCommMon B
  MvPolynomial.aeval ![a, b]

theorem polyLift_X_zero (B : CommMon (ModuleCat.{0} ℚ)) (a b : B.X) :
    polyLift B a b (MvPolynomial.X 0) = a := by
  let _ := commRingOfCommMon B
  exact (MvPolynomial.aeval_X _ _).trans rfl

theorem polyLift_X_one (B : CommMon (ModuleCat.{0} ℚ)) (a b : B.X) :
    polyLift B a b (MvPolynomial.X 1) = b := by
  let _ := commRingOfCommMon B
  exact (MvPolynomial.aeval_X _ _).trans rfl

/-- The morphism from `ℚ* ⊗ ℚ` to a rational vector space with value `p` at `id ⊗ 1`. -/
def entry {M : ModuleCat.{0} ℚ} (p : M) : vecι.obj (lineᘁ ⊗ line) ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M p ∘ₗ contractLeft ℚ ℚ)

theorem entry_apply {M : ModuleCat.{0} ℚ} (p : M) : (entry p).hom idTmulOne = p := by
  change contractLeft ℚ ℚ idTmulOne • p = p
  rw [idTmulOne, contractLeft_apply, LinearMap.id_apply, one_smul]

open LaurentPolynomial

/-- The homomorphism from the polynomials in `X₀`, `X₁` to the Laurent polynomials with
`X₀ ↦ T` and `X₁ ↦ T⁻¹`. -/
def polyToLaurent : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[T;T⁻¹] :=
  MvPolynomial.aeval ![T 1, T (-1)]

theorem polyToLaurent_X_zero : polyToLaurent (MvPolynomial.X 0) = T 1 :=
  MvPolynomial.aeval_X _ _

theorem polyToLaurent_X_one : polyToLaurent (MvPolynomial.X 1) = T (-1) :=
  MvPolynomial.aeval_X _ _

/-- The square of `T` is not `1` in the Laurent polynomials. -/
theorem T_one_mul_T_one_ne_one : (T 1 * T 1 : ℚ[T;T⁻¹]) ≠ 1 := fun e => by
  rw [← T_add, ← T_zero] at e
  unfold T at e
  exact absurd ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 e) (by decide)

/-- A morphism of commutative algebras to `ℚ` does not vanish at an invertible element. -/
theorem hom_apply_ne_zero_of_mul_eq_one {A : CommMon (ModuleCat.{0} ℚ)} (ψ : A ⟶ ofAlgebra ℚ)
    {p q : A.X} (h : p * q = 1) : ψ.hom.hom.hom p ≠ 0 := by
  intro hp
  have h1 : ψ.hom.hom.hom p * ψ.hom.hom.hom q = (1 : ℚ) :=
    (hom_mul ψ p q).symm.trans ((congrArg ψ.hom.hom.hom h).trans (hom_one ψ))
  have h0 : ψ.hom.hom.hom p * ψ.hom.hom.hom q = (0 : ℚ) :=
    (congrArg (· * ψ.hom.hom.hom q) hp).trans (zero_mul (ψ.hom.hom.hom q : ℚ))
  exact (zero_ne_one : (0 : ℚ) ≠ 1) (h0.symm.trans h1)

/-- The Laurent polynomials are not a finite-dimensional rational vector space. -/
theorem not_finite_laurentPolynomial : ¬ Module.Finite ℚ ℚ[T;T⁻¹] := fun _ =>
  Polynomial.not_finite (R := ℚ) (Module.Finite.of_injective
    (Polynomial.toLaurentAlg (R := ℚ)).toLinearMap Polynomial.toLaurent_injective)

end CategoryTheory.GeneralLinearLine

end
