import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Functions on finite sets

The functions on a set with values in a commutative semiring `R` are a commutative algebra in the
category of `R`-modules. On finite sets they are dual to themselves, and the functions on a product
are the tensor product of the functions.

For `R = ℕ` the functions on a finite set `X` are the ranks of the vector bundles on `X`.

## Main definitions

* `ComplementaryLemmas.Spectral.TwoVector.functions`: the module of functions, a commutative algebra.
* `ComplementaryLemmas.Spectral.TwoVector.pullback`: the pullback of functions along a map.
* `ComplementaryLemmas.Spectral.TwoVector.ofFunction`: a function as a map from the scalars.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct MonObj

noncomputable section

namespace ComplementaryLemmas.Spectral.TwoVector

variable (R : Type u) [CommSemiring R]

/-- The functions on a set with values in `R`. -/
def functions (X : Type u) : SemimoduleCat.{u} R := .of R (X → R)

variable {R} {X Y P : Type u}

instance : MonObj (functions R X) where
  one := SemimoduleCat.ofHom (Algebra.linearMap R (X → R))
  mul := SemimoduleCat.ofHom (LinearMap.mul' R (X → R))
  one_mul := by
    ext : 1
    refine TensorProduct.ext' fun r f => ?_
    exact (Algebra.smul_def (A := X → R) r f).symm
  mul_one := by
    ext : 1
    refine TensorProduct.ext' fun f r => ?_
    exact (Algebra.commutes (A := X → R) r f).symm.trans (Algebra.smul_def (A := X → R) r f).symm
  mul_assoc := by
    ext : 1
    refine TensorProduct.ext_threefold fun f g h => ?_
    exact _root_.mul_assoc (G := X → R) f g h

instance : IsCommMonObj (functions R X) where
  mul_comm := by
    ext : 1
    refine TensorProduct.ext' fun f g => ?_
    exact _root_.mul_comm (G := X → R) g f

/-- The pullback of functions. -/
def pullback (f : X → Y) : functions R Y ⟶ functions R X :=
  SemimoduleCat.ofHom (LinearMap.funLeft R R f)

instance (f : X → Y) : IsMonHom (pullback (R := R) f) where
  one_hom := by
    ext : 1
    refine LinearMap.ext_ring ?_
    rfl
  mul_hom := by
    ext : 1
    refine TensorProduct.ext' fun g h => ?_
    rfl

/-- The functions on a product of finite sets are the tensor product of the functions. -/
theorem isIso_exterior [Finite Y] {p : P → X} {q : P → Y}
    (h : Function.Bijective fun z => (p z, q z)) :
    IsIso ((pullback (R := R) p ⊗ₘ pullback q) ≫ μ) := by
  classical
  have := Fintype.ofFinite Y
  let e := Equiv.ofBijective _ h
  let E : (Y → X → R) ≃ₗ[R] (P → R) :=
    { toFun F z := F (q z) (p z)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f y x := f (e.symm (x, y))
      left_inv F := by
        funext y x
        have h := e.apply_symm_apply (x, y)
        exact congrArg₂ F (congrArg Prod.snd h) (congrArg Prod.fst h)
      right_inv f := funext fun z => congrArg f (e.symm_apply_apply z) }
  have : (pullback (R := R) p ⊗ₘ pullback q) ≫ μ =
      ((TensorProduct.piScalarRight R R (X → R) Y).trans E).toModuleIsoₛ.hom := by
    ext : 1
    refine TensorProduct.ext' fun f g => funext fun z => ?_
    have h := TensorProduct.piScalarRightHom_tmul R R (X → R) Y f g
    exact (mul_comm (f (p z)) (g (q z))).trans (congrFun (congrFun h (q z)) (p z)).symm
  rw [this]
  exact Iso.isIso_hom _

/-- The functions on a set with one element are the scalars. -/
theorem isIso_one [Unique X] : IsIso η[functions R X] := by
  have : η[functions R X] = (LinearEquiv.funUnique X R R).symm.toModuleIsoₛ.hom := by
    ext : 1
    exact LinearMap.ext_ring rfl
  rw [this]
  exact Iso.isIso_hom _

/-- A function as a map from the scalars. -/
def ofFunction (f : X → R) : 𝟙_ (SemimoduleCat.{u} R) ⟶ functions R X :=
  SemimoduleCat.ofHom (LinearMap.toSpanSingleton R (X → R) f)

/-- Different functions give different maps. -/
theorem ofFunction_injective : Function.Injective (ofFunction (R := R) (X := X)) := fun f g h => by
  have := congrArg (fun φ : 𝟙_ (SemimoduleCat.{u} R) ⟶ functions R X => φ.hom (1 : R)) h
  exact (one_smul R f).symm.trans (this.trans (one_smul R g))

/-- Every map from the scalars is given by a function. -/
theorem ofFunction_surjective : Function.Surjective (ofFunction (R := R) (X := X)) := fun φ => by
  refine ⟨φ.hom (1 : R), ?_⟩
  ext : 1
  exact LinearMap.ext_ring (one_smul R _)

/-- The constant function `1` is the unit. -/
theorem ofFunction_one : ofFunction (1 : X → R) = η := by
  ext : 1
  exact LinearMap.ext_ring ((one_smul R _).trans (map_one (algebraMap R (X → R))).symm)

/-- The product of functions is the product of the algebra. -/
theorem ofFunction_mul (f g : X → R) :
    ofFunction (f * g) = (λ_ _).inv ≫ (ofFunction f ⊗ₘ ofFunction g) ≫ μ := by
  ext : 1
  refine LinearMap.ext_ring ((one_smul R _).trans ?_)
  exact (congrArg₂ (· * ·) (one_smul R f) (one_smul R g)).symm

/-- Composites of functions are pullbacks. -/
theorem ofFunction_comp (f : X → Y) (g : Y → R) :
    ofFunction (g ∘ f) = ofFunction g ≫ pullback f := by
  ext : 1
  exact LinearMap.ext_ring rfl

section Duality

variable [Fintype X] [DecidableEq X]

variable (R X) in
/-- The diagonal of a finite set, as a tensor. -/
def diagonal : (X → R) ⊗[R] (X → R) := ∑ x, Pi.single x 1 ⊗ₜ Pi.single x 1

/-- The diagonal and the scalar product satisfy the first triangle identity. -/
theorem rTensor_diagonal (f : X → R) :
    (TensorProduct.lift (dotProductBilin R R)).rTensor (X → R)
      ((TensorProduct.assoc R _ _ _).symm (f ⊗ₜ[R] diagonal R X)) = (1 : R) ⊗ₜ[R] f := by
  simp only [diagonal, tmul_sum, map_sum, assoc_symm_tmul, LinearMap.rTensor_tmul, lift.tmul,
    dotProductBilin_apply_apply, dotProduct_single_one]
  conv_rhs => rw [← Finset.univ_sum_single f, tmul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_one (f x), ← smul_eq_mul, smul_tmul, ← Pi.single_smul, smul_eq_mul]

/-- The diagonal and the scalar product satisfy the second triangle identity. -/
theorem lTensor_diagonal (f : X → R) :
    (TensorProduct.lift (dotProductBilin R R)).lTensor (X → R)
      (TensorProduct.assoc R _ _ _ (diagonal R X ⊗ₜ[R] f)) = f ⊗ₜ[R] (1 : R) := by
  simp only [diagonal, sum_tmul, map_sum, assoc_tmul, LinearMap.lTensor_tmul, lift.tmul,
    dotProductBilin_apply_apply, single_one_dotProduct]
  conv_rhs => rw [← Finset.univ_sum_single f, sum_tmul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_one (f x), ← smul_eq_mul, ← smul_tmul, ← Pi.single_smul, smul_eq_mul]

/-- The functions on a finite set are dual to themselves, by the scalar product. -/
instance : ExactPairing (functions R X) (functions R X) where
  coevaluation' := SemimoduleCat.ofHom (LinearMap.toSpanSingleton R _ (diagonal R X))
  evaluation' := SemimoduleCat.ofHom (TensorProduct.lift (dotProductBilin R R))
  coevaluation_evaluation' := by
    ext : 1
    refine TensorProduct.ext (LinearMap.ext fun f => LinearMap.ext_ring ?_)
    exact (congrArg (fun t => (TensorProduct.lift (dotProductBilin R R)).rTensor (X → R)
      ((TensorProduct.assoc R _ _ _).symm (f ⊗ₜ[R] t))) (one_smul R (diagonal R X))).trans
        ((rTensor_diagonal f).trans (congrArg _ (one_smul R f).symm))
  evaluation_coevaluation' := by
    ext : 1
    refine TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun f => ?_))
    exact (congrArg (fun t => (TensorProduct.lift (dotProductBilin R R)).lTensor (X → R)
      (TensorProduct.assoc R _ _ _ (t ⊗ₜ[R] f))) (one_smul R (diagonal R X))).trans
        ((lTensor_diagonal f).trans (congrArg (· ⊗ₜ[R] (1 : R)) (one_smul R f).symm))

end Duality

end ComplementaryLemmas.Spectral.TwoVector
