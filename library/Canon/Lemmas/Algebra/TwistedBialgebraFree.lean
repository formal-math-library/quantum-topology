import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.Algebra.DualNumberGrading
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A bialgebra that is neither commutative nor cocommutative

The free algebra on two generators `g` and `y`, with `g` group-like and `y` skew primitive,
`Δ g = g ⊗ g` and `Δ y = y ⊗ 1 + g ⊗ y`, is a bialgebra. With the trivial grading and `q = 1` it
is a twisted bialgebra; it is an example in which the order of the factors of products and
coproducts matters.
-/

noncomputable section

open scoped TensorProduct

namespace FreeAlgebra

variable (R : Type*) [CommRing R]

/-- The comultiplication with `true` group-like and `false` skew primitive. -/
def skewPrimitiveComul :
    FreeAlgebra R Bool →ₐ[R] FreeAlgebra R Bool ⊗[R] FreeAlgebra R Bool :=
  lift R fun i => cond i (ι R true ⊗ₜ[R] ι R true)
    (ι R false ⊗ₜ[R] 1 + ι R true ⊗ₜ[R] ι R false)

/-- The value on the group-like generator. -/
theorem skewPrimitiveComul_true :
    skewPrimitiveComul R (ι R true) = ι R true ⊗ₜ[R] ι R true :=
  lift_ι_apply _ _

/-- The value on the skew primitive generator. -/
theorem skewPrimitiveComul_false :
    skewPrimitiveComul R (ι R false) = ι R false ⊗ₜ[R] 1 + ι R true ⊗ₜ[R] ι R false :=
  lift_ι_apply _ _

/-- The comultiplication is coassociative. -/
theorem skewPrimitiveComul_coassoc :
    (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
        (skewPrimitiveComul R).toLinearMap.rTensor (FreeAlgebra R Bool) ∘ₗ
          (skewPrimitiveComul R).toLinearMap =
      (skewPrimitiveComul R).toLinearMap.lTensor (FreeAlgebra R Bool) ∘ₗ
        (skewPrimitiveComul R).toLinearMap := by
  have h : ((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map (skewPrimitiveComul R) (AlgHom.id R _)).comp
          (skewPrimitiveComul R))) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (skewPrimitiveComul R)).comp
        (skewPrimitiveComul R) := by
    refine hom_ext (funext fun i => ?_)
    cases i <;>
      simp [skewPrimitiveComul_true, skewPrimitiveComul_false, TensorProduct.add_tmul,
        TensorProduct.tmul_add, Algebra.TensorProduct.one_def, add_assoc]
  exact congrArg AlgHom.toLinearMap h

/-- The counit, `1` on the group-like and `0` on the skew primitive generator. -/
def skewPrimitiveCounit : FreeAlgebra R Bool →ₐ[R] R :=
  lift R fun i => cond i 1 0

attribute [local instance] GradedAlgebra.trivial

/-- With the trivial grading this is a twisted bialgebra for `q = 1`. -/
theorem isTwistedBialgebra_skewPrimitiveComul :
    IsTwistedBialgebra (1 : Rˣ) (0 : Unit →+ Unit →+ ℤ)
      (fun _ : Unit => (⊤ : Submodule R (FreeAlgebra R Bool)))
      (skewPrimitiveComul R).toLinearMap where
  coassoc := skewPrimitiveComul_coassoc R
  comul_mem ν x _ := GradedAlgebra.mem_iSup_range_trivial ν _
  comul_one := by simp [Algebra.TensorProduct.one_def]
  comul_mul x y := by
    rw [TwistedBialgebra.mul_eq_mul_of_eq_one]
    exact map_mul (skewPrimitiveComul R) x y
  exists_counit := by
    refine ⟨skewPrimitiveCounit R, fun ν x hν _ => absurd rfl hν, ?_, ?_⟩
    · have h : (Algebra.TensorProduct.map (skewPrimitiveCounit R) (AlgHom.id R _)).comp
          (skewPrimitiveComul R) = Algebra.TensorProduct.includeRight := by
        refine hom_ext (funext fun i => ?_)
        cases i <;>
          simp [skewPrimitiveComul_true, skewPrimitiveComul_false, skewPrimitiveCounit]
      exact congrArg AlgHom.toLinearMap h
    · have h : (Algebra.TensorProduct.map (AlgHom.id R _) (skewPrimitiveCounit R)).comp
          (skewPrimitiveComul R) = Algebra.TensorProduct.includeLeft := by
        refine hom_ext (funext fun i => ?_)
        cases i <;>
          simp [skewPrimitiveComul_true, skewPrimitiveComul_false, skewPrimitiveCounit]
      exact congrArg AlgHom.toLinearMap h

/-- The two generators do not commute. -/
theorem ι_mul_ι_ne [Nontrivial R] :
    ι R true * ι R false ≠ ι R false * ι R true := fun e => by
  have h := congrArg (lift R fun i : Bool => cond i (!![(1 : R), 0; 0, 0]) !![0, 1; 0, 0]) e
  simp at h

/-- The comultiplication is not cocommutative. -/
theorem comm_skewPrimitiveComul_ne [Nontrivial R] :
    TensorProduct.comm R _ _ (skewPrimitiveComul R (ι R false)) ≠
      skewPrimitiveComul R (ι R false) := fun e => by
  have h := congrArg (LinearMap.mul' R R ∘ₗ TensorProduct.map
    (lift R fun _ : Bool => (0 : R)).toLinearMap
    (lift R fun i : Bool => cond i (0 : R) 1).toLinearMap) e
  simp [skewPrimitiveComul_false] at h

end FreeAlgebra

end
