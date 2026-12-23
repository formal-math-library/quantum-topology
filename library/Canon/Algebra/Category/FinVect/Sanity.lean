import Canon.Algebra.Category.FinVect
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for the tensor category of finite-dimensional vector spaces

The objects of `FinVect F` are exactly the finite-dimensional vector spaces over `F`, its
morphisms are exactly the linear maps with the usual identities and composition, and its tensor
product and unit are those of vector spaces.  The coordinate spaces `F ^ n` are objects, the
space of finitely supported sequences is not the space of any object, and dimensions of tensor
products are computed.
-/

namespace FinVect

universe u

open CategoryTheory MonoidalCategory

variable (F : Type u) [Field F]

/-- Every object is a finite-dimensional vector space. -/
theorem finiteDimensional (V : FinVect F) : FiniteDimensional F V :=
  inferInstance

/-- Every finite-dimensional vector space is the space of an object. -/
theorem coe_of (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    ((FGModuleCat.of F V : FinVect F) : Type u) = V :=
  rfl

/-- The morphisms from `V` to `W` are exactly the linear maps `V → W`. -/
theorem bijective_hom (V W : FinVect F) :
    Function.Bijective fun f : V ⟶ W => (f.hom.hom : V →ₗ[F] W) := by
  refine ⟨fun f g h => ObjectProperty.hom_ext _ (ModuleCat.hom_ext h), fun l => ?_⟩
  exact ⟨ObjectProperty.homMk (ModuleCat.ofHom l), rfl⟩

/-- The identity morphism is the identity map. -/
theorem hom_id (V : FinVect F) : ((𝟙 V : V ⟶ V).hom.hom : V →ₗ[F] V) = LinearMap.id :=
  rfl

/-- Composition of morphisms is composition of linear maps. -/
theorem hom_comp {U V W : FinVect F} (f : U ⟶ V) (g : V ⟶ W) :
    ((f ≫ g).hom.hom : U →ₗ[F] W) = g.hom.hom ∘ₗ f.hom.hom :=
  rfl

/-- The unit object is the field itself. -/
theorem coe_tensorUnit : ((𝟙_ (FinVect F) : FinVect F) : Type u) = F :=
  rfl

/-- The tensor product of two objects is the tensor product of vector spaces. -/
theorem coe_tensorObj (V W : FinVect F) :
    ((V ⊗ W : FinVect F) : Type u) = TensorProduct F V W :=
  rfl

/-- The tensor product of two morphisms is the tensor product of linear maps. -/
theorem hom_tensorHom {V V' W W' : FinVect F} (f : V ⟶ W) (g : V' ⟶ W') :
    ((f ⊗ₘ g).hom.hom : TensorProduct F V V' →ₗ[F] TensorProduct F W W') =
      TensorProduct.map f.hom.hom g.hom.hom :=
  rfl

/-- The unit object has dimension one. -/
theorem finrank_tensorUnit : Module.finrank F (𝟙_ (FinVect F) : FinVect F) = 1 :=
  Module.finrank_self F

/-- The dimension of a tensor product is the product of the dimensions. -/
theorem finrank_tensorObj (V W : FinVect F) :
    Module.finrank F (V ⊗ W : FinVect F) = Module.finrank F V * Module.finrank F W :=
  Module.finrank_tensorProduct

/-- The coordinate space `F ^ n` is an object of dimension `n`. -/
theorem finrank_of_fin_fun (n : ℕ) :
    Module.finrank F (FGModuleCat.of F (Fin n → F) : FinVect F) = n :=
  Module.finrank_fin_fun F

/-- The tensor product of the coordinate spaces `F ^ 2` and `F ^ 3` has dimension six. -/
theorem finrank_tensorObj_two_three :
    Module.finrank F ((FGModuleCat.of F (Fin 2 → F) : FinVect F) ⊗
      (FGModuleCat.of F (Fin 3 → F) : FinVect F) : FinVect F) = 6 := by
  rw [finrank_tensorObj, finrank_of_fin_fun, finrank_of_fin_fun]

/-- The space of finitely supported sequences, which has infinite dimension, is not isomorphic
to the space of any object. -/
theorem not_nonempty_linearEquiv_finsupp (V : FinVect F) : ¬Nonempty (V ≃ₗ[F] (ℕ →₀ F)) := by
  rintro ⟨e⟩
  have h : FiniteDimensional F (ℕ →₀ F) := e.finiteDimensional
  have hli := (Finsupp.basisSingleOne (R := F) (ι := ℕ)).linearIndependent
  have hfin : Finite ℕ := hli.finite
  exact not_finite ℕ

end FinVect
