import Canon.CategoryTheory.Monoidal.CentralFunctor
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.RepresentationTheory.RegularAlgebra
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite-dimensional representations as a category over themselves

The category of finite-dimensional representations of a group is braided, so its identity
functor is a central functor to itself.  This file records that central functor, that the
category is idempotent complete, and the dimensions of the unit, of a tensor product and of the
regular algebra, with the fact that isomorphic representations have the same dimension.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Rep.FinDim

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The identity of the category of finite-dimensional representations of `G` as a central
functor to itself: the functor to the centre that takes the braidings as half-braidings. -/
noncomputable def selfCentral :
    BraidedCategory.CentralFunctor (Rep.FinDim k G) (Rep.FinDim k G) where
  toCenter := Center.ofBraided (Rep.FinDim k G)
  braided :=
    { braided := fun X Y => Center.ext _ _
        (show 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) by
          rw [Category.id_comp, Category.comp_id]) }

theorem selfCentral_toCenter_obj_fst (X : Rep.FinDim k G) :
    ((selfCentral k G).toCenter.obj X).1 = X :=
  rfl

/-- The finite-dimensional representations of a group over a field are idempotent complete. -/
instance isIdempotentComplete : IsIdempotentComplete (Rep.FinDim k G) :=
  Idempotents.Equivalence.isIdempotentComplete (Rep.FinDim.fdRepEquivalence k G)
    ((Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).mpr
      fun _ _ _ => inferInstance)

variable {k G}

/-- Isomorphic finite-dimensional representations have the same dimension. -/
theorem finrank_eq_of_iso {X Y : Rep.FinDim k G} (e : X ≅ Y) :
    Module.finrank k X.obj.V = Module.finrank k Y.obj.V :=
  LinearEquiv.finrank_eq
    (((Rep.finiteDimensional k G).ι ⋙ forget₂ (Rep k G) (ModuleCat k)).mapIso e).toLinearEquiv

variable (k G)

/-- The unit representation has dimension `1`. -/
theorem finrank_tensorUnit : Module.finrank k (𝟙_ (Rep.FinDim k G)).obj.V = 1 :=
  Module.finrank_self k

variable {k G}

/-- The dimension of a tensor product of representations is the product of the dimensions. -/
theorem finrank_tensorObj (X Y : Rep.FinDim k G) :
    Module.finrank k (X ⊗ Y).obj.V = Module.finrank k X.obj.V * Module.finrank k Y.obj.V :=
  Module.finrank_tensorProduct

variable (k G)

/-- The regular algebra of a finite group has dimension the order of the group. -/
theorem finrank_regularAlgebra [Fintype G] :
    Module.finrank k (Rep.regularAlgebra k G).X.V = Fintype.card G :=
  Module.finrank_fintype_fun_eq_card k

end Rep.FinDim
