/-
The squared norm and the global dimension from a natural isomorphism with the double dual.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.SatakeTheory.Existence.SimpleTransformations
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.TensorCat.PivotalStructure

/-!
# The squared norm from a natural isomorphism with the double dual

Drinfeld, Gelaki, Nikshych and Ostrik compute the squared norms of the simple objects of a fusion
category, and its global dimension, with a natural isomorphism `ψ` between the identity functor and
the double dual.  They note that `ψ` exists in every fusion category and is given by its values on
the simple objects.  `TensorCat.squaredNorm` and `TensorCat.globalDim` are defined with one
isomorphism for each simple object; they are the numbers of the source.

* `Checks.SquaredNorm.existsUnique_natIso`: `ψ` is given by its values on the simple objects.
* `Checks.SquaredNorm.nonempty_natIso`: `ψ` exists.
* `Checks.SquaredNorm.globalDim_eq_finsum`: the global dimension computed with `ψ`.
-/

universe w v u

namespace Checks.SquaredNorm

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

include k

/-- In a fusion category there is exactly one natural isomorphism from the identity functor to the
double dual with given values on representatives of the simple objects. -/
theorem existsUnique_natIso (ψ : ∀ a : TensorCat.SimpleClass C, a.out ≅ (((a.out)ᘁ : C)ᘁ : C)) :
    ∃! η : 𝟭 C ≅ doubleDualFunctor C, ∀ a : TensorCat.SimpleClass C, η.app a.out = ψ a := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : (doubleDualFunctor C).Additive := ⟨fun {_ _ f g} ↦ by
    simp only [doubleDualFunctor, rightAdjointMate_add]; rfl⟩
  have : (doubleDualFunctor C).Linear k := ⟨fun f r ↦ by
    simp only [doubleDualFunctor, rightAdjointMate_smul]; rfl⟩
  obtain ⟨η, hη⟩ := SatakeTheory.exists_natIso_of_simple (k := k) (F := 𝟭 C)
    (G := doubleDualFunctor C) ψ (fun a r ↦ by
      rw [Functor.id_map, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
        Linear.smul_comp]
      exact congrArg (r • ·) ((Category.id_comp (ψ a).hom).trans (Category.comp_id _).symm))
  refine ⟨η, hη, fun η' h ↦ Iso.ext (Ocneanu.natTrans_ext_of_app_out k fun a ↦ ?_)⟩
  exact congr(Iso.hom $((h a).trans (hη a).symm))

/-- Every fusion category has a natural isomorphism from the identity functor to the double
dual. -/
theorem nonempty_natIso : Nonempty (𝟭 C ≅ doubleDualFunctor C) :=
  let ⟨η, _⟩ := existsUnique_natIso k fun a : TensorCat.SimpleClass C ↦
    (nonempty_iso_rightDual_rightDual k a.out).some
  ⟨η⟩

/-- The global dimension of a fusion category is the sum of the squared norms of the simple objects
computed with one natural isomorphism from the identity functor to the double dual. -/
theorem globalDim_eq_finsum (ψ : 𝟭 C ≅ doubleDualFunctor C) :
    globalDim k C = ∑ᶠ a : TensorCat.SimpleClass C, squaredNormOf (X := a.out) k (ψ.app a.out) := by
  rw [TensorCat.globalDim_eq_finsum]
  exact finsum_congr fun a ↦ squaredNorm_eq_squaredNormOf k a.out (ψ.app a.out)

end Checks.SquaredNorm
