import Canon.Lemmas.Links2.GroupFunctor.RestrictMonoidal
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Representations on finite projective modules

The representations of a group functor whose underlying module is finite and projective, over a
field the finite-dimensional ones, form a symmetric monoidal subcategory of all representations.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The representations of the group functor `G` on finite projective modules; over a field these
are the finite-dimensional representations. -/
def finiteRepresentations : ObjectProperty (Rep G) := fun V =>
  Module.Finite k V ∧ Module.Projective k V

instance : (finiteRepresentations G).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite k k), inferInstanceAs (Module.Projective k k)⟩
  prop_tensor V W hV hW :=
    have := hV.1
    have := hV.2
    have := hW.1
    have := hW.2
    ⟨inferInstanceAs (Module.Finite k (V ⊗[k] W)), inferInstanceAs (Module.Projective k (V ⊗[k] W))⟩

/-- The symmetric monoidal category of the representations of `G` on finite projective modules. -/
abbrev FinRep : Type (u + 1) := (finiteRepresentations G).FullSubcategory

end ComplementaryLemmas
