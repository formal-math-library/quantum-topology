/-
The filtered diagrams in a linear category form a linear category.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.IndCompletion
import Canon.Lemmas.FoamCategories.Indization.Linear
import Mathlib.Algebra.Module.TransferInstance

/-!
# Linear combinations of morphisms of filtered diagrams

* `CategoryTheory.IndDiagram.preadditive`, `CategoryTheory.IndDiagram.linear`.
* `CategoryTheory.IndDiagram.additive_embed`, `CategoryTheory.IndDiagram.linear_embed`: the objects
  of `M` form a linear subcategory.
-/

universe v u w

namespace CategoryTheory.IndDiagram

open FoamCat.Indization

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

variable {M : Type u} [Category.{v} M] [Preadditive M]

/-- The filtered diagrams in a preadditive category form a preadditive category. -/
noncomputable instance preadditive : Preadditive (IndDiagram M) :=
  .ofFullyFaithful (.ofFullyFaithful toInd)

instance additive_toInd : (toInd (M := M)).Additive :=
  (Functor.FullyFaithful.ofFullyFaithful toInd).additive_ofFullyFaithful

instance additive_embed : (embed (M := M)).Additive :=
  have := yoneda_additive (A := M)
  have : (embed ⋙ toInd (M := M)).Additive := Functor.additive_of_iso embedCompToInd.symm
  Functor.additive_of_comp_faithful embed toInd

variable {k : Type w} [CommRing k] [Linear k M]

/-- The filtered diagrams in a linear category form a linear category. -/
noncomputable instance linear : Linear k (IndDiagram M) where
  homModule X Y := (Functor.FullyFaithful.ofFullyFaithful toInd).homEquiv.module k
  smul_comp X Y Z r f g := toInd.map_injective (by simp [Equiv.smul_def])
  comp_smul X Y Z f r g := toInd.map_injective (by simp [Equiv.smul_def])

instance linear_toInd : (toInd (M := M)).Linear k where
  map_smul f r := by simp [Equiv.smul_def]

instance linear_embed : (embed (M := M)).Linear k where
  map_smul {m n} f r := toInd.map_injective (by
    have := yoneda_linear (k := k) (A := M)
    have : (embed ⋙ toInd (M := M)).Linear k := Functor.linear_of_iso k embedCompToInd.symm
    rw [toInd.map_smul]
    exact (embed ⋙ toInd).map_smul r f)

end CategoryTheory.IndDiagram
