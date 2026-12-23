import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Wedge sums of finite pointed sets

The set with the base point alone is a zero object of the category of finite pointed sets, and the
wedge sum of two finite pointed sets is their coproduct.

## Main results

* `ComplementaryLemmas.Families.isZero_of_zero`: the zero object.
* `ComplementaryLemmas.Families.hasFiniteCoproducts_finPointed`: the finite coproducts.
-/

open CategoryTheory Limits

namespace ComplementaryLemmas.Families

variable {a b : FinPointed}

/-- A map of finite pointed sets is given by its values away from the base point. -/
theorem pointedHom_ext {f g : a ⟶ b}
    (h : ∀ i : Fin a, f.hom.toFun (some i) = g.hom.toFun (some i)) : f = g := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  obtain _ | i := o
  · exact f.hom.map_point.trans g.hom.map_point.symm
  · exact h i

/-- The pointed set with one element is a zero object. -/
theorem isZero_of_zero : IsZero (FinPointed.of 0) where
  unique_to _ := ⟨⟨⟨FinPointed.ofPartial fun i => i.elim0⟩,
    fun _ => pointedHom_ext fun i => i.elim0⟩⟩
  unique_from _ := ⟨⟨⟨FinPointed.ofPartial fun _ => none⟩, fun _ => pointedHom_ext fun _ =>
    Subsingleton.elim (α := Option (Fin 0)) _ _⟩⟩

section Wedge

variable {m n : ℕ} (f : FinPointed.of m ⟶ b) (g : FinPointed.of n ⟶ b)

/-- The map from a wedge sum given by maps from the two sets. -/
def wedgeDesc : FinPointed.of (m + n) ⟶ b :=
  FinPointed.ofPartial (Fin.append (fun i => f.hom.toFun (some i)) fun j => g.hom.toFun (some j))

/-- The map from a wedge sum on the first set. -/
theorem wedgeDesc_castAdd (i : Fin m) :
    (wedgeDesc f g).hom.toFun (some (i.castAdd n)) = f.hom.toFun (some i) :=
  Fin.append_left (fun i => f.hom.toFun (some i)) (fun j => g.hom.toFun (some j)) i

/-- The map from a wedge sum on the second set. -/
theorem wedgeDesc_natAdd (j : Fin n) :
    (wedgeDesc f g).hom.toFun (some (j.natAdd m)) = g.hom.toFun (some j) :=
  Fin.append_right (fun i => f.hom.toFun (some i)) (fun j => g.hom.toFun (some j)) j

end Wedge

/-- The wedge sum of two finite pointed sets is their coproduct. -/
def isColimitWedge (m n : ℕ) : IsColimit (BinaryCofan.mk (P := FinPointed.of (m + n))
    (FinPointed.ofPartial fun i : Fin m => some (i.castAdd n))
    (FinPointed.ofPartial fun j : Fin n => some (j.natAdd m))) :=
  BinaryCofan.IsColimit.mk _ wedgeDesc (fun f g => pointedHom_ext (wedgeDesc_castAdd f g))
    (fun f g => pointedHom_ext (wedgeDesc_natAdd f g)) fun f g h hf hg => pointedHom_ext fun i => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · exact (congrArg (fun h => h.hom.toFun (some i)) hf).trans (wedgeDesc_castAdd f g i).symm
      · exact (congrArg (fun h => h.hom.toFun (some j)) hg).trans (wedgeDesc_natAdd f g j).symm

/-- The finite pointed sets have finite coproducts. -/
theorem hasFiniteCoproducts_finPointed : HasFiniteCoproducts FinPointed :=
  have : HasInitial FinPointed := isZero_of_zero.isInitial.hasInitial
  have {a b : FinPointed} : HasColimit (pair a b) := ⟨⟨_, isColimitWedge a b⟩⟩
  have : HasBinaryCoproducts FinPointed := hasBinaryCoproducts_of_hasColimit_pair _
  hasFiniteCoproducts_of_has_binary_and_initial

end ComplementaryLemmas.Families
