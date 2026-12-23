/-
Deligne's category exists over every field, for every value of the parameter.
-/
import Canon.Lemmas.CategoryTheory.DeligneEnvelope.OfBase
import Canon.Lemmas.CategoryTheory.DeligneMapField
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Model
import Mathlib.Algebra.Field.ULift

/-!
# Deligne's category exists

For every field `k` and every `t : k` there is a structure `DeligneCategory k t`: the Karoubi
envelope of the additive envelope of the partition category `DeligneCategory.Pre k t`, whose
objects are the natural numbers and whose morphisms `[n] ⟶ [m]` are the linear combinations of
partition diagrams, a closed component of a composite counting as the scalar `t`.

* `DeligneCategory.ofPartitionCategory`: this envelope, as a structure `DeligneCategory k t`, for
  a field in `Type (max 1 w)`.
* `DeligneCategory.nonempty`: there is a structure `DeligneCategory k t` for every field.

The envelope of a category with morphisms in `Type w` has its objects in `Type (max 1 w)`, so the
construction is made over a field in `Type (max 1 w)` and carried to any field along
`ULift.ringEquiv`.
-/

open CategoryTheory MonoidalCategory

universe w

namespace CategoryTheory.DeligneCategory

/-- Deligne's category over a field in a universe that is not the lowest: the Karoubi envelope of
the additive envelope of the partition category, with the image of `[1]` as generating object
and the images of the partition diagrams as bases. -/
noncomputable def ofPartitionCategory (k : Type (max 1 w)) [Field k] (t : k) :
    DeligneCategory.{max 1 w, max 1 w} k t :=
  ofBase.{max 1 w, w, 0} t (Pre.V k t) (Pre.basis k t)
    (fun X => ⟨X.n, Pre.exists_iso_tensorPow k t X⟩) (Pre.basis_comp k t)
    (Pre.whiskerLeft_basis k t) (Pre.whiskerRight_basis k t) (Pre.braiding_basis k t)
    (Pre.coevaluation_basis k t) (Pre.evaluation_basis k t)

/-- The category of `ofPartitionCategory` is the Karoubi envelope of the additive envelope of
the partition category. -/
theorem ofPartitionCategory_D (k : Type (max 1 w)) [Field k] (t : k) :
    (ofPartitionCategory.{w} k t).D = Idempotents.Karoubi (Mat_ (DeligneCategory.Pre k t)) :=
  rfl

/-- Deligne's category `Rep(S_t)` exists over every field `k`, for every `t : k`. -/
theorem nonempty (k : Type w) [Field k] (t : k) : Nonempty (DeligneCategory.{w, max 1 w} k t) :=
  nonempty_of_ringEquiv (ULift.ringEquiv.symm : k ≃+* ULift.{1} k) t
    ⟨ofPartitionCategory.{w} (ULift.{1} k) ⟨t⟩⟩

end CategoryTheory.DeligneCategory
