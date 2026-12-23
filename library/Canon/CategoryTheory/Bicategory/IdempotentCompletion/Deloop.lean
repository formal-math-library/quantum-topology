import Canon.CategoryTheory.Bicategory.IdempotentCompletion
import Canon.CategoryTheory.Bicategory.MonoidalDelooping
import Canon.TensorCat.Basic
import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# The idempotent completion of a delooping

The delooping of a monoidal category `A` whose composition is the tensor product written from
right to left is `MonoidalDelooping A`: composing `X` and then `Y` gives `Y ⊗ X`. In its
idempotent completion an object is a separable algebra `R` in `A` and a 1-morphism from `R` to
`S` is an `S`-`R`-bimodule, read off here as Mathlib's `Mon` and `Bimod`.

## Main definitions

* `CategoryTheory.Bicategory.SeparableMonad.algebra`: the algebra of an object.
* `CategoryTheory.Bicategory.SeparableMonad.bimod`: the bimodule of a 1-morphism.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped MonObj

namespace TensorCat

/-- Idempotents split in a locally finite category, it being abelian. -/
theorem IsLocallyFinite.isIdempotentComplete (k : Type w) [Field k] (A : Type u) [Category.{v} A]
    [Preadditive A] [Linear k A] [h : IsLocallyFinite k A] :
    CategoryTheory.IsIdempotentComplete A := by
  obtain ⟨_, rfl⟩ := h.abelian
  infer_instance

end TensorCat

namespace CategoryTheory.Bicategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The hom categories of a delooping are idempotent complete when the monoidal category is. -/
instance [IsIdempotentComplete A] (a b : MonoidalDelooping A) :
    IsIdempotentComplete (a ⟶ b) :=
  (Idempotents.isIdempotentComplete_iff_of_equivalence (mopEquiv A)).1 ‹_›

namespace SeparableMonad

/-- The separable algebra in `A` of an object of the idempotent completion of the delooping of
`A`: the 1-morphism of the separable monad, with its unit and multiplication. It is a separable
algebra by `isSeparableAlgebra_algebra`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: the delooping composes X and then Y to Y ⊗ X, as in Y ∘ X; separability is a property, that some bimodule section of the multiplication exists, so a separable algebra is given by its underlying algebra, a Mon; every value is separable, by isSeparableAlgebra_algebra beside it. -/
def algebra (P : SeparableMonad (MonoidalDelooping A)) : Mon A where
  X := MonoidalOpposite.unmop (C := A) P.p
  mon :=
    { one := Quiver.Hom.unmop (C := A) η[P.p]
      mul := Quiver.Hom.unmop (C := A) μ[P.p]
      one_mul := congrArg Quiver.Hom.unmop (MonObj.mul_one P.p)
      mul_one := congrArg Quiver.Hom.unmop (MonObj.one_mul P.p)
      mul_assoc := by
        have h := congrArg Quiver.Hom.unmop (MonObj.mul_assoc P.p)
        exact ((Iso.inv_comp_eq _).1 h.symm) }

/-- The algebra of an object is separable: a bimodule section of the multiplication of the
monad is one of the multiplication of the algebra. -/
theorem isSeparableAlgebra_algebra (P : SeparableMonad (MonoidalDelooping A)) :
    TensorCat.IsSeparableAlgebra P.algebra.X := by
  obtain ⟨Δ⟩ := P.separable
  exact ⟨Quiver.Hom.unmop (C := A) Δ.sec, congrArg Quiver.Hom.unmop Δ.sec_mul,
    (congrArg Quiver.Hom.unmop Δ.mul_sec_cod).symm, (congrArg Quiver.Hom.unmop Δ.mul_sec_dom).symm⟩

/-- The `Q`-`P`-bimodule in `A` of a 1-morphism `P ⟶ Q` of the idempotent completion of the
delooping of `A`: its underlying object, the monad of `Q` acting from the left and that of `P`
from the right.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
def bimod {P Q : SeparableMonad (MonoidalDelooping A)} (M : MonadBimod P.p Q.p) :
    Bimod Q.algebra P.algebra where
  X := unmop (M.X : Aᴹᵒᵖ)
  actLeft := Quiver.Hom.unmop (C := A) M.actCod
  one_actLeft := by
    have h := congrArg Quiver.Hom.unmop M.actCod_one
    exact (Iso.inv_comp_eq (MonoidalCategory.leftUnitor _)).1 h |>.trans (Category.comp_id _)
  left_assoc := by
    have h := congrArg Quiver.Hom.unmop M.actCod_assoc
    exact h
  actRight := Quiver.Hom.unmop (C := A) M.actDom
  actRight_one := by
    have h := congrArg Quiver.Hom.unmop M.one_actDom
    exact (Iso.inv_comp_eq (MonoidalCategory.rightUnitor _)).1 h |>.trans (Category.comp_id _)
  right_assoc := by
    have h := congrArg Quiver.Hom.unmop M.mul_actDom
    exact h
  middle_assoc := by
    have h := congrArg Quiver.Hom.unmop M.middle_assoc
    exact ((Iso.eq_inv_comp (MonoidalCategory.associator _ _ _)).1 h).symm

end SeparableMonad

end CategoryTheory.Bicategory
