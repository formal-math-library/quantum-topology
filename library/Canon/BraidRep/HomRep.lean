import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RepresentationTheory.Basic
import Canon.BraidRep.Basic

/-!
# Braid group representations on morphism spaces

In a linear braided monoidal category the braid group `B_m` acts linearly on the morphism space
`Hom(A, X^{⊗m})` by composition with its action on `X^{⊗m}`.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe w v u

/-- The representation of the braid group `B_m` on the morphism space `Hom(A, X^{⊗m})` of a
`k`-linear braided monoidal category: a braid `b` sends `f` to `f` followed by the automorphism
`BraidRep.rep X m b` of `X^{⊗m}`. For a modular category and a label `A` this is the
representation on the space `V(D²; X, …, X; A)` of the disk with `m` marked points labelled `X`
and boundary labelled `A`.

See more: rowell-stong-wang-classification-mtc p.45
Convention: the disk space with boundary label `A` is taken to be `Hom(A, X^{⊗m})`, and a braid acts on it by composition after the morphism. -/
def homRep (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (A X : C) (m : ℕ) :
    Representation k (Braid.BraidGroup m) (A ⟶ tensorPow X m) where
  toFun b := Linear.rightComp k A (rep X m b).hom
  map_one' := by
    ext f
    simp only [map_one, Linear.rightComp_apply, Module.End.one_apply]
    exact Category.comp_id f
  map_mul' b c := by
    ext f
    simp only [map_mul, Linear.rightComp_apply, Module.End.mul_apply]
    exact (Category.assoc f _ _).symm

end BraidRep
