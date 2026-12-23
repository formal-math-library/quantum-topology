import Canon.CategoryTheory.Bicategory.Monoidal.DualPair

/-!
# The bracket of a duality pairing

Let `Φ` and `Φ∨` be a dual pair of objects of a symmetric monoidal bicategory. Freed and Teleman
write the duality pairing `Φ∨ ⊠ Φ ⟶ 1` as a bracket `⟨ξ|y⟩`, with `ξ` in `Φ∨` and `y` in `Φ`,
after the case of a linear category and its opposite paired by `Hom`. The same bracket is used
with the two arguments interchanged when `Φ` and `Φ∨` change roles; the two forms differ by the
symmetry `Φ ⊠ Φ∨ ⟶ Φ∨ ⊠ Φ`.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalBicategory.DualPair.bracket`: for a dual pair `P`, the
  pairing `⟨ξ|y⟩ : Φ∨ ⊠ Φ ⟶ 1` together with the pairing `⟨y|ξ⟩ : Φ ⊠ Φ∨ ⟶ 1` of the
  interchanged roles.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}
  (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
    M.tensorUnit M.twoUnitors)

/-- The **bracket** of a dual pair `P` of a symmetric monoidal bicategory, in the notation of
Freed and Teleman: the pair of 1-cells

* `⟨ξ|y⟩ : Φ∨ ⊠ Φ ⟶ 1`, the duality pairing of `P`, where `Φ∨` is the object `P.left` and `Φ`
  the object `P.right`, so that the first argument `ξ` is taken in `Φ∨` and the second argument
  `y` in `Φ`;
* `⟨y|ξ⟩ : Φ ⊠ Φ∨ ⟶ 1`, the bracket with the two arguments interchanged and with `Φ` and `Φ∨`
  in interchanged roles: the symmetry `Φ ⊠ Φ∨ ⟶ Φ∨ ⊠ Φ` followed by the duality pairing.

See more: freed-teleman-gapped-boundary-3d p.42
See more: freed-teleman-gapped-boundary-3d p.42
Convention: the value is the pair of the bracket and of the bracket with interchanged arguments and roles, which is the symmetry followed by the same pairing; a dual pair is the library's, with both cusp isomorphisms as data; an equality written with brackets stands for an invertible 2-cell between 1-cells and is not part of the value. -/
def DualPair.bracket (P : M.DualPair) :
    (M.tensorObj P.left P.right ⟶ M.tensorUnit.unit) ×
      (M.tensorObj P.right P.left ⟶ M.tensorUnit.unit) :=
  (P.ev, Sm.braiding.bApp P.right P.left ≫ P.ev)

end CategoryTheory.Bicategory.MonoidalBicategory
