/-
The folded product of two ribbon categories and the labels of surface defects.
-/
import Canon.DefectTQFT.RTDefect.SplitSemisimple
import Canon.TensorCat.Deligne
import Canon.TensorCat.LinearMonoidalCat
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.ProdTwist
import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.TwistPivotal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Folded products and surface labels

A surface defect between the theories of two ribbon categories `C` and `D` is, after folding, a
boundary of the theory of `C ⊠ D^rev`, the Deligne product of `C` and of `D` with the reversed
braiding and the inverse twist.  It is labelled by an algebra in that category.

## Main definitions

* `DefectTQFT.RTDefect.FoldedProduct k θ θ'`: a category with the structure of `C ⊠ D^rev`.
* `DefectTQFT.RTDefect.SurfaceLabel P`: Δ-separable symmetric Frobenius algebras in it.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- A **folded product** `C ⊠ D^rev` of `(C, θ)` and `(D, θ')`, semisimple braided categories with
duals, a twist and scalar endomorphisms of the simple objects: a braided `k`-linear monoidal
category with duals and a twist that a monoidal functor of pairs exhibits as the Deligne product of
`C` and `D`, braided for the reversed braiding of `D` and carrying `θ` and `θ'⁻¹` to the twist.  It
is the category that a Witt trivialisation identifies with a Drinfeld centre.  It is a ribbon
category when `θ` and `θ'` are ribbon structures, and for modular `C` and `D` over an algebraically
closed field it is modular.

See more: fsv-bicategories-boundary-conditions p.6
See more: kmrs-domain-walls-between p.25
See more: kmrs-domain-walls-between p.7
Convention: modular widened to semisimple with duals, twist, scalar endomorphisms of simples, without direct sums, simple unit, finiteness, nondegeneracy or ribbon condition; it has duals, twist `θ ⊠ θ'⁻¹` (inverse on reverse), ribbon if θ, θ' are; no construction chosen: one exists, unique up to equivalence. -/
structure FoldedProduct (k : Type v) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] (θ' : 𝟭 D ≅ 𝟭 D) extends LinearMonoidalCat.{v, v, u} k where
  [monoidalPreadditive_left : MonoidalPreadditive C]
  [monoidalLinear_left : MonoidalLinear k C]
  [monoidalPreadditive_right : MonoidalPreadditive D]
  [monoidalLinear_right : MonoidalLinear k D]
  /-- The first category is semisimple, with scalar endomorphisms of its simple objects. -/
  isSplitSemisimple_left : IsSplitSemisimple k C
  /-- So is the second. -/
  isSplitSemisimple_right : IsSplitSemisimple k D
  /-- The first category has duals. -/
  nonempty_rightRigidCategory_left : Nonempty (RightRigidCategory C) := by exact ⟨inferInstance⟩
  /-- So has the second. -/
  nonempty_rightRigidCategory_right : Nonempty (RightRigidCategory D) := by exact ⟨inferInstance⟩
  isTwist_left : IsTwist θ := by assumption
  isTwist_right : IsTwist θ' := by assumption
  [braided : BraidedCategory carrier]
  [rigid : RightRigidCategory carrier]
  /-- The functor `(X, Y) ↦ X ⊠ Y`. -/
  pairing : C × D ⥤ carrier
  [pairingMonoidal : pairing.Monoidal]
  /-- The twist. -/
  twist : 𝟭 carrier ≅ 𝟭 carrier
  isTwist : IsTwist twist
  isDeligneProduct : IsDeligneProduct k pairing
  isProdBraided : letI := reverseBraiding D; IsProdBraided pairing
  isProdTwist : IsProdTwist pairing θ θ'.symm twist

namespace FoldedProduct

variable {k : Type v} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (P : FoldedProduct k θ θ')

instance instBraidedCategory : BraidedCategory P.carrier := P.braided

instance instRightRigidCategory : RightRigidCategory P.carrier := P.rigid

instance instPairingMonoidal : P.pairing.Monoidal := P.pairingMonoidal

/-- The pivotal structure of the twist of a folded product. -/
@[instance_reducible]
def pivotal : PivotalCategoryB P.carrier := twistPivotal P.twist P.isTwist

end FoldedProduct

/-- A label of a surface defect between the theories of `C` and `D`: a Δ-separable symmetric
Frobenius algebra in `C ⊠ D^rev`, for the pivotal structure of the twist.  With the vector spaces as
`D`, and direct sums in `C`, these are the Δ-separable symmetric Frobenius algebras in `C`.

See more: kmrs-domain-walls-between p.9
See more: cmrss-reshetikhin-turaev-tqfts p.15
Convention: the cited pages have one theory and algebras in `C`; as the result states, between two theories any such algebra in `C ⊠ D^rev`, in any realisation (Witt equivalence is not asked); with the vector spaces as `D`, and direct sums in `C`, one in `C`; the zero algebra is not excluded, as there. -/
structure SurfaceLabel {k : Type v} [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (P : FoldedProduct k θ θ') where
  /-- The object. -/
  obj : P.carrier
  [frobenius : FrobeniusObj obj]
  isDeltaSeparableSymmetric : letI := P.pivotal; IsDeltaSeparableSymmetric obj

instance SurfaceLabel.instFrobeniusObj {k : Type v} [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D} {P : FoldedProduct k θ θ'} (A : SurfaceLabel P) :
    FrobeniusObj A.obj :=
  A.frobenius

end DefectTQFT.RTDefect

end
