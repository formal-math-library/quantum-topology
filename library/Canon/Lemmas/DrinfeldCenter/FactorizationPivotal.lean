/-
The Drinfeld centre of a spherical modular category as a product, for the pivotal twist.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.PivotalTwistTrace
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The centre of a spherical modular category is the product of the category with itself

`TensorCat.DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided` takes the twist of the
centre and its pre-modularity as hypotheses.  For a spherical braided category over an
algebraically closed field that is modular for the twist of its spherical structure they hold
for the twist of the spherical structure of the centre, which gives the statement without
hypotheses on the centre:
`TensorCat.DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace DrinfeldCenter

/-- For a spherical braided category `C` over an algebraically closed field that is modular for
the twist of its spherical structure, the functor `(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` from
`C × C` exhibits the Drinfeld centre as the Deligne product of `C` with itself: the centre is
a fusion category, pre-modular for the twist of its own spherical structure, and the embedding
`X ↦ (X, c_{X,–})` preserves the twists. -/
theorem isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
    (hC : IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    IsDeligneProduct k
      ((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)) := by
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hF : IsFusion k C := hC.1.1
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    ((isModular_pivotalTwist_iff_categoryDim k).mp hC).1
  have hFZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hF hdim
  have hZ : IsPremodular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    ⟨hFZ, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist _) fun X hX =>
      IsLocallyFinite.exists_eq_smul_id_of_simple k X hX⟩
  exact isDeligneProduct_ofBraided_ofReverseBraided k (pivotalTwist C
    pivotalIso pivotalIso_naturality) hC
    (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) hZ
    (fun W _ => IsLocallyFinite.bijective_algebraMap_end k W) map_pivotalTwist_ofBraided

end DrinfeldCenter

end TensorCat
