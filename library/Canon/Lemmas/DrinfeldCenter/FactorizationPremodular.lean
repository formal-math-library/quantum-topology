/-
The Drinfeld centre of a pre-modular category with trivial Müger centre as a product.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The Drinfeld centre of a non-degenerate pre-modular category

Let `N` be a pre-modular category over an algebraically closed field of characteristic zero
whose Müger centre is trivial.  Its ribbon structure gives a spherical structure, for which
`N` is modular, so Müger's theorem applies: the Drinfeld centre of `N` is a fusion category, and
the functor `(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` exhibits it as the Deligne product of `N`
with itself, braided for the braiding of `N` on the first factor and the reversed braiding on
the second (`TensorCat.DrinfeldCenter.isFusion_and_isDeligneProduct_of_isPremodular`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

section Factorization

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u} [Category.{v} N]
  [Preadditive N] [Linear k N] [MonoidalCategory N] [MonoidalPreadditive N]
  [MonoidalLinear k N] [BraidedCategory N] [RightRigidCategory N]

/-- **The Drinfeld centre of a non-degenerate pre-modular category.**  Let `N` be a pre-modular
category over an algebraically closed field of characteristic zero, with trivial Müger centre.
Then its Drinfeld centre is a fusion category, and the functor
`(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` exhibits it as the Deligne product of `N` with
itself. -/
theorem isFusion_and_isDeligneProduct_of_isPremodular {θ : 𝟭 N ≅ 𝟭 N} (hθ : IsPremodular k θ)
    (hM : HasTrivialMugerCenter N) :
    IsFusion k (DrinfeldCenter N) ∧
      IsDeligneProduct k (((ofBraided N).prod (ofReverseBraided N)) ⋙
        tensor (DrinfeldCenter N)) := by
  let _ : PivotalCategoryB N := twistPivotal θ hθ.2.1
  have hF : IsFusion k N := hθ.1
  have hS : IsSpherical N := hθ.2.isSpherical_twistPivotal
  have hC : IsModular k (pivotalTwist N pivotalIso pivotalIso_naturality) :=
    isModular_pivotalTwist_of_hasTrivialMugerCenter k hM
  let _ : RigidCategory N := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass N => a.out) ≠ 0 :=
    ((isModular_pivotalTwist_iff_categoryDim k).mp hC).1
  have hFZ : IsFusion k (DrinfeldCenter N) := isFusion_of_isFusion k hF hdim
  have hZ : IsPremodular k (pivotalTwist (DrinfeldCenter N) pivotalIso pivotalIso_naturality) :=
    ⟨hFZ, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist _) fun X hX =>
      IsLocallyFinite.exists_eq_smul_id_of_simple k X hX⟩
  exact ⟨hFZ, isDeligneProduct_ofBraided_ofReverseBraided k
    (pivotalTwist N pivotalIso pivotalIso_naturality) hC
    (pivotalTwist (DrinfeldCenter N) pivotalIso pivotalIso_naturality) hZ
    (fun W _ => IsLocallyFinite.bijective_algebraMap_end k W) map_pivotalTwist_ofBraided⟩

end Factorization

/-! ### The product functor on the reversed category and the category -/

section Rev

variable (N : Type u) [Category.{v} N] [MonoidalCategory N] [BraidedCategory N]

/-- The functor `(Y, X) ↦ (Y, c_{–,Y}⁻¹) ⊗ (X, c_{X,–})` to the Drinfeld centre of a braided
monoidal category `N`, from the product of `N` with the reversed braiding and `N`. -/
noncomputable def revTensor : RevBraided N × N ⥤ DrinfeldCenter N :=
  ((ofReverseBraided N).prod (ofBraided N)) ⋙ tensor (DrinfeldCenter N)

/-- The functor `revTensor N` is monoidal. -/
noncomputable instance revTensorMonoidal : (revTensor N).Monoidal :=
  inferInstanceAs (((ofReverseBraided N).prod (ofBraided N)) ⋙
    tensor (DrinfeldCenter N)).Monoidal

/-- The functor `revTensor N` is braided for the reversed braiding of `N` on the first factor
and the braiding of `N` on the second. -/
theorem isProdBraided_revTensor : IsProdBraided (revTensor N) := by
  let F : RevBraided N ⥤ DrinfeldCenter N := ofReverseBraided N
  let _ : F.Braided := (ofReverseBraidedBundle N).2
  exact isProdBraided_prod_comp_tensor F (ofBraided N) fun Y X =>
    (centralize_ofBraided_ofReverseBraided X Y).symm

end Rev

section RevFactorization

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u} [Category.{v} N]
  [Preadditive N] [Linear k N] [MonoidalCategory N] [MonoidalPreadditive N]
  [MonoidalLinear k N] [BraidedCategory N] [RightRigidCategory N]

/-- **The Drinfeld centre of a non-degenerate pre-modular category**, with the reversed
category as the first factor: the functor `(Y, X) ↦ (Y, c_{–,Y}⁻¹) ⊗ (X, c_{X,–})` exhibits
the Drinfeld centre of `N` as the Deligne product of `N` with the reversed braiding and `N`. -/
theorem isDeligneProduct_revTensor {θ : 𝟭 N ≅ 𝟭 N} (hθ : IsPremodular k θ)
    (hM : HasTrivialMugerCenter N) : IsDeligneProduct k (revTensor N) :=
  (isFusion_and_isDeligneProduct_of_isPremodular (N := RevBraided N)
    (RevBraided.isPremodular_twist_iff.2 hθ) (RevBraided.hasTrivialMugerCenter_iff.2 hM)).2

end RevFactorization

end DrinfeldCenter

end TensorCat
