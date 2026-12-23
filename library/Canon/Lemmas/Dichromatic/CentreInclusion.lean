/-
The inclusion of a premodular category in its modular Drinfeld centre.
-/
import Canon.Lemmas.DrinfeldCenter.EmbeddingClass
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# A premodular category in its modular Drinfeld centre

Every premodular category over an algebraically closed field of characteristic zero is a full
ribbon subcategory of a modular category: of its Drinfeld centre, by `X ↦ (X, c_{X,-})`, with
the twist of the pivotal structure that lies over that of the category.

## Main results

* `Dichromatic.exists_fullInclusion_isModular`: a full ribbon inclusion in a modular category
  exists.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace Dichromatic

open CategoryTheory MonoidalCategory TensorCat

/-- **Every premodular category is a full ribbon subcategory of a modular category**, namely of
its Drinfeld centre. -/
theorem exists_fullInclusion_isModular {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : RightRigidCategory D)
      (θD : 𝟭 D ≅ 𝟭 D), IsModular k θD ∧
      ∃ (F : C ⥤ D) (_ : F.Braided), F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
        IsRibbonFunctor F θ θD := by
  obtain ⟨hF, hR⟩ := hC
  have hF' : IsFusion k C := hF
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  let _ : PivotalCategoryB C := twistPivotal θ hR.1
  have hsph : IsSpherical C := hR.isSpherical_twistPivotal
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hF hdim
  have hθ : pivotalTwist C pivotalIso pivotalIso_naturality = θ :=
    hR.1.pivotalTwist_twistPivotal
  have hp := DrinfeldCenter.map_pivotalTwist_ofBraided (C := C)
  rw [hθ] at hp
  exact ⟨DrinfeldCenter C, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, hmod, DrinfeldCenter.ofBraided C, inferInstance,
    DrinfeldCenter.additive_ofBraided, DrinfeldCenter.linear_ofBraided k,
    DrinfeldCenter.full_ofBraided, DrinfeldCenter.faithful_ofBraided, hR, hmod.1.2, hp⟩

end Dichromatic
