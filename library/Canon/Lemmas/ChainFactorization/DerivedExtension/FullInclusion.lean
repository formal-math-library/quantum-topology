/-
The inclusion of a tensor-closed full subcategory as input to derived push-forwards.
-/
import Canon.ChainFactorization.FullDGSubcategory
import Canon.Lemmas.ChainFactorization.DerivedExtension.Induced

/-!
# Push-forward along the inclusion of a full subcategory

The inclusion of a tensor-closed full subcategory has identity comparison maps, so it splits, and
it is fully faithful: the two properties of a functor used for push-forwards of modules.

* `fullSplitting`: the inverses of the comparison maps.
* `bijective_map_fullInclusion`: full faithfulness.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type u} [CommRing R] {C : Type u} [Category.{u} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] (P : ObjectProperty C)
  (hP : ∀ X Y : C, P X → P Y → P (tensorObj X Y))

/-- The comparison maps of the inclusion are identities, hence invertible. -/
def fullSplitting :
    letI := fullDGSymmetricMonoidal P hP
    Splitting (fullInclusion P hP) :=
  letI := fullDGSymmetricMonoidal P hP
  { ν := fun X Y => (𝟙 _ : tensorObj X.obj Y.obj ⟶ _)
    ν_mem := fun _ _ => (closedDegZero C).id_mem _
    μ_ν := fun _ _ => Category.id_comp _
    ν_μ := fun _ _ => Category.id_comp _ }

/-- The inclusion is fully faithful. -/
theorem bijective_map_fullInclusion :
    letI := fullDGSymmetricMonoidal P hP
    ∀ X Y : P.FullSubcategory,
      Function.Bijective ((fullInclusion P hP).map : (X ⟶ Y) → _) :=
  letI := fullDGSymmetricMonoidal P hP
  fun X Y => (fullHom (R := R) P X Y).bijective

end ChainFactorization.DerivedExtension
