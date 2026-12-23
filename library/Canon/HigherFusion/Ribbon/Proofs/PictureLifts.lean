import Canon.HigherFusion.Ribbon.Proofs.SingularFreeness
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction

/-!
# Lifts in the category of pictures

Restricted cells are lifts of operators on the parameters for the functor to simplices of
parameters.

## Main results

* `HigherFusion.isParameterLift_restrictPicture`
-/

open CategoryTheory Opposite

noncomputable section

namespace HigherFusion

/-- The inclusion of a restricted cell is a lift. -/
theorem isParameterLift_restrictPicture (J : PictureCell) {m : SimplexCategory}
    (α : m ⟶ pictureParam.obj J) :
    IsParameterLift pictureParam α (restrictPicture J.cell α.toOrderHom) (𝟙 m) := by
  refine ⟨Category.id_comp α, fun K f r hr => ?_⟩
  obtain ⟨g, ⟨hg, hgr⟩, huniq⟩ := exists_unique_factor_restrictPicture f r.toOrderHom
    (congrArg SimplexCategory.Hom.toOrderHom hr).symm
  refine ⟨g, ⟨hg, (Category.comp_id _).trans (SimplexCategory.Hom.ext _ _ hgr)⟩, ?_⟩
  rintro g' ⟨hg', hr'⟩
  exact huniq g' ⟨hg', congrArg SimplexCategory.Hom.toOrderHom hr'⟩

end HigherFusion

end
