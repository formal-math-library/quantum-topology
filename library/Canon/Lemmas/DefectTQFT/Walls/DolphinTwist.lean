/-
The twist of a dolphin in the centre of the ambient category.
-/
import Canon.Lemmas.DefectTQFT.Walls.Dolphin
import Canon.Lemmas.DefectTQFT.Walls.TransparentWitt
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.TensorCat.TwistPivotal

/-!
# The twist of a dolphin in the centre of the ambient category

* `DefectTQFT.Walls.forget_pivotalTwist_dolObj`: in the centre of a ribbon category, with the
  pivotal structure of the twist, the twist of the central object of two local modules `N`, `K`
  is `θ_N ⊗ θ_K⁻¹`.
-/

noncomputable section

namespace DefectTQFT.Walls

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
  {A B : E} [MonObj A] [MonObj B]

/-- The twist at a dolphin is the twist on the part over `A` and its inverse on the part over
`B`. -/
theorem forget_pivotalTwist_dolObj {θ : 𝟭 E ≅ 𝟭 E} (hθ : IsRibbon θ) (N : LocalMod A)
    (K : LocalMod B) :
    letI : PivotalCategoryB E := twistPivotal θ hθ.1
    (DrinfeldCenter.forget E).map ((pivotalTwist (DrinfeldCenter E) pivotalIso
        pivotalIso_naturality).hom.app (DrinfeldCenter.mk (N.X ⊗ K.X) (dolHB N K))) =
      θ.hom.app N.X ⊗ₘ θ.inv.app K.X := by
  let _ : PivotalCategoryB E := twistPivotal θ hθ.1
  have hp : pivotalTwist E pivotalIso pivotalIso_naturality = θ := hθ.1.pivotalTwist_twistPivotal
  have h := congrArg (DrinfeldCenter.forget E).map
    (isProdTwist_transparent (C := E) (hp.symm ▸ hθ) N.X K.X)
  rw [hp] at h
  exact h

end DefectTQFT.Walls

end
