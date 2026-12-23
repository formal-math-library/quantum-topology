import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Full subsites

Let `G` be a full and faithful functor between sites that is continuous and cocontinuous. A sheaf on
the source of `G` is the restriction of its direct image and of its inverse image.

## Main results

* `CategoryTheory.Functor.isIso_counit_sheafAdjunctionCocontinuous`
* `CategoryTheory.Functor.isIso_unit_of_isCocontinuous`
-/

open CategoryTheory Opposite

namespace CategoryTheory.Functor

variable {C D A : Type*} [Category* C] [Category* D] [Category* A] {G : C ⥤ D} [G.Full] [G.Faithful]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} [G.IsContinuous J K]
  [G.IsCocontinuous J K] [∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension F]

/-- The restriction of the direct image of a sheaf to a full subsite is the sheaf. -/
instance isIso_counit_sheafAdjunctionCocontinuous :
    IsIso (G.sheafAdjunctionCocontinuous A J K).counit := by
  have (F : Sheaf J A) : IsIso ((G.sheafAdjunctionCocontinuous A J K).counit.app F) := by
    refine (isIso_iff_of_reflects_iso _ (sheafToPresheaf J A)).1 ?_
    have : IsIso ((G.op.ranAdjunction A).counit.app F.obj) := inferInstance
    rwa [← G.sheafAdjunctionCocontinuous_counit_app_hom A J K F] at this
  exact NatIso.isIso_of_isIso_app _

/-- The restriction of the inverse image of a sheaf to a full subsite is the sheaf. -/
theorem isIso_unit_of_isCocontinuous {F : Sheaf J A ⥤ Sheaf K A}
    (adj : F ⊣ G.sheafPushforwardContinuous A J K) : IsIso adj.unit :=
  (Adjunction.Triple.mk adj (G.sheafAdjunctionCocontinuous A J K)).isIso_unit_iff_isIso_counit.2
    inferInstance

end CategoryTheory.Functor
