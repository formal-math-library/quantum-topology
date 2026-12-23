import Canon.Bridge.Proofs.InfinityCat.Presheaves.CommaCones
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall

/-!
# Presheaves on a small infinity-category are presentable

The representable presheaves are compact and every presheaf is a colimit of them, so they detect
invertible edges; presheaves have small colimits and small mapping spaces.

See more: Lurie, *Higher topos theory*, Example 5.5.1.8 and Lemma 5.1.5.3.

## Main results

* `InfinityCat.isPresentable_presheaves`: presheaves are presentable.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityFoundations (IsYonedaEmbedding)

namespace InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]

omit [Quasicategory C] in
/-- Presheaves on a small infinity-category have small fillers. -/
theorem hasSmallFillers_presheaves : HasSmallFillers.{w} (presheaves.{w} C) :=
  hasSmallFillers_of_hasSmallSimplices (hasSmallSimplices_presheaves C)

/-- Presheaves on a small infinity-category are presentable. -/
theorem isPresentable_presheaves :
    SSet.IsPresentable.{w} (presheaves.{w} C) := by
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  have : Small.{w} (Set.range (j.app (op ⦋0⦌))) := small_range _
  refine isPresentable_of_detecting (hasSmallColimits_presheaves C)
    hasSmallFillers_presheaves.locallySmall Cardinal.isRegular_aleph0
    (Set.range (j.app (op ⦋0⦌)))
    (fun g => ?_) (DetectsInvertible.of_generates fun X => ?_)
  · rintro ⟨c, rfl⟩
    exact isCardinalCompact_app_of_isYonedaEmbedding hj le_rfl c
  · refine ⟨_, KanExtensions.commaCone j X, (isExtendedAt_proj_iff j X).1
      (InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding hj X), fun k => ?_⟩
    rw [KanExtensions.ι₀_commaCone]
    exact ⟨_, rfl⟩

end InfinityCat
