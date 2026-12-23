import Canon.Bridge.Proofs.InfinityCat.Filtered.SpacesPointCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.UniversalArrowCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs

/-!
# Representable presheaves are compact

A value `j c` of a Yoneda embedding has a universal arrow from the point to evaluation at `c`.
Evaluation keeps small colimits and the point is compact in the spaces, so `j c` is compact.

See more: Lurie, *Higher topos theory*, Proposition 5.1.6.8.

## Main results

* `InfinityCat.isCardinalCompact_app_of_isYonedaEmbedding`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityFoundations (IsYonedaEmbedding)

namespace InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C]

/-- The values of a Yoneda embedding are `κ`-compact presheaves for every infinite `κ`, if
diagrams of spaces have colimits along the vertices. -/
theorem isCardinalCompact_app_of_hasColimitsAlong {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j)
    (hcol : ∀ (x : C.op _⦋0⦌) (F : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}),
      KanExtensions.HasColimitsAlong (SSet.const x) F)
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ) (c : C _⦋0⦌) :
    SSet.IsCardinalCompact.{w} κ (j.app _ c) := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨x, rfl⟩ : ∃ x : C.op _⦋0⦌, opObjEquiv x = c := ⟨_, opObjEquiv.apply_symm_apply c⟩
  obtain ⟨v, hm, -, η, -, hη⟩ := InfinityFoundations.exists_corepresented hj hcol
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) x
  exact isCardinalCompact_of_isUniversalArrow hη (isCardinalCompact_point hκ)
    fun K hK p a _ ha ↦ (mapsToColimit_iff_isColimitCocone _ a).2
      (preservesColimitsOfShape_evalAt_presheaves hK x _ _ (isColimitCocone_of_sset ha))

variable [∀ n, Small.{w} (C.obj n)]

/-- The values of a Yoneda embedding are `κ`-compact presheaves for every infinite `κ`. -/
theorem isCardinalCompact_app_of_isYonedaEmbedding {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j) {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ) (c : C _⦋0⦌) :
    SSet.IsCardinalCompact.{w} κ (j.app _ c) :=
  isCardinalCompact_app_of_hasColimitsAlong hj InfinityFoundations.hasColimitsAlong_vertex hκ c

end InfinityCat
