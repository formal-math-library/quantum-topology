import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.AllSections
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.FreeSections.Evaluation
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.StableSections.Stable

/-!
# All sections of a family of stable presentable infinity-categories

Let `p` be a coCartesian fibration over the nerve of a category with stable presentable fibres
and colimit preserving associated functors.  Then all its sections, coCartesian or not, form a
stable infinity-category with small colimits (Lurie, *Higher algebra*, Proposition 1.1.3.1), whose
values preserve small colimits, so coproducts on homotopy categories.

## Main results

* `InfinityCat.FreeSections.isStableCategory_sectionsIn`
* `InfinityCat.FreeSections.preservesSmallColimits_value`
* `InfinityCat.FreeSections.hasCoproducts_sectionsIn`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace InfinityCat.FreeSections

variable {B : Type u} [Category.{0} B] {X : SSet.{u}} {p : X ⟶ nerve B}
  (hp : IsCoCartesianFibration p)
  (hfib : ∀ s, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
    IsPresentable.{w} (fibre p s : SSet.{u}))
  (hF : ∀ (s t : (nerve B) _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
    IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)

include hp hfib hF

/-- The values of all sections preserve small colimits. -/
theorem preservesSmallColimits_value (b : B) :
    SSet.PreservesSmallColimits.{w} (value p Set.univ b) :=
  preservesSmallColimits_fullSectionsValue hp hfib hF (fun _ => trivial) (nerveEquiv.symm b)

/-- All sections have small colimits. -/
theorem isCocomplete_sectionsIn : SSet.IsCocomplete.{w} (sectionsIn p Set.univ : SSet.{u}) :=
  isCocomplete_fullSections hp hfib hF fun _ => trivial

/-- **All sections of a family of stable presentable infinity-categories form a stable
infinity-category.** -/
theorem isStableCategory_sectionsIn (hst : ∀ s, IsStableCategory (fibre p s : SSet.{u})) :
    IsStableCategory (sectionsIn p Set.univ : SSet.{u}) := by
  have := hp.1
  have hhorn : ∀ (i : Fin 3) (n : SimplexCategoryᵒᵖ), Small.{w} ((Λ[2, i] : SSet.{u}).obj n) :=
    fun i n => by
      have : Finite ((Λ[2, i] : SSet.{u}).obj n) := Subtype.finite
      exact Countable.toSmall _
  refine isStableCategory_fullSections (E := ∅) hp hst (fun s d => ?_) (fun s => ?_) (fun f => ?_)
    fun v _ => iff_of_true trivial fun _ h => absurd h (Set.notMem_empty _)
  · obtain ⟨_, hs⟩ := hfib s
    obtain ⟨c, hc⟩ := hs.hasSmallLimits _ (hhorn 2) d
    exact ⟨coneCylinder c, coneApex c, ι₁_coneCylinder c, ι₀_coneCylinder c,
      (isLimitCone_iff_isFinalCone c).1 hc⟩
  · obtain ⟨_, hs⟩ := hfib s
    exact hs.hasColimitsOfShape (hhorn 0)
  · obtain ⟨T, hT⟩ := hp.exists_isAssociatedFunctor f
    have := quasicategory_fibre p
    exact ⟨T, hT, preservesColimitsOfShape_associatedFunctor hp hF f T hT _ (hhorn 0),
      fun v hv => isZeroVertex_app_of_preservesSmallColimits (hF _ _ f T hT) (hst _).exists_zero hv⟩

/-- The homotopy category of all sections has coproducts, and the values preserve them. -/
theorem hasCoproducts_sectionsIn [UnivLE.{w, u}] :
    Limits.HasCoproducts.{w}
        ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory ∧
      ∀ (b : B) (J : Type w),
        Limits.PreservesColimitsOfShape (Discrete J) (mapHo (value p Set.univ b)) := by
  have := hp.1
  have : Quasicategory (sectionsIn p Set.univ : SSet.{u}) :=
    quasicategory_fullSections_of_quasicategory
  have hco := isCocomplete_sectionsIn hp hfib hF
  refine ⟨DiscreteDiagram.hasCoproducts.{w} hco, fun b => ?_⟩
  have : Quasicategory (fibre p (nerveEquiv.symm b) : SSet.{u}) := quasicategory_fibre p _
  exact DiscreteDiagram.preservesCoproducts _ hco fun S _ =>
    (preservesSmallColimits_iff _).1 (preservesSmallColimits_value hp hfib hF b) _
      fun _ => ‹Small.{w} S›

end InfinityCat.FreeSections
