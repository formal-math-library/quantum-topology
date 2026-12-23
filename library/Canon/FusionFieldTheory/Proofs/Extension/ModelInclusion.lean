/-
Maps of models of inclusions of components that contain the arrows between their objects.
-/
import Canon.FusionFieldTheory.Proofs.Adjoints.PinnedInclusion
import Canon.FusionFieldTheory.Proofs.Components.ReplacementInclusion
import Canon.FusionFieldTheory.Proofs.Extension.ModelTransfer

/-!
# Maps of models of inclusions of components

The comparison of a target with its model is bijective on components. So when a levelwise
inclusion of components of targets contains the arrows between its points, so does its map of
models, which is then full and faithful on 2-morphisms between any two objects of the model.

* `FusionFieldTheory.Extension.full_faithful_modelMap`: the statement.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : C ⟶ C'}
  (hF : ∀ n K, IsComponentInclusion ((F.app n).app K)) {m : SegalGamma}
  (harr : ∀ a, ContainsArrows ((cellsMap 1 (F.app m)).app a))

/-- A point in the component of the image of a point under the map of models is in its image. -/
theorem mem_range_modelMap_app
    (hF : ∀ n K, IsComponentInclusion ((F.app n).app K)) (n : SegalGamma)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) {e : ((Functor.curry.obj (model C')).obj n).obj K _⦋0⦌}
    {x : ((C.obj n).obj K) _⦋0⦌}
    (h : SSet.π₀.mk (((((toModel C').app n).app K).app (op ⦋0⦌))
      (((F.app n).app K).app (op ⦋0⦌) x)) = SSet.π₀.mk e) :
    e ∈ Set.range (((((modelMap F).app n).app K)).app (op ⦋0⦌)) := by
  refine ((isComponentInclusion_replacementMap (F := Functor.uncurry.map F)
    (fun d => hF d.1 d.2) (n, K)).mem_range_of_π₀_eq h).1 ⟨(((toModel C).app n).app K).app _ x, ?_⟩
  exact congrArg (fun t => ((t.app n).app K).app (op ⦋0⦌) x) (toModel_modelMap F)

include hF harr in
/-- The map of models contains the arrows between its points. -/
theorem containsArrows_modelMap (a : SimplexCategoryᵒᵖ) :
    ContainsArrows ((cellsMap 1 ((modelMap F).app m)).app a) := by
  intro e hs ht
  obtain ⟨c, hc⟩ := (isWeakEquivalence_toModel (C := C') m _).bijective_mapπ₀.2 (SSet.π₀.mk e)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have key : ∀ r : Fin 2,
      (((NUpleSimplicialSpace.cells 1 ((Functor.curry.obj (model C')).obj m)).obj a).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌) e ∈
        Set.range ((((cellsMap 1 ((modelMap F).app m)).app a).app (op ⦋0⦌)).app (op ⦋0⦌)) →
      ((((C'.obj m).cells 1).obj a).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌) x ∈
        Set.range ((((cellsMap 1 (F.app m)).app a).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
    rintro r ⟨s, hs⟩
    obtain ⟨q, hq⟩ := (isWeakEquivalence_toModel (C := C) m _).bijective_mapπ₀.2 (SSet.π₀.mk s)
    obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective q
    rw [SSet.mapπ₀_mk] at hq
    refine ((hF m _).mem_range_of_π₀_eq ?_).1 ⟨x₀, rfl⟩
    refine (isWeakEquivalence_toModel (C := C') m _).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) x)
      (((cellsMap 1 ((toModel C').app m)).app a).naturality
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op))).symm
    refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
      (((NUpleSimplicialSpace.cells 1 ((Functor.curry.obj (model C')).obj m)).obj a).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op)) hc).trans (SSet.mapπ₀_mk _ _))).symm
    rw [← hs]
    refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ _) hq).trans (SSet.mapπ₀_mk _ _)))
    exact congrArg SSet.π₀.mk
      (congrArg (fun t => ((t.app m).app _).app (op ⦋0⦌) x₀) (toModel_modelMap F)).symm
  obtain ⟨x', rfl⟩ := harr a x (key 0 hs) (key 1 ht)
  exact mem_range_modelMap_app hF m _ hc

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}

include hF harr in
/-- **The map of models of an inclusion of components that contains the arrows between its points
is full and faithful on 2-morphisms.** -/
theorem full_faithful_modelMap (a b : LabelBicat hM m) :
    ((targetMap hM hM' (modelMap F) m).mapFunctor a b).Full ∧
      ((targetMap hM hM' (modelMap F) m).mapFunctor a b).Faithful :=
  full_faithful_homFunctor
    (fun _ _ => isComponentInclusion_replacementMap (F := Functor.uncurry.map F)
      (fun d => hF d.1 d.2) _)
    (containsArrows_modelMap hF harr) _ _ _ _ a b

end FusionFieldTheory.Extension
