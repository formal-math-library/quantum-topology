import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ValuesPresheaf
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesProduct

/-!
# Homotopy classes of maps as an invariant of spaces

For a simplicial set `K`, the homotopy classes of maps `K ⟶ X` into a Kan complex `X` depend on
maps of Kan complexes only up to homotopy and preserve products up to homotopy.

## Main definitions

* `DerivedGeometry.homotopyClassesFunctor K`: `X ↦ π₀ Map(K, X)` on Kan complexes.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite SSet

namespace DerivedGeometry

/-- The homotopy classes of maps from `K`, as a functor on Kan complexes: a Kan complex `X` is
sent to the set of connected components of the simplicial set of maps from `K` to `X`. -/
noncomputable def homotopyClassesFunctor (K : SSet.{u}) : InfinityCat.Kan.{u} ⥤ Type u :=
  ObjectProperty.ι _ ⋙ (eHomFunctor SSet SSet).obj (op K) ⋙ π₀Functor

theorem isConstantOnEdges_homotopyClassesFunctor (K : SSet.{u}) :
    CoherentNerve.IsConstantOnEdges (homotopyClassesFunctor K) := by
  intro X Y e
  ext c
  induction c using π₀.rec with
  | mk v =>
    obtain ⟨g, rfl⟩ := (homEquiv' K X.obj).surjective v
    let E := (Edge.mk' (X := sHom X.obj Y.obj) e).map (eHomWhiskerRight SSet g Y.obj)
    have key : ∀ i : Fin 2,
        (eHomWhiskerLeft SSet K ((homEquiv' X Y).symm ((sHom X Y).δ i e)).hom).app (op ⦋0⦌)
            (homEquiv' K X.obj g) =
          (eHomWhiskerRight SSet g Y.obj).app (op ⦋0⦌) ((sHom X.obj Y.obj).δ i e) := fun i => by
      rw [eHomWhiskerLeft_app_homEquiv', ← eHomWhiskerRight_app_homEquiv']
      exact congrArg _ ((homEquiv' X Y).apply_symm_apply _)
    exact (congrArg π₀.mk (key 1)).trans ((π₀.sound E).trans (congrArg π₀.mk (key 0)).symm)

/-- Homotopy classes of maps from `K` take contractible spaces to points and homotopy products
to products. -/
theorem isProductInvariant_homotopyClassesFunctor (K : SSet.{u}) :
    IsProductInvariant (homotopyClassesFunctor K) := by
  refine ⟨isConstantOnEdges_homotopyClassesFunctor K, fun X h => ?_,
    fun _ _ _ _ _ h => bijective_classesOfProduct K h⟩
  obtain ⟨⟨c⟩, hs⟩ := classesOfPoint K h
  exact ⟨{ default := c, uniq := fun d => hs.elim d c }⟩

end DerivedGeometry
