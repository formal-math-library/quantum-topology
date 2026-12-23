/-
Cubes that lie over the cube of smoothings of a tangle diagram.
-/
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.EmbeddedLocal.Transfer

/-!
# Cubes over the cube of a tangle diagram

Let `G` be an additive functor to the category `Cob³/l` of abstract cobordisms, such as the one that
forgets how surfaces lie in the cylinder.  A cube over the cube of smoothings and saddles of a
tangle diagram, flattened in the same way, is a formal complex that `G` takes to the Khovanov
bracket.  If `G` is faithful, then the square faces of such a cube commute.

## Main results

* `RefinedNotions.isCommCube_of_faithful`: the square faces commute.
* `RefinedNotions.nonempty_komMapMat_cubeComplex_iso`: the image of the formal complex of the cube.
-/

open CategoryTheory BarNatan

namespace RefinedNotions

universe u

variable {A : Type u} [Category.{0} A] {s : List Bool} (G : A ⥤ Cob3l s.length)
  (T : OrientedTangleDiagram s) {X : T.State → A} {e : ∀ t t', X t ⟶ X t'}

/-- **The square faces of a cube over the cube of a tangle diagram commute** if the functor is
faithful. -/
theorem isCommCube_of_faithful [G.Faithful] (θ : ∀ t, G.obj (X t) ≅ Cob3l.of (T.smoothing t))
    (hθ : ∀ t t', IsCubeEdge t t' →
      G.map (e t t') ≫ (θ t').hom = (θ t).hom ≫ Cob3l.homMk (T.cubeCob t t')) : IsCommCube e := by
  have key : ∀ {t t₁ u}, IsCubeEdge t t₁ → IsCubeEdge t₁ u → G.map (e t t₁ ≫ e t₁ u) ≫ (θ u).hom =
      (θ t).hom ≫ T.cubeEdgeMap t t₁ ≫ T.cubeEdgeMap t₁ u := fun h h' => by
    rw [G.map_comp, Category.assoc, hθ _ _ h', ← Category.assoc, hθ _ _ h, Category.assoc]
    rfl
  intro t t₁ t₂ u h₁ h₁' h₂ h₂'
  refine G.map_injective ((cancel_mono (θ u).hom).1 ?_)
  rw [key h₁ h₁', key h₂ h₂', T.isCommCube_cubeEdgeMap_of_isDrawable.1 t t₁ t₂ u h₁ h₁' h₂ h₂']

variable [Preadditive A] [G.Additive]

/-- **A cube over the cube of a tangle diagram flattens to a complex over the Khovanov bracket.** -/
theorem nonempty_komMapMat_cubeComplex_iso (he : IsCommCube e)
    (θ : ∀ t, G.obj (X t) ≅ Cob3l.of (T.smoothing t))
    (hθ : ∀ t t', IsCubeEdge t t' →
      G.map (e t t') ≫ (θ t').hom = (θ t).hom ≫ Cob3l.homMk (T.cubeCob t t'))
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty ((komMapMat G).obj ⟨cubeComplex e he lo so T.numNegative,
      finiteLength_cubeComplex e he lo so T.numNegative⟩ ≅
        (toKob s.length).obj (khovanovBracket T lo so)) := by
  have hT := T.isCommCube_cubeEdgeMap_of_isDrawable.1
  refine ⟨ObjectProperty.isoMk _ (eqToIso (mapHomologicalComplex_cubeComplex G e he lo so _) ≪≫
    cubeComplexMapIso (he.map_functor G) hT θ hθ lo so _ ≪≫ eqToIso ?_)⟩
  rw [toKob_obj_khovanovBracket T, bracket_obj_of_isCommCube T hT]

end RefinedNotions
