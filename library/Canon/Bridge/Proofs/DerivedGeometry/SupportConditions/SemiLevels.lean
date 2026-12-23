import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.Discharge
import Canon.Lemmas.CategoryTheory.Triangulated.FreeCosimplicialResolution

/-!
# The levels indexed by the semisimplices

The map of nerves from the semisimplices to the nonempty finite sets and injections takes a
semisimplex to its vertices and a face to the injection of vertices; a face is the coface.

## Main results

* `DerivedGeometry.tuplePower.semiLevels_app_vertex`,
  `DerivedGeometry.tuplePower.semiLevels_app_edge`: the values of the map.
* `DerivedGeometry.tuplePower.semiIndex_map_face`: faces.
-/

universe u

open CategoryTheory Opposite Simplicial SSet

attribute [local instance] uliftCategory

noncomputable section

namespace DerivedGeometry.tuplePower

/-- The value of the levels at a semisimplex. -/
theorem semiLevels_app_vertex (b : ULift.{u + 1} SemiSimplexCategory) :
    semiLevels.{u}.app (op ⦋0⦌) (nerveEquiv.symm b) = nerveEquiv.symm (semiIndex.obj b) :=
  ComposableArrows.ext₀ rfl

/-- The value of the levels at a face. -/
theorem semiLevels_app_edge {c d : ULift.{u + 1} SemiSimplexCategory} (θ : c ⟶ d) :
    semiLevels.{u}.app (op ⦋1⦌) (nerve.edgeMk θ).edge =
      (nerve.edgeMk (semiIndex.map θ)).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A face goes to the coface. -/
theorem semiIndex_map_face (n : ℕ) (i : Fin (n + 2))
    (h : Function.Injective (FintypeCat.ofSimplex.map (SimplexCategory.δ i))) :
    semiIndex.{u}.map ((ULift.upFunctor : SemiSimplexCategory ⥤ _).map
        (SemiSimplexCategory.semiFace i)) =
      pointIndexHom (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) h := by
  have hcongr : ∀ {g g' : FintypeCat.ofSimplex.obj ⦋n⦌ ⟶ FintypeCat.ofSimplex.obj ⦋n + 1⦌}
      (_ : g = g') (hg : Function.Injective g) (hg' : Function.Injective g'),
      pointIndexHom.{u} g hg = pointIndexHom g' hg' := by
    rintro g _ rfl _ _
    rfl
  exact hcongr (congrArg FintypeCat.ofSimplex.map (SemiSimplexCategory.simplexHom_semiFace i))
    (SemiSimplexCategory.homEquiv (SemiSimplexCategory.semiFace i)).injective h

end DerivedGeometry.tuplePower
