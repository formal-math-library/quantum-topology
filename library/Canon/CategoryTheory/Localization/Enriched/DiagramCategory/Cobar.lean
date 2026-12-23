import Canon.CategoryTheory.Localization.Enriched.DiagramCategory
import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.Cobar
import Canon.Published3.HomotopyCoherent.CobarDiagram

/-!
# The cobar homotopical structure on a diagram category

Limits do not respect pointwise weak equivalences.  They do on the diagrams `C(D, D, RF)`, where `R`
is a fibrant replacement and `C(D, D, -)` the cobar construction, which replaces every diagram by a
weakly equivalent one.

## Main definitions

* `HomotopicalAlgebra.CobarHomotopicalStructure`: the cobar structure on the diagrams in a
  homotopical category enriched over simplicial sets.
* `HomotopicalAlgebra.CobarHomotopicalStructure.rightDeformation`: the replacement `C(D, D, RF)`.
-/

universe u v w

open CategoryTheory MonoidalCategory Opposite

namespace HomotopicalAlgebra

open ComplementaryLemmas EnrichedHomotopicalCategory

variable (D : Type) [SmallCategory D] (M : Type u) [Category.{v} M] [MonoidalLeftAction SSet.{w} M]
  [HomotopicalCategory M] [EnrichedHomotopicalCategory SSet.{w} M]

/-- The diagrams of mapping spaces `d ↦ hom(m, F(d))` of objects `m` of `M` and diagrams `F`. -/
abbrev _root_.ComplementaryLemmas.diagramHom : Mᵒᵖ ⥤ (D ⥤ M) ⥤ D ⥤ SSet.{w} :=
  closedModule.enrichedHom ⋙ Functor.whiskeringRight D M SSet.{w}

/-- The *cobar homotopical structure* on the diagrams `D ⥤ M` in a simplicial homotopical category
`M`, with deformations `Q` and `R`: the cobar construction `C(D, D, F)` of diagrams with its
coaugmentation.  They give the right deformation `F ⟶ RF ⟶ C(D, D, RF)`; the left deformation is
`QF ⟶ F`.  As a limit, `C(D, D, F)` is described by the maps into it: the mapping spaces
`hom(m, C(D, D, F))` are the cobar constructions of the diagrams of simplicial sets `hom(m, F)`.

See more: standard textbooks
Original citation: Riehl (2014), Categorical homotopy theory, p.141.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Theorem 20.8
Convention: the case of an ordinary category `D` and of categories enriched over simplicial sets. -/
structure CobarHomotopicalStructure where
  /-- The cobar construction `F ↦ C(D, D, F)`. -/
  cobar : (D ⥤ M) ⥤ D ⥤ M
  /-- The coaugmentation `F ⟶ C(D, D, F)`. -/
  coaugmentation : 𝟭 (D ⥤ M) ⟶ cobar
  /-- The isomorphisms `hom(m, C(D, D, F)) ≅ C(D, D, hom(m, F))`. -/
  homIso : diagramHom.{u, v, w} D M ⋙ (Functor.whiskeringLeft _ _ _).obj cobar ≅
    diagramHom D M ⋙ (Functor.whiskeringRight _ _ _).obj (Published3.cobarDiagram D)
  map_coaugmentation_homIso (m : M) (F : D ⥤ M) :
    ((diagramHom D M).obj (op m)).map (coaugmentation.app F) ≫ (homIso.hom.app (op m)).app F =
      (Published3.cobarDiagram.unit D).app (((diagramHom D M).obj (op m)).obj F)

namespace CobarHomotopicalStructure

variable {D M} (S : CobarHomotopicalStructure.{u, v, w} D M)

/-- The coaugmentation is a weak equivalence at every diagram. -/
theorem weakEquivalences_coaugmentation_app (F : D ⥤ M) :
    weakEquivalences (D ⥤ M) (S.coaugmentation.app F) := by
  intro d
  refine weakEquivalences_of_cobarIso.{u, v, w} _
    (fun m => ((S.homIso.app (op m)).app F).app d) ?_ fun m =>
      NatTrans.congr_app (S.map_coaugmentation_homIso m F) d
  intro m m' g
  exact NatTrans.congr_app (NatTrans.congr_app (S.homIso.hom.naturality g.op) F) d

/-- The left deformation `QF ⟶ F` of the cobar structure. -/
def leftDeformation (_S : CobarHomotopicalStructure.{u, v, w} D M) : LeftDeformation (D ⥤ M) :=
  (EnrichedHomotopicalCategory.leftDeformation SSet.{w} (M := M)).pointwise D

/-- The right deformation `F ⟶ RF ⟶ C(D, D, RF)` of the cobar structure. -/
def rightDeformation : RightDeformation (D ⥤ M) :=
  let R := (EnrichedHomotopicalCategory.rightDeformation SSet.{w} (M := M)).pointwise D
  { functor := R.functor ⋙ S.cobar
    ι := R.ι ≫ Functor.whiskerLeft R.functor S.coaugmentation
    weakEquivalence_ι_app := fun F => MorphismProperty.comp_mem _ _ _
      (R.weakEquivalence_ι_app F) (S.weakEquivalences_coaugmentation_app _) }

end CobarHomotopicalStructure

end HomotopicalAlgebra
