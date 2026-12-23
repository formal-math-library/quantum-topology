import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# The core of an infinity-category and its classifying diagram

The *core* of a simplicial set is its simplicial subset of the simplices all of whose edges
are invertible; it contains every Kan complex that the simplicial set contains, and for a
quasicategory it is, by a theorem of Joyal that is not proved in this library, itself a Kan
complex: the infinity-groupoid of its objects and equivalences.

The *classifying diagram* of a simplicial set `C` is the simplicial space whose space in degree
`m` is the core of the simplicial set of maps from the `m`-simplex to `C`.  For the nerve of a
category it is Rezk's classifying diagram of the category; for a quasicategory it is, by a
theorem of Joyal and Tierney that is not proved in this library, a complete Segal space that
presents the same infinity-category.

## Main definitions

* `InfinityCat.core X`: the simplicial subset of the simplices of `X` with invertible edges.
* `InfinityCat.classifyingDiagram C`: the classifying diagram of `C`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {X Y Z : SSet.{u}}

/-- The *core* of a simplicial set `X`: the simplicial subset of `X` consisting of the simplices
all of whose edges are invertible.  It contains every vertex of `X`, exactly the invertible
edges, and every higher simplex whose edges are all invertible; it contains every Kan complex
contained in `X`.  When `X` is a quasicategory the core is itself a Kan complex, by a theorem
of Joyal which is not proved in this library, so it is the largest Kan complex contained in
`X`: the infinity-groupoid obtained by discarding the noninvertible morphisms.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.375.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.2.5; Riehl–Verity, The comprehension construction, arXiv:1706.10023,
§5.2
See more: lurie-ha p.13
Convention: stated for every simplicial set, where the sources take a quasicategory; an edge is invertible when it has a left and a right inverse, each witnessed by a `2`-simplex. -/
def core (X : SSet.{u}) : X.Subcomplex where
  obj Δ := {s | ∀ e : ⦋1⦌ ⟶ Δ.unop, IsInvertibleEdge (Edge.mk' (X.map e.op s))}
  map {U V} f s hs e := by
    have h := hs (e ≫ f.unop)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h
    exact h

/-- The map between cores induced by a map of simplicial sets. -/
def coreMap (φ : X ⟶ Y) : (core X : SSet.{u}) ⟶ (core Y : SSet.{u}) :=
  Subcomplex.lift ((core X).ι ≫ φ) (by
    rintro Δ _ ⟨s, rfl⟩ e
    exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply φ e.op s.1) ((s.2 e).map φ))

@[reassoc (attr := simp)]
theorem coreMap_ι (φ : X ⟶ Y) : coreMap φ ≫ (core Y).ι = (core X).ι ≫ φ :=
  rfl

@[simp]
theorem coreMap_id (X : SSet.{u}) : coreMap (𝟙 X) = 𝟙 (core X : SSet.{u}) := by
  rw [← cancel_mono (core X).ι, coreMap_ι, Category.comp_id, Category.id_comp]

theorem coreMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) : coreMap (φ ≫ ψ) = coreMap φ ≫ coreMap ψ := by
  rw [← cancel_mono (core Z).ι, coreMap_ι, Category.assoc, coreMap_ι, coreMap_ι_assoc]

/-- The *classifying diagram* of a simplicial set `C`: the simplicial space whose space in
degree `m` is the core of the simplicial set of maps from the `m`-simplex to `C`, and whose
structure maps are given by composition with the maps between simplices.  Its space of objects
is the core of `C`, and its space of arrows is the core of the simplicial set of arrows of `C`:
its vertices are the arrows of `C`, and its edges are the natural transformations between
arrows that are invertible as edges of the simplicial set of arrows.  The sources take `C` to
be a quasicategory, where the space in degree `m` is what remains of the infinity-category of
functors from `[m]` to `C` when the noninvertible morphisms are discarded, or the nerve of a
category, where the edges of the space of objects are the isomorphisms of the category.

See more: lurie-classification-tft-cobordism-hypothesis p.27
See more: rezk-model-homotopy-theory p.8
Convention: stated for every simplicial set, where the sources take an (∞, 1)-category, here a quasicategory, or a category, here its nerve; the space in degree `m` is the core of the internal hom from the `m`-simplex, with invertibility of edges as in `core`. -/
def classifyingDiagram (C : SSet.{u}) : SimplicialObject SSet.{u} where
  obj m := (core ((ihom (stdSimplex.{u}.obj m.unop)).obj C) : SSet.{u})
  map θ := coreMap ((MonoidalClosed.pre (stdSimplex.{u}.map θ.unop)).app C)
  map_id m := by
    have h : stdSimplex.{u}.map (𝟙 m.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    refine (congrArg (fun κ => coreMap ((MonoidalClosed.pre κ).app C)) h).trans ?_
    simp only [MonoidalClosed.pre_id, NatTrans.id_app, coreMap_id]
  map_comp θ θ' := by
    have h : stdSimplex.{u}.map (θ'.unop ≫ θ.unop) =
        stdSimplex.map θ'.unop ≫ stdSimplex.map θ.unop :=
      CategoryTheory.Functor.map_comp _ _ _
    refine (congrArg (fun κ => coreMap ((MonoidalClosed.pre κ).app C)) h).trans ?_
    simp only [MonoidalClosed.pre_map, NatTrans.comp_app, coreMap_comp]

/-- The map of classifying diagrams induced by a map of simplicial sets. -/
def classifyingDiagramMap {C D : SSet.{u}} (φ : C ⟶ D) :
    classifyingDiagram C ⟶ classifyingDiagram D where
  app m := coreMap ((ihom (stdSimplex.{u}.obj m.unop)).map φ)
  naturality m m' θ := by
    show coreMap _ ≫ coreMap _ = coreMap _ ≫ coreMap _
    rw [← coreMap_comp, ← coreMap_comp, NatTrans.naturality]

end InfinityCat
