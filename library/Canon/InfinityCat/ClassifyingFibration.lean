import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.Elements
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Fibrations classified by diagrams of infinity-categories and of spaces

A diagram `p : K ⟶ CatInfty` has a simplicial set of elements over `K`, its unstraightening; a
coCartesian fibration over `K` is classified by `p` when it is equivalent over `K` to it.  In the
same way a diagram of spaces classifies the left fibrations over `K` that are equivalent over
`K` to its elements.

## Main definitions

* `InfinityCat.catElements p`, `InfinityCat.spaceElements p`: the elements of a diagram of
  infinity-categories, resp. of spaces, with their projections and the maps from the values.
* `InfinityCat.IsClassifyingEquivalence p q e`, `InfinityCat.IsClassifyingEquivalenceOfSpaces`:
  `e` exhibits `q` as classified by `p`.
* `InfinityCat.sectionSpace q`, `InfinityCat.sectionSpace.eval`: all sections of `q`, with their
  evaluations.
* `InfinityCat.Spaces.space`, `InfinityCat.Spaces.map`: the space that an object of the
  infinity-category of spaces is, and the map that an edge is.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite
  CartesianMonoidalCategory SSet

namespace InfinityCat

/-- The simplicial functor from infinity-categories, with cores as mapping objects, to
simplicial sets. -/
noncomputable def CatObj.forget : EnrichedFunctor SSet.{u} CatObj.{u} SSet.{u} where
  obj X := X.carrier
  map X Y := (CatObj.mappingSpace X Y).ι
  map_id X := by
    apply (SSet.unitHomEquiv _).injective
    rfl
  map_comp X Y Z := rfl

/-- The inclusion of Kan complexes in simplicial sets as a simplicial functor. -/
noncomputable def kanForget : EnrichedFunctor SSet.{u}
    (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) SSet.{u} where
  obj X := X.obj
  map X Y := 𝟙 (sHom X.obj Y.obj)
  map_id X := Category.comp_id _
  map_comp X Y Z := (Category.comp_id _).trans
    ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm

namespace Spaces

/-- The space that an object of the infinity-category of spaces is.

See more: lurie-htt p.69 -/
noncomputable def space (x : infinityCategoryOfSpaces.{u} _⦋0⦌) : SSet.{u} :=
  kanForget.obj ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) _
    from x).obj ⟨⟨0⟩⟩)

/-- The map underlying a `1`-simplex of the infinity-category of spaces. -/
noncomputable def mapOf (s : infinityCategoryOfSpaces.{u} _⦋1⦌) :
    space (infinityCategoryOfSpaces.{u}.δ 1 s) ⟶ space (infinityCategoryOfSpaces.{u}.δ 0 s) :=
  ((CoherentNerve.underlying (s)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).hom

/-- The map of spaces that an edge of the infinity-category of spaces is.

See more: lurie-htt p.69 -/
noncomputable def map {x y : infinityCategoryOfSpaces.{u} _⦋0⦌} (e : Edge x y) : space x ⟶ space y :=
  eqToHom (congrArg space e.src_eq.symm) ≫ mapOf e.edge ≫ eqToHom (congrArg space e.tgt_eq)

end Spaces

variable {K : SSet.{u}}

section Categories

variable (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The unstraightening of a diagram `p : K ⟶ CatInfty` of infinity-categories: the simplicial
set of elements of the values of `p`, the pullback to `K` of the universal coCartesian
fibration.

See more: lurie-htt p.228 ; lurie-htt p.229
Convention: covariant, with fibres the values up to equivalence and not their opposites, as in InfinityCat.elements. -/
noncomputable def catElements : SSet.{u} :=
  elements CatObj.forget p

/-- The projection of the unstraightening to the base.

See more: lurie-htt p.229 -/
noncomputable def catElements.proj : catElements p ⟶ K :=
  elements.proj CatObj.forget p

/-- The comparison map from the infinity-category at a vertex `k` of a diagram to the
unstraightening, with image in the fibre over `k`.

See more: lurie-htt p.228 -/
noncomputable def catElements.inclusion (k : K _⦋0⦌) :
    (CatInfty.obj (p.app _ ⟨k⟩)).obj ⟶ catElements p :=
  elements.fibreInclusion CatObj.forget p k ≫ Subcomplex.ι _

/-- The map `e` from the unstraightening of the diagram `p` exhibits `q : X ⟶ K` as a
coCartesian fibration *classified by `p`*: `q` is a coCartesian fibration and `e` is an
equivalence over `K`.

See more: lurie-htt p.229
Convention: the coCartesian case is read with fibres equivalent to the values of p, as the source uses it, not to their opposites. -/
def IsClassifyingEquivalence {X : SSet.{u}} (q : X ⟶ K) (e : catElements p ⟶ X) : Prop :=
  IsCoCartesianFibration q ∧ IsEquivalenceOver (catElements.proj p) q e

end Categories

section Spaces

variable (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u})

/-- The unstraightening of a diagram `p : K ⟶ Spaces`: the simplicial set of elements of the
values of `p`, the pullback to `K` of the universal left fibration.

See more: lurie-htt p.229 ; lurie-htt p.230
Convention: covariant, as in InfinityCat.elements; the values are Kan complexes and mapping objects are the simplicial sets of all maps. -/
noncomputable def spaceElements : SSet.{u} :=
  elements kanForget p

/-- The projection of the unstraightening of a diagram of spaces to the base.

See more: lurie-htt p.229 -/
noncomputable def spaceElements.proj : spaceElements p ⟶ K :=
  elements.proj kanForget p

/-- The comparison map from the space at a vertex `k` of a diagram to the unstraightening, with
image in the fibre over `k`.

See more: lurie-htt p.230 -/
noncomputable def spaceElements.inclusion (k : K _⦋0⦌) :
    Spaces.space (p.app _ ⟨k⟩) ⟶ spaceElements p :=
  elements.fibreInclusion kanForget p k ≫ Subcomplex.ι _

/-- The map `e` from the unstraightening of a diagram of spaces `p` exhibits `q : X ⟶ K` as a
left fibration *classified by `p`*: `q` is a left fibration and `e` is an equivalence over `K`.

See more: lurie-htt p.230 ; lurie-htt p.229 -/
def IsClassifyingEquivalenceOfSpaces {X : SSet.{u}} (q : X ⟶ K) (e : spaceElements p ⟶ X) :
    Prop :=
  SSet.leftFibrations q ∧ IsEquivalenceOver (spaceElements.proj p) q e

end Spaces

section Sections

variable {X : SSet.{u}}

/-- The simplicial set of all sections of `q : X ⟶ K`: the simplices of `Fun (K, X)` that lie
over the identity of `K`.

See more: lurie-htt p.234
Convention: defined for every map; for a left fibration it is the space of sections of the source. -/
noncomputable def sectionSpace (q : X ⟶ K) : ((ihom K).obj X).Subcomplex :=
  (Subcomplex.ofSimplex (homVertexEquiv K K (𝟙 K))).preimage ((ihom K).map q)

/-- Evaluation of sections at a vertex `k`.

See more: lurie-htt p.234 -/
noncomputable def sectionSpace.eval (q : X ⟶ K) (k : K _⦋0⦌) :
    (sectionSpace q : SSet.{u}) ⟶ X :=
  lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (sectionSpace q).ι

end Sections

end InfinityCat
