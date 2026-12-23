/-
The uple simplicial space of composite algebras.
-/
import Canon.HigherCat.NFold
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.CompositeAlgebra
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The `(n + 1)`-uple simplicial space of composite algebras

For `p : C ⟶ N((Δⁿ)ᵒᵖ)` we describe the `(n + 1)`-uple simplicial space whose space at the
level `(I, [m])` is the space of chains of `m` composable maps of composite algebras of shape
`I`, with the maps restricting algebras along the morphisms of `Δⁿ` and composing chains with
the morphisms of the simplex category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {n : ℕ} {C : SSet.{u}}

/-- The simplicial set of *composite algebras of shape `I`* in `p : C ⟶ N((Δⁿ)ᵒᵖ)`: inside the
simplicial set of maps from the nerve of the opposite of `Δⁿ_{/I}` to `C`, the simplices of the
simplicial set of algebras all of whose vertices are composite. -/
noncomputable def compositeAlg (p : C ⟶ NDelta.{u} n) (I : Fin n → SimplexCategory) :
    ((ihom (NDelta.over.{u} I)).obj C).Subcomplex :=
  DeltaAlg (NDelta.overProj.{u} I) p ⊓
    fullSubcomplex ((ihom (NDelta.over.{u} I)).obj C)
      {x | DeltaAlg.IsComposite p I ((homVertexEquiv (NDelta.over.{u} I) C).symm x)}

/-- The functor sending an object `I` of the `n`-fold product of the simplex category to the
nerve of the opposite of `Δⁿ_{/I}`, and a morphism to the map given by composition with it. -/
def NDelta.overFunctor (n : ℕ) : (Fin n → SimplexCategory) ⥤ SSet.{u} :=
  DeltaN.lift.{u} n ⋙ Over.mapFunctor (DeltaN.{u} n) ⋙ Cat.opFunctor ⋙ nerveFunctor

end InfinityCat

namespace HigherCat

open InfinityCat

variable {n : ℕ} {C : SSet.{u}}

/-- The functor of `algAmbient` written with functor combinators, from which its functoriality
is read off. -/
noncomputable def algAmbientAux (n : ℕ) : SSet.{u} ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  (Functor.prod' ((initFunctor n).op ⋙ (NDelta.overFunctor.{u} n).op)
      (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n) ⋙ stdSimplex).op ⋙
    Functor.uncurry.obj (MonoidalClosed.internalHom ⋙ Functor.whiskeringLeft _ _ _ ⋙
      (Functor.whiskeringLeft _ _ _).obj MonoidalClosed.internalHom)).flip

/-- The functor sending a simplicial set `C` to the `(n + 1)`-uple simplicial space whose space
at the level `K = (I, [m])` is the simplicial set of maps from the `m`-simplex to the
simplicial set of maps from the nerve of the opposite of `Δⁿ_{/I}` to `C`.  The first `n`
indices form `I` and the last index is `[m]`; the structure maps are given by composition with
the maps of simplices and with the maps between the nerves, and the map induced by a map of
simplicial sets `C ⟶ D` is composition with it. -/
noncomputable def algAmbient (n : ℕ) : SSet.{u} ⥤ NUpleSimplicialSpace.{u} (n + 1) where
  obj C :=
    { obj := fun K => (ihom (stdSimplex.{u}.obj (K.unop (Fin.last n)))).obj
        ((ihom (NDelta.over.{u} ((initFunctor n).obj K.unop))).obj C)
      map := fun {K K'} f =>
        (ihom (stdSimplex.{u}.obj (K.unop (Fin.last n)))).map ((MonoidalClosed.pre
          ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f.unop))).app C) ≫
        (MonoidalClosed.pre (stdSimplex.{u}.map (f.unop (Fin.last n)))).app
          ((ihom (NDelta.over.{u} ((initFunctor n).obj K'.unop))).obj C)
      map_id := ((algAmbientAux n).obj C).map_id
      map_comp := ((algAmbientAux n).obj C).map_comp }
  map φ :=
    { app := fun K => (ihom (stdSimplex.{u}.obj (K.unop (Fin.last n)))).map
        ((ihom (NDelta.over.{u} ((initFunctor n).obj K.unop))).map φ)
      naturality := ((algAmbientAux n).map φ).naturality }
  map_id := (algAmbientAux n).map_id
  map_comp := (algAmbientAux n).map_comp

/-- The space of chains of `m` composable maps of composite algebras of shape `I`, inside the
simplicial set of maps from the `m`-simplex to the simplicial set of maps from the nerve of the
opposite of `Δⁿ_{/I}` to `C`: the image of the level `m` of the classifying diagram of the
simplicial set of composite algebras of shape `I`.  Its vertices are the chains of `m`
composable maps of composite algebras, and its edges are the equivalences between chains. -/
noncomputable def algLevel (p : C ⟶ NDelta.{u} n) (I : Fin n → SimplexCategory)
    (m : SimplexCategory) :
    ((ihom (stdSimplex.{u}.obj m)).obj ((ihom (NDelta.over.{u} I)).obj C)).Subcomplex :=
  Subcomplex.range
    ((show (classifyingDiagram (compositeAlg p I : SSet.{u})).obj (op m) ⟶
        (ihom (stdSimplex.{u}.obj m)).obj (compositeAlg p I : SSet.{u}) from
        (core ((ihom (stdSimplex.{u}.obj m)).obj (compositeAlg p I : SSet.{u}))).ι) ≫
      (ihom (stdSimplex.{u}.obj m)).map (compositeAlg p I).ι)

/-- A map `ι` from an `(n + 1)`-uple simplicial space `Y` to the uple space of all maps from
the nerves of the opposites of the categories `Δⁿ_{/I}` to `C` *embeds `Y` as the uple space of
composite algebras* of `p : C ⟶ N((Δⁿ)ᵒᵖ)` if it is injective at every level and its image at
the level `(I, [m])` is the space of chains of `m` composable maps of composite algebras of
shape `I`. -/
def IsAlgEmbedding (p : C ⟶ NDelta.{u} n) {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (ι : Y ⟶ (algAmbient n).obj C) : Prop :=
  ∀ K : Fin (n + 1) → SimplexCategory,
    Mono (ι.app (op K)) ∧
      Subcomplex.range (ι.app (op K)) =
        algLevel p ((initFunctor n).obj K) (K (Fin.last n))

/-- An `(n + 1)`-uple simplicial space `Y` *is the uple space of composite algebras* of
`p : C ⟶ N((Δⁿ)ᵒᵖ)` if there is a levelwise injective map from `Y` to the `(n + 1)`-uple
simplicial space of all maps from the nerves of the opposites of the categories `Δⁿ_{/I}` to
`C`, whose image at the level `(I, [m])` is the space of chains of `m` composable maps of
composite algebras of shape `I`.  So the space of `Y` at `(I, [m])` is the level `m` of the
classifying diagram of the infinity-category of composite algebras of shape `I`: its points
are the chains of `m` composable maps of such algebras and its paths are the equivalences
between chains.  The structure maps of `Y` restrict algebras along the morphisms of `Δⁿ` and
compose chains with the morphisms of the simplex category.  The fibration over the base whose
fibre over `I` is the infinity-category of composite algebras of shape `I` is described here
by these fibres and restrictions, as a predicate: that restriction preserves composite
algebras, so that such a `Y` exists, is a theorem of the source.  Composite algebras exist
only for a `Δⁿ`-monoidal infinity-category each of whose underlying monoidal
infinity-categories has good relative tensor products; otherwise every level of `Y` is empty.

Convention: this is the source's fibration of composite algebras before the underlying fold Segal space and the completion, straightened: the uple space whose level at a shape I and an ordinal m is the space of chains of m maps of composite algebras of shape I; outside the source's hypotheses it is empty.

See more: haugseng-higher-morita p.65 ; haugseng-higher-morita p.63 -/
def IsAlgUple (p : C ⟶ NDelta.{u} n) (Y : NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  ∃ ι : Y ⟶ (algAmbient n).obj C, IsAlgEmbedding p ι

end HigherCat
