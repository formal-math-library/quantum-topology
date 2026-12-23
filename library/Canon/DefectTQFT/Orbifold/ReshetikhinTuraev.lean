/-
The orbifold of a Reshetikhin–Turaev theory by a special orbifold datum.
-/
import Canon.Bordism.Extended
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.DefectTQFT.Orbifold.Sum
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.TensorCat.Modular

/-!
# The orbifold of a Reshetikhin–Turaev theory

A special orbifold datum `A` in a modular category and a Reshetikhin–Turaev theory `Z` of that
category describe a theory of extended surfaces and bordisms by a state sum: `Z` evaluates the
`A`-decorated foam dual to a triangulation of a bordism, by its ribbonisations and the weights of
its 3-strata, and the space of a triangulated surface is the image of the value of a triangulated
cylinder.  The theory is given here by this description, which determines its spaces
and maps up to exactly one isomorphism; over an algebraically closed field it exists for every datum
(`OrbifoldRTTheory.nonempty`).

## Main definitions

* `DefectTQFT.OrbifoldRTTheory D Z`: an orbifold of `Z` by `D`.
* `DefectTQFT.OrbifoldRTTheory.IsMonoidallyIsomorphic O Z'`: `O` is, as a symmetric monoidal
  functor, isomorphic to the restriction of a theory of graphs to bordisms without graphs.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u u'

namespace DefectTQFT

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- An extended bordism with a ribbon graph between the points dual to triangulations of its ends,
as a decorated cobordism of the same weight: what `Z` is applied to in the state sum. -/
def dualCobordism (D : SpecialOrbifoldDatum k θ) {S S' : ExtendedSurface}
    {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    (W : ExtendedBordismB S S')
    (G : CobordismGraph (S := surfaceWithDualPoints D S τ)
      (S' := surfaceWithDualPoints D S' τ') W.toBordismB) :
    DecoratedCobordism (surfaceWithDualPoints D S τ) (surfaceWithDualPoints D S' τ') :=
  ⟨W.toBordismB, G, W.weight⟩

/-- An extended bordism as a decorated cobordism of the same weight without marked points and
without graph. -/
def plainBordism {S S' : ExtendedSurface} (W : ExtendedBordismB S S') :
    DecoratedCobordism (DecoratedSurface.ofExtended (C := C) S)
      (DecoratedSurface.ofExtended (C := C) S') :=
  DecoratedCobordism.plain rfl rfl W.toBordismB W.weight

/-- The property `P` holds for the **state sums** `Ψ` of the bordism `W` over the triangulations `τ`
and `τ'` of its ends.  There is one for each triangulation of `W` between them and each
ribbonisation of the foam dual to it, with the labels `A`, `T`, `α`, `ᾱ` and `ψ`: the map that `f`
gives to this ribbon graph, times the weights of the 3-strata.  At least one such graph is there,
and `P` holds for the maps of all of them. -/
def OrbifoldRTTheory.ForStateSums {F : DecoratedSurface C → ModuleCat.{v} k}
    (f : ∀ {X Y : DecoratedSurface C}, DecoratedCobordism X Y → (F X ⟶ F Y))
    (D : SpecialOrbifoldDatum k θ) {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (P : (F (surfaceWithDualPoints D S τ) ⟶ F (surfaceWithDualPoints D S' τ')) → Prop) : Prop :=
  let IsFoam (t : BordismTriangulation W.toBordismB τ τ')
      (G : CobordismGraph (S := surfaceWithDualPoints D S τ)
        (S' := surfaceWithDualPoints D S' τ') W.toBordismB) : Prop :=
    D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) G
  (∃ t G, IsFoam t G) ∧ ∀ t G, IsFoam t G → P (D.volumeFactor t • f (dualCobordism D W G))

/-- An **orbifold of the Reshetikhin–Turaev theory `Z`** of a modular category by the special
orbifold datum `D`: the closed theory, on extended surfaces without marked points and on weighted
bordisms without graphs.  Its space on a surface is the limit, over the ordered triangulations of
the surface, of the spaces that `Z` gives to the surface with the points dual to their triangles,
under the maps `Ψ` of the triangulated cylinders.  Its map on a bordism is the one between these
limits that the value of `Z` on the foam dual to a triangulation of the bordism induces, whatever
the triangulation.

Every bordism has such a triangulation with a foam
(`DefectTQFT.OrbifoldRTTheory.exists_triangulation_and_dualGraph`), and glued bordisms go to
composites (`FurtherNotions.DualGraph.map_gluing`).  Over an algebraically closed field all
triangulations of a bordism between given ones of its ends have one map `Ψ`
(`DefectTQFT.OrbifoldRTTheory.exists_forStateSums_eq`), and so the theory exists
(`OrbifoldRTTheory.nonempty`).

See more: crs-orbifolds-reshetikhin-turaev p.34; cmrss-reshetikhin-turaev-tqfts p.22; cmrss-reshetikhin-turaev-tqfts p.17
Convention: no punctures or `C_A`-graphs; skeleta are duals of ordered triangulations, evaluated by `Z` on ribbonisations, and each clause says that there are some; the colimit of cmrss p.22 is the limit of crs p.34, both being `im Ψ`; surfaces have Lagrangian subspaces and bordisms weights, as `Z` needs them. -/
structure OrbifoldRTTheory (D : SpecialOrbifoldDatum k θ) (Z : RTTheory k θ r) where
  /-- The category of `Z` is modular. -/
  isModular : TensorCat.IsModular k θ
  /-- The space of an extended surface. -/
  obj : ExtendedSurface → ModuleCat.{v} k
  /-- The map from the space of a surface to that of the strata dual to a triangulation. -/
  incl : ∀ (S : ExtendedSurface) (τ : OrderedTriangulation S.surface),
    obj S ⟶ Z.obj (surfaceWithDualPoints D S τ)
  /-- These maps commute with the maps of the triangulated cylinders. -/
  incl_transition : ∀ (S : ExtendedSurface) (τ τ' : OrderedTriangulation S.surface),
    OrbifoldRTTheory.ForStateSums Z.map D (⟨BordismB.cylinder S.surface, 0⟩ : ExtendedBordismB S S)
      τ τ' fun Ψ => incl S τ ≫ Ψ = incl S τ'
  /-- The space of a surface is their limit: all maps that commute with those of the triangulated
  cylinders come from exactly one map into it. -/
  existsUnique_lift : ∀ (S : ExtendedSurface) (V : ModuleCat.{v} k)
    (f : ∀ τ : OrderedTriangulation S.surface, V ⟶ Z.obj (surfaceWithDualPoints D S τ)),
    (∀ τ τ' : OrderedTriangulation S.surface, OrbifoldRTTheory.ForStateSums Z.map D
      (⟨BordismB.cylinder S.surface, 0⟩ : ExtendedBordismB S S) τ τ' fun Ψ => f τ ≫ Ψ = f τ') →
      ∃! g : V ⟶ obj S, ∀ τ, g ≫ incl S τ = f τ
  /-- The map of an extended bordism. -/
  map : ∀ {S S' : ExtendedSurface}, ExtendedBordismB S S' → (obj S ⟶ obj S')
  /-- It is induced by the state sum over each triangulation of the bordism. -/
  map_incl : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
    OrbifoldRTTheory.ForStateSums Z.map D W τ τ' fun Ψ => map W ≫ incl S' τ' = incl S τ ≫ Ψ
  /-- The isomorphisms that make the theory monoidal. -/
  μ : ∀ S S' : ExtendedSurface, obj S ⊗ obj S' ≅ obj (S.sum S')
  /-- They are induced by those of `Z`, over every triangulation made of two: the points dual to it
  are always those of both (`DefectTQFT.OrbifoldRTTheorySanity.sum_surfaceWithDualPoints`). -/
  μ_incl : ∀ (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) (σ : OrderedTriangulation (S.sum S').surface),
    (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ τ τ' a b) →
    ∀ h : (surfaceWithDualPoints D S τ).sum (surfaceWithDualPoints D S' τ') =
        surfaceWithDualPoints D (S.sum S') σ,
      (μ S S').hom ≫ incl (S.sum S') σ =
        (incl S τ ⊗ₘ incl S' τ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h)
  /-- The space of the empty surface is the line. -/
  unit : 𝟙_ (ModuleCat.{v} k) ≅ obj ExtendedSurface.empty
  /-- This isomorphism is induced by that of `Z`, as the empty surface has no strata. -/
  unit_incl : ∀ (τ : OrderedTriangulation ExtendedSurface.empty.surface)
    (h : DecoratedSurface.empty = surfaceWithDualPoints D ExtendedSurface.empty τ),
    unit.hom ≫ incl ExtendedSurface.empty τ = Z.unit.hom ≫ eqToHom (congrArg Z.obj h)

namespace OrbifoldRTTheory

/-- The isomorphisms `e` from the spaces `A S` of the extended surfaces to the spaces that `F`
gives to the same surfaces without marked points are **monoidal**: natural in all extended
bordisms, they respect unions and the empty surface. -/
def IsMonoidalIso {A : ExtendedSurface → ModuleCat.{v} k}
    (m : ∀ {S S' : ExtendedSurface}, ExtendedBordismB S S' → (A S ⟶ A S'))
    (μ : ∀ S S' : ExtendedSurface, A S ⊗ A S' ≅ A (S.sum S'))
    (u : 𝟙_ (ModuleCat.{v} k) ≅ A ExtendedSurface.empty)
    {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C']
    {F : DecoratedSurface C' → ModuleCat.{v} k}
    (m' : ∀ {X Y : DecoratedSurface C'}, DecoratedCobordism X Y → (F X ⟶ F Y))
    (μ' : ∀ X Y : DecoratedSurface C', F X ⊗ F Y ≅ F (X.sum Y))
    (u' : 𝟙_ (ModuleCat.{v} k) ≅ F DecoratedSurface.empty)
    (e : ∀ S : ExtendedSurface, A S ≅ F (DecoratedSurface.ofExtended S)) : Prop :=
  (∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'),
    m W ≫ (e S').hom = (e S).hom ≫ m' (plainBordism W)) ∧
  (∀ S S' : ExtendedSurface,
    ∃ h : (DecoratedSurface.ofExtended S).sum (DecoratedSurface.ofExtended S') =
        (DecoratedSurface.ofExtended (S.sum S') : DecoratedSurface C'),
      (μ S S').hom ≫ (e (S.sum S')).hom =
        ((e S).hom ⊗ₘ (e S').hom) ≫ (μ' _ _).hom ≫ eqToHom (congrArg F h)) ∧
  u.hom ≫ (e ExtendedSurface.empty).hom = u'.hom

variable {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r}

/-- The orbifold theory `O` is isomorphic as a symmetric monoidal functor to the restriction of
the theory `Z'` to surfaces without marked points and bordisms without graphs: isomorphisms of
the spaces, natural in all extended bordisms, that respect unions and the empty surface.

Then `O` respects the symmetry (`DefectTQFT.OrbifoldRTTheory.IsMonoidallyIsomorphic.μ_map_sumComm`),
and over the complex numbers it is a topological quantum field theory on extended surfaces
(`DefectTQFT.OrbifoldRTTheory.IsMonoidallyIsomorphic.exists_extendedTQFT`).

See more: cmrss-reshetikhin-turaev-tqfts p.25; cmrss-reshetikhin-turaev-tqfts p.5; carqueville-runkel-introductory-lectures-tqft p.17
Convention: the theorem's equivalence of graph theories, restricted to plain extended bordisms: no marked points and no graphs on either side; a monoidal isomorphism between symmetric monoidal functors respects the symmetry; `Z'` may be a theory of another category. -/
def IsMonoidallyIsomorphic (O : OrbifoldRTTheory D Z) {C' : Type u'} [Category.{v} C']
    [MonoidalCategory C'] [BraidedCategory C'] [RightRigidCategory C'] [Preadditive C']
    [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k} (Z' : RTTheory k θ' r') : Prop :=
  ∃ e : ∀ S : ExtendedSurface, O.obj S ≅ Z'.obj (DecoratedSurface.ofExtended S),
    IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e

end OrbifoldRTTheory

end DefectTQFT
