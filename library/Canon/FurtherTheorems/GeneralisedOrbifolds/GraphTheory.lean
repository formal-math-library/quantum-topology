/-
The orbifold graph theory of a Reshetikhin–Turaev theory by a special orbifold datum.
-/
import Canon.DefectTQFT.Orbifold.Sum
import Canon.DefectTQFT.RT.Theory
import Canon.FurtherTheorems.GeneralisedOrbifolds.Foam

/-!
# The orbifold graph theory

A special orbifold datum `A` in a modular category `C` and a Reshetikhin–Turaev theory `Z` of `C`
describe a theory of surfaces with punctures and bordisms with ribbon graphs that are coloured by
the category `C_A` of bimodules with crossings.  The space of a surface is the colimit of the spaces
that `Z` gives to its skeleta, under the maps of the foamified cylinders, and the map of a bordism
is induced by the value of `Z` on each of its foamifications.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.OrbifoldGraphTheory hL Z`: an orbifold graph theory.
* `FurtherTheorems.GeneralisedOrbifolds.IsMonoidalIso m μ u m' μ' u' e`: the isomorphisms `e` of the
  spaces of two graph theories are monoidal and natural.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k]

section Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ} {r : k}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
  (L : (CrossingObject.forget D).LaxMonoidal)

/-- The property `P` holds for the **values of the foamifications** of the bordism `M` between the
skeleta `G` and `G'` of its ends: the maps that `f` gives to their ribbonisations, times the weights
`φ` of their 3-strata. -/
def ForFoams {F : DecoratedSurface C → ModuleCat.{v} k}
    (f : ∀ {X Y : DecoratedSurface C}, DecoratedCobordism X Y → (F X ⟶ F Y))
    {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S') (G : Skeleton S)
    (G' : Skeleton S') (P : (F G.surface ⟶ F G'.surface) → Prop) : Prop :=
  ∀ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
    (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
    IsFoamification θ' L M t Γ → P (D.volumeFactor t •
      f (⟨M.toBordismB, Γ, M.weight⟩ : DecoratedCobordism G.surface G'.surface))

/-- The maps `g` from the spaces of the skeleta of the surface `S` are compatible with the maps `Ψ`
of the foamified cylinders over `S`. -/
def IsCocone {F : DecoratedSurface C → ModuleCat.{v} k}
    (f : ∀ {X Y : DecoratedSurface C}, DecoratedCobordism X Y → (F X ⟶ F Y))
    {S : DecoratedSurface D.CrossingObject} {V : ModuleCat.{v} k}
    (g : ∀ G : Skeleton S, F G.surface ⟶ V) : Prop :=
  ∀ I : DecoratedCobordism S S, I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) →
    ∀ G G' : Skeleton S, ForFoams θ' L f I G G' fun Ψ => Ψ ≫ g G' = g G

variable {θ' L} in
/-- An **orbifold graph theory** of the Reshetikhin–Turaev theory `Z` of a modular category `C` by
the special orbifold datum `D`, on surfaces with punctures and bordisms with ribbon graphs that are
coloured by the category `C_A` with its canonical ribbon structure.  These data determine it, up to
exactly one monoidal isomorphism
(`FurtherTheorems.GeneralisedOrbifolds.OrbifoldGraphTheory.existsUnique_monoidalIso`).

The space on a surface is the colimit, over the skeleta of the surface, of the spaces that `Z` gives
to them, under the maps `Ψ` of the foamified cylinders.  The map on a bordism is the one between
these colimits that the value of `Z` on a foamification induces, whatever the foamification.  So
glued bordisms go to composites: for a simple datum it is the theory of `C_A`
(`FurtherTheorems.GeneralisedOrbifolds.orbifold_isMonoidallyIsomorphic_proved`).  The law about unions
speaks of all surfaces, as two skeleta always make one
(`FurtherTheorems.GeneralisedOrbifolds.exists_skeleton_sum`).

See more: cmrss-reshetikhin-turaev-tqfts p.22; cmrss-reshetikhin-turaev-tqfts p.20
Convention: the skeleta and ribbon diagrams are those of `Skeleton` and `IsRibbonDiagram`; the monoidal structure, which the source takes from its reference, is the one that `Z` induces. -/
structure OrbifoldGraphTheory (hL : D.IsCanonicalStructure θ' L) (Z : RTTheory k θ r) where
  /-- The space of a surface. -/
  obj : DecoratedSurface D.CrossingObject → ModuleCat.{v} k
  /-- The map to it from the space of a skeleton. -/
  proj : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z.obj G.surface ⟶ obj S
  /-- These maps are compatible with those of the foamified cylinders. -/
  isCocone_proj : ∀ S : DecoratedSurface D.CrossingObject,
    IsCocone θ' L Z.map fun G : Skeleton S => proj G
  /-- They form the colimit: compatible maps come from exactly one map. -/
  existsUnique_desc : ∀ (S : DecoratedSurface D.CrossingObject) (V : ModuleCat.{v} k)
    (g : ∀ G : Skeleton S, Z.obj G.surface ⟶ V), IsCocone θ' L Z.map g →
      ∃! h : obj S ⟶ V, ∀ G, proj G ≫ h = g G
  /-- The map of a bordism. -/
  map : ∀ {S S' : DecoratedSurface D.CrossingObject}, DecoratedCobordism S S' → (obj S ⟶ obj S')
  /-- It is induced by the value of `Z` on each foamification. -/
  proj_map : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
    (G : Skeleton S) (G' : Skeleton S'),
    ForFoams θ' L Z.map M G G' fun Ψ => proj G ≫ map M = Ψ ≫ proj G'
  /-- The isomorphisms that make the theory monoidal. -/
  μ : ∀ S S' : DecoratedSurface D.CrossingObject, obj S ⊗ obj S' ≅ obj (S.sum S')
  /-- They are induced by those of `Z`, for every skeleton of a union that is made of two. -/
  proj_μ : ∀ {S S' : DecoratedSurface D.CrossingObject} (G : Skeleton S) (G' : Skeleton S')
    (H : Skeleton (S.sum S')),
    (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) H.triangulation
      G.triangulation G'.triangulation a b) →
    ∀ h : G.surface.sum G'.surface = H.surface,
      (proj G ⊗ₘ proj G') ≫ (μ S S').hom =
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ proj H
  /-- The space of the empty surface is the line. -/
  unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty
  /-- This isomorphism is induced by that of `Z`. -/
  proj_unit : ∀ (H : Skeleton (D := D) DecoratedSurface.empty)
    (h : DecoratedSurface.empty = H.surface),
    unit.hom = Z.unit.hom ≫ eqToHom (congrArg Z.obj h) ≫ proj H

end Orbifold

/-- Two graph theories give the spaces `F S` and `F' S` to the surfaces `S` with punctures coloured
by `V`, the maps `m` and `m'` to the bordisms with ribbon graphs, and are monoidal by `μ`, `u` and
`μ'`, `u'`.  The isomorphisms `e` of the spaces are a **monoidal natural isomorphism** between the
two: natural in all bordisms, they respect unions and the empty surface.

See more: standard; cmrss-reshetikhin-turaev-tqfts p.25 -/
structure IsMonoidalIso {V : Type*} [Category* V] [MonoidalCategory V] [RightRigidCategory V]
    {F F' : DecoratedSurface V → ModuleCat.{v} k}
    (m : ∀ {S S' : DecoratedSurface V}, DecoratedCobordism S S' → (F S ⟶ F S'))
    (μ : ∀ S S' : DecoratedSurface V, F S ⊗ F S' ≅ F (S.sum S'))
    (u : 𝟙_ (ModuleCat.{v} k) ≅ F DecoratedSurface.empty)
    (m' : ∀ {S S' : DecoratedSurface V}, DecoratedCobordism S S' → (F' S ⟶ F' S'))
    (μ' : ∀ S S' : DecoratedSurface V, F' S ⊗ F' S' ≅ F' (S.sum S'))
    (u' : 𝟙_ (ModuleCat.{v} k) ≅ F' DecoratedSurface.empty)
    (e : ∀ S : DecoratedSurface V, F S ≅ F' S) : Prop where
  /-- The isomorphisms are natural. -/
  naturality : ∀ {S S' : DecoratedSurface V} (M : DecoratedCobordism S S'),
    m M ≫ (e S').hom = (e S).hom ≫ m' M
  /-- They respect unions. -/
  tensor : ∀ S S' : DecoratedSurface V,
    (μ S S').hom ≫ (e (S.sum S')).hom = ((e S).hom ⊗ₘ (e S').hom) ≫ (μ' S S').hom
  /-- They respect the empty surface. -/
  unit : u.hom ≫ (e DecoratedSurface.empty).hom = u'.hom

end FurtherTheorems.GeneralisedOrbifolds

end
