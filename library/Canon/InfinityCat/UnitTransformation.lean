import Canon.AlgebraicTopology.Quasicategory.MapSpace
import Canon.InfinityFoundations.HomotopyEquivalence

/-!
# Unit transformations and left adjoints

For a functor `G : D ⟶ C` of infinity-categories an edge `e : c ⟶ G d` of `C` sends a morphism
`g : d ⟶ y` of `D` to a composite of `e` with `G g`.  On mapping spaces this is a map
`Map(d, y) ⟶ Map(c, G y)`, unique up to homotopy, recorded here by a family of `2`-simplices that
witness the composites.  The edge is a universal arrow when these maps are homotopy equivalences.
A unit transformation for a pair `(F, G)` is a transformation from the identity to `G ∘ F` all of
whose components are universal arrows, and `F` is left adjoint to `G` when one exists.

## Main definitions

* `InfinityCat.IsComparisonMap G e y φ`: the map `φ` sends a morphism to a composite of `e` with
  its image under `G`.
* `InfinityCat.IsUniversalArrow G e`: the edge `e` is a universal arrow to `G`.
* `InfinityCat.IsUnitTransformation F G u`: `u` is a unit transformation for `(F, G)`.
* `InfinityCat.IsLeftAdjoint F G`: the functor `F` is left adjoint to `G`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The tautological family of edges on a mapping space: a simplex of `Map(a, b)` at a point of
the interval. -/
noncomputable def mapSpaceEval (C : SSet.{u}) (a b : C _⦋0⦌) :
    SSet.mapSpace C a b ⊗ Δ[1] ⟶ C :=
  ((Limits.pullback.fst _ _ : SSet.mapSpace C a b ⟶ (ihom Δ[1]).obj C) ▷ Δ[1]) ≫
    lift (snd _ _) (fst _ _) ≫ (ihom.ev Δ[1]).app C

/-- The map `φ : Map(d, y) ⟶ Map(c, G y)` is a comparison map of the edge `e : c ⟶ G d` when a
family of `2`-simplices of `C`, indexed by `Map(d, y)`, has `e` as its first edge, the image
under `G` of the morphism as its second edge and the value of `φ` as its long edge: so `φ` is the
action of `G` followed by precomposition with `e`. -/
def IsComparisonMap (G : D ⟶ C) {c : C _⦋0⦌} {d : D _⦋0⦌} (e : Edge c (G.app _ d))
    (y : D _⦋0⦌) (φ : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (G.app _ y)) : Prop :=
  ∃ σ : SSet.mapSpace D d y ⊗ Δ[2] ⟶ C,
    (_ ◁ stdSimplex.δ 2) ≫ σ = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
      (_ ◁ stdSimplex.δ 0) ≫ σ = mapSpaceEval D d y ≫ G ∧
      (_ ◁ stdSimplex.δ 1) ≫ σ = (φ ▷ Δ[1]) ≫ mapSpaceEval C c (G.app _ y)

/-- An edge `e : c ⟶ G d` is a universal arrow from `c` to `G` when for every object `y` of `D`
applying `G` and precomposing with `e` is a homotopy equivalence `Map(d, y) ⟶ Map(c, G y)`. -/
def IsUniversalArrow (G : D ⟶ C) {c : C _⦋0⦌} {d : D _⦋0⦌} (e : Edge c (G.app _ d)) : Prop :=
  ∀ y : D _⦋0⦌, ∃ φ : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (G.app _ y),
    IsComparisonMap G e y φ ∧ InfinityFoundations.IsHomotopyEquivalence φ

/-- A map `u : C × Δ[1] ⟶ C` is a *unit transformation* for the pair of functors `F : C ⟶ D`,
`G : D ⟶ C` when it runs from the identity of `C` to `F` followed by `G` and, for all objects
`x` of `C` and `y` of `D`, the composite `Map(F x, y) ⟶ Map(G F x, G y) ⟶ Map(x, G y)` of the
action of `G` and precomposition with the component of `u` at `x` is a homotopy equivalence. For
quasicategories the composite on mapping spaces exists and is unique up to homotopy
(`InfinityCat.UnitTransformationSanity.exists_isComparisonMap_unique`), so it does not matter which
one is taken.

See more: lurie-htt p.360
Convention: C and D are any simplicial sets, the infinity-categories being the quasicategories among them, for which a composite in mapping spaces is defined up to homotopy: here some composite, witnessed by 2-simplices, is asked to be a homotopy equivalence, and then every one is. -/
def IsUnitTransformation (F : C ⟶ D) (G : D ⟶ C) (u : C ⊗ Δ[1] ⟶ C) : Prop :=
  ι₀ ≫ u = 𝟙 C ∧ ι₁ ≫ u = F ≫ G ∧
    ∀ x : C _⦋0⦌, ∃ e : Edge x (G.app _ (F.app _ x)),
      e.edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ u) ∧ IsUniversalArrow G e

/-- The functor `F : C ⟶ D` is *left adjoint* to `G : D ⟶ C`, and `G` right adjoint to `F`,
when there is a unit transformation for the pair `(F, G)`.  For quasicategories this holds exactly
when `F` and `G` are the two functors associated to one map `M ⟶ Δ[1]` that is a Cartesian and a
coCartesian fibration, which is Lurie's definition of an adjunction
(`InfinityCat.isLeftAdjoint_iff_areAdjointFunctors`).

See more: lurie-htt p.361 ; lurie-htt p.360
Convention: adjointness is taken in the form of a unit transformation (HTT 5.2.2.8), for any simplicial sets; for quasicategories this is the usual notion. -/
def IsLeftAdjoint (F : C ⟶ D) (G : D ⟶ C) : Prop :=
  ∃ u : C ⊗ Δ[1] ⟶ C, IsUnitTransformation F G u

end InfinityCat
