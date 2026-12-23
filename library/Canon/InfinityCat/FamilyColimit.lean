import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Colimits of families of presentable infinity-categories

A coCartesian fibration `p : R ⟶ S` with presentable fibres and colimit-preserving transport
is a diagram in `Pr^L`.  A colimit of it is a presentable infinity-category `C` with a map
`j : R ⟶ C` that preserves colimits on every fibre, inverts coCartesian edges, and is universal
among such maps.  No diagram in `Pr^L` and no straightening has to be chosen.

## Main definitions

* `InfinityCat.IsFamilyCocone p F`: `F` is a cocone in `Pr^L` under the family `p`.
* `InfinityCat.IsFamilyColimit p j`: `j` is a colimit cocone in `Pr^L`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {R S C E : SSet.{u}} (p : R ⟶ S)

/-- The map `F : R ⟶ E` preserves small colimits on each fibre of `p` and carries each
`p`-coCartesian edge to an invertible edge. -/
def IsFamilyCocone (F : R ⟶ E) : Prop :=
  (∀ s : S _⦋0⦌, SSet.PreservesSmallColimits.{w} ((fibre p s).ι ≫ F)) ∧
    ∀ e : R _⦋1⦌, IsCoCartesianEdge p e → IsInvertibleEdge (Edge.mk' (F.app _ e))

/-- The simplices of the maps from `R` to `E` all of whose vertices are cocones under `p`. -/
noncomputable def familyCocones (E : SSet.{u}) : ((ihom R).obj E).Subcomplex :=
  fullSubcomplex ((ihom R).obj E) {x | IsFamilyCocone.{w} p ((homVertexEquiv R E).symm x)}

/-- The simplices of the maps from `C` to `E` all of whose vertices preserve small colimits. -/
noncomputable def colimitPreservingMaps (C E : SSet.{u}) : ((ihom C).obj E).Subcomplex :=
  fullSubcomplex ((ihom C).obj E)
    {x | SSet.PreservesSmallColimits.{w} ((homVertexEquiv C E).symm x)}

/-- A map `j : R ⟶ C` is a *colimit in `Pr^L` of the family `p : R ⟶ S`*: `p` is a coCartesian
fibration with presentable fibres whose transport functors preserve small colimits, `C` is
presentable, `j` preserves small colimits on each fibre and inverts coCartesian edges, and for
every presentable `E` composition with `j` is an equivalence from the colimit-preserving
functors `C ⟶ E` to the functors `R ⟶ E` with these two properties.  For a family that is
classified by a diagram in `PrL` these are the colimit cocones under this diagram in `PrL`
(`InfinityCat.isFamilyColimit_iff_isColimitCocone`, `InfinityCat.exists_isFamilyColimit_iff`).

See more: lurie-htt p.237 ; lurie-htt p.488
Convention: the diagram is given by its coCartesian fibration, as after straightening, and the universal property is that of the corollary on colimits of infinity-categories cut down to colimit-preserving functors between presentable ones; small means `w`-small. -/
def IsFamilyColimit (j : R ⟶ C) : Prop :=
  IsCoCartesianFibration p ∧
    (∀ s : S _⦋0⦌, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre p s : SSet.{u})) ∧
    (∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
      IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T) ∧
    (∃ _ : C.Quasicategory, IsPresentable.{w} C) ∧ IsFamilyCocone.{w} p j ∧
    ∀ (E : SSet.{u}) [E.Quasicategory], IsPresentable.{w} E →
      ∃ Φ : (colimitPreservingMaps.{w} C E : SSet.{u}) ⟶ familyCocones.{w} p E,
        Φ ≫ (familyCocones.{w} p E).ι =
            (colimitPreservingMaps.{w} C E).ι ≫ (MonoidalClosed.pre j).app E ∧
          IsEquivalence Φ

end InfinityCat
