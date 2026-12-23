import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.LanglandsStatement.MarkedSubsets

/-!
# Crystals on functors of points

A functor of points to sets has a de Rham prestack, and this is functorial, strictly.  So crystals
form a strict theory of sheaves with pullback on functors of points, and marked contractibility
holds for them: if pullback along `F × Ran X ⟶ F` is fully faithful for every `F`, then so is
pullback from the tuples of marks to the finite subsets of `X` with the marks in them.

## Main results

* `DerivedGeometry.functorDeRham`: the de Rham prestack of a functor of points, as a functor.
* `DerivedGeometry.full_and_faithful_qcohHo_markedSubsets`: marked contractibility for crystals.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The de Rham prestack of a functor of points to sets, functorially. -/
def functorDeRham : (CommAlgCat.{u} k ⥤ Type u) ⥤ Prestack k where
  obj F := (ClassicalPrestack.ofFunctor F).deRham
  map α := ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α)
  map_id F := by
    apply ObjectProperty.hom_ext
    ext1
    ext d ⟨⟨x, a⟩, h⟩
    exact Subtype.ext (Prod.ext (ComposableArrows.ext (fun i => by simp; rfl) fun i hi => by
      apply CategoryOfElements.ext; rfl) rfl)
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    ext1
    ext d ⟨⟨x, a⟩, h⟩
    rfl

variable {k} [Algebra ℚ k]

/-- Marked contractibility for crystals: pullback from the tuples of marks to the finite subsets
with marks in them is fully faithful on homotopy categories as soon as pullback along every
projection forgetting a finite subset is. -/
theorem full_and_faithful_qcohHo_markedSubsets {X : CommAlgCat.{u} k ⥤ Type u} {ι : Type u}
    [Finite ι] (Z : Subfunctor (FunctorToTypes.prod (finiteSubsets X) (marks X ι)))
    (hmem : ∀ (S : CommAlgCat.{u} k)
      (p : (FunctorToTypes.prod (finiteSubsets X) (marks X ι)).obj S),
      Set.range p.2 ⊆ p.1.1 → p ∈ Z.obj S)
    (hmono : ∀ (S : CommAlgCat.{u} k)
      (p p' : (FunctorToTypes.prod (finiteSubsets X) (marks X ι)).obj S),
      p.1.1 ⊆ p'.1.1 → p.2 = p'.2 → p ∈ Z.obj S → p' ∈ Z.obj S)
    (hX : ∀ F : CommAlgCat.{u} k ⥤ Type u,
      (Prestack.qcohHo.map ((functorDeRham k).map
          (FunctorToTypes.prod.fst (F := F) (G := finiteSubsets X))).op).toFunctor.Full ∧
        (Prestack.qcohHo.map ((functorDeRham k).map
          (FunctorToTypes.prod.fst (F := F) (G := finiteSubsets X))).op).toFunctor.Faithful) :
    (Prestack.qcohHo.map ((functorDeRham k).map
        (Z.ι ≫ FunctorToTypes.prod.snd)).op).toFunctor.Full ∧
      (Prestack.qcohHo.map ((functorDeRham k).map
        (Z.ι ≫ FunctorToTypes.prod.snd)).op).toFunctor.Faithful :=
  full_and_faithful_markedSubsets Z hmem hmono ((functorDeRham k).op ⋙ Prestack.qcohHo) hX

end DerivedGeometry
