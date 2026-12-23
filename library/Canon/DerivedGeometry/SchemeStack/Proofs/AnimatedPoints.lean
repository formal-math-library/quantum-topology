import Canon.DerivedGeometry.DeRhamPrestack
import Canon.Lemmas.DerivedGeometry.SchemeStacks.AnimatedPoints
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# The derived stacks of schemes on ordinary algebras

The points of a scheme on ordinary algebras map to its points over animated algebras.  This natural
map is the transpose of the one with which the derived stacks are chosen, so it is universal among
maps to derived stacks; and if it is an equivalence on ordinary algebras, so is the other.

## Main results

* `DerivedGeometry.exists_toSchemeAnimatedPoints_unit`: the natural map, and what it keeps.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry Limits

namespace DerivedGeometry

theorem mapPullbackAdj_homEquiv_left_fst {C : Type*} [Category* C] {B B' : C} (f : B ⟶ B')
    [HasPullbacksAlong f] (X : Over B) (Y : Over B') (u : (Over.map f).obj X ⟶ Y) :
    ((Over.mapPullbackAdj f).homEquiv X Y u).left ≫ pullback.fst Y.hom f = u.left := by
  rw [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact pullback.lift_fst _ _ _

theorem mapPullbackAdj_homEquiv_left_snd {C : Type*} [Category* C] {B B' : C} (f : B ⟶ B')
    [HasPullbacksAlong f] (X : Over B) (Y : Over B') (u : (Over.map f).obj X ⟶ Y) :
    ((Over.mapPullbackAdj f).homEquiv X Y u).left ≫ pullback.snd Y.hom f = X.hom :=
  Over.w ((Over.mapPullbackAdj f).homEquiv X Y u)

theorem mapPullbackAdj_homEquiv_symm_left {C : Type*} [Category* C] {B B' : C} (f : B ⟶ B')
    [HasPullbacksAlong f] (X : Over B) (Y : Over B') (v : X ⟶ (Over.pullback f).obj Y) :
    (((Over.mapPullbackAdj f).homEquiv X Y).symm v).left = v.left ≫ pullback.fst Y.hom f := by
  rw [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The transpose of a map is an equivalence if the map into another pullback is one. -/
theorem isEquivalence_mapPullbackAdj_homEquiv_left {A B T : SSet.{u}} {f : A ⟶ B} {P : Over A}
    {Y : Over B} {p : T ⟶ Y.left} {q : T ⟶ A} (sq : IsPullback p q Y.hom f)
    (η : (Over.map f).obj P ⟶ Y) {c : P.left ⟶ T} (hc : IsEquivalence c) (h₁ : c ≫ p = η.left)
    (h₂ : c ≫ q = P.hom) : IsEquivalence ((Over.mapPullbackAdj f).homEquiv P Y η).left := by
  have := hc.2.1
  refine Eq.mp (congrArg IsEquivalence (pullback.hom_ext ?_ ?_))
    (hc.comp (isEquivalence_of_isIso sq.isoPullback.hom))
  · rw [Category.assoc, sq.isoPullback_hom_fst, h₁, mapPullbackAdj_homEquiv_left_fst]
  · rw [Category.assoc, sq.isoPullback_hom_snd, h₂, mapPullbackAdj_homEquiv_left_snd]

/-- **The points of schemes on ordinary algebras generate their derived stacks.**  The natural map
is universal among maps to derived stacks; it takes the values of the map with which the stack was
chosen, and if it is an equivalence on ordinary algebras, so is that map. -/
theorem exists_toSchemeAnimatedPoints_unit (k : Type u) [CommRing k] :
    ∃ u : schemeOrdinaryPoints k ⟶ schemeAnimatedPoints k, ∀ X,
      IsUniversalMapTo IsDerivedStack (u.app X) ∧
      (u.app X).left = ((schemeAnimatedPointsUnit k).app X).left ≫ pullback.fst _ _ ∧
      (IsEquivalence (schemeOnClassicalPoints (u.app X)) →
        IsEquivalence ((schemeAnimatedPointsUnit k).app X).left) := by
  obtain ⟨u, h⟩ := (Over.mapPullbackAdj (animatedAlgebras.ofAlgebraFunctor k)).exists_transpose_symm
    (Q := schemeAnimatedPoints k) (schemeAnimatedPointsUnit k)
  refine ⟨u, fun X => ?_⟩
  have hX : IsStackifiedKanExtension ((schemeAnimatedPointsUnit k).app X) :=
    Classical.choose_spec (Classical.choose_spec
      (exists_isStackifiedKanExtension_schemePoints k)) X
  have e : (Over.mapPullbackAdj (animatedAlgebras.ofAlgebraFunctor k)).homEquiv _ _ (u.app X) =
      (schemeAnimatedPointsUnit k).app X :=
    (congrArg _ (h X)).trans (Equiv.apply_symm_apply _ _)
  refine ⟨?_, ?_, fun hu => e ▸ isEquivalence_mapPullbackAdj_homEquiv_left
    (isPullback_fibreProduct _ _) _ hu ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _))
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))⟩
  · rw [h X]
    exact hX.2
  · rw [h X]
    exact mapPullbackAdj_homEquiv_symm_left _ _ _ _

end DerivedGeometry
