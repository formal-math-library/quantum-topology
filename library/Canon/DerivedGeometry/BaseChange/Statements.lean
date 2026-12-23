import Canon.DerivedGeometry.BaseChange
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.InfinityCat.ExchangeEquivalence
import Canon.InfinityCat.ProjectionMap
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations

/-!
# Base change and the projection formula

For a perfect morphism, and for a map of perfect Artin stacks, pushforward of quasi-coherent
sheaves, the right adjoint of pullback, preserves colimits, satisfies the projection formula, and
commutes with pullback along every map of prestacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat

namespace DerivedGeometry

open Prestack SymmetricMonoidalInfinityCategory in
/-- **Base change and projection formula.**  Let `f : X ⟶ Y` be a perfect morphism, or a map of
perfect Artin stacks, over a field of characteristic zero.  Pullback along `f` has a right
adjoint, and every right adjoint `f_*` preserves small colimits; every projection map
`f_* M ⊗ N → f_* (M ⊗ f^* N)` is an equivalence; and for every map `g : Y' ⟶ Y`, with
`f' : X' ⟶ Y'` and `g' : X' ⟶ X` the projections of the fibre product, the exchange map
`g^* f_* → f'_* g'^*` is an equivalence.

Catalogue: qt-thm-w-gl-base-change-and-projection-formula
First proved or stated (we believe): Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry.
See more: ben-zvi-francis-nadler-integral-transforms p.20
Convention: sheaves form infinity-categories through coCartesian fibrations over pointed finite sets; f_* is any right adjoint of pullback; fibre products are taken by fibrewise paths, whose paths give the commutation of the square of pullbacks. -/
theorem base_change_and_projection_formula (k : Type u) [Field k] [CharZero k]
    {X Y : Prestack k} (f : X ⟶ Y)
    (hf : FurtherTheory.IsPerfectMorphism f ∨ IsPerfectArtinStack X ∧ IsPerfectArtinStack Y) :
    ∃ (hY₀ : Quasicategory (QCoh Y : SSet.{u + 1})) (hX₀ : Quasicategory (QCoh X : SSet.{u + 1}))
      (hCY : IsSymmetricMonoidal (qcohProj Y)) (hCX : IsSymmetricMonoidal (qcohProj X))
      (hF : IsSymmetricMonoidalFunctor ⟨_, qcohProj Y, hCY⟩ ⟨_, qcohProj X, hCX⟩ (pullback f)),
      let F : (⟨_, hY₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩ :=
        ObjectProperty.homMk (underlyingPullback f)
      (∃ G, Nonempty (InfinityCat.Adjunction F G)) ∧
      ∀ (G : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩) (adj : InfinityCat.Adjunction F G),
        SSet.PreservesSmallColimits.{u} G.hom ∧
        SatisfiesProjectionFormula hF adj ∧
        ∀ (Y' : Prestack k) (g : Y' ⟶ Y),
          ∃ (hY' : Quasicategory (QCoh Y' : SSet.{u + 1}))
            (hX' : Quasicategory (QCoh (Prestack.fibreProduct g f) : SSet.{u + 1})),
            let f' : (⟨_, hY'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX'⟩ :=
              ObjectProperty.homMk (underlyingPullback (Prestack.fibreProduct.fst g f))
            (∃ G', Nonempty (InfinityCat.Adjunction f' G')) ∧
            ∀ G' (adj' : InfinityCat.Adjunction f' G'),
              IsExchangeEquivalence adj adj' (ObjectProperty.homMk (underlyingPullback g))
                (ObjectProperty.homMk (underlyingPullback (Prestack.fibreProduct.snd g f)))
                (Prestack.fibreProduct.pullbackTransformation g f) :=
  sorry

end DerivedGeometry
