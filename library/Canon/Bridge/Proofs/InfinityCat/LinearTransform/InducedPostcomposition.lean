import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.AdjunctionOfDualisables
import Canon.InfinityCat.InducedModuleMap
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LinearTransform.Inverse

/-!
# Maps of tensored infinity-categories induced by equivalences

A monoidal equivalence `w : B ⟶ B'` under `A` induces a linear functor of `B` and `B'`, as
tensored over `A`, that is an equivalence on underlying infinity-categories, as the marked source
identifies these with `B` and `B'`.  So following colimit-preserving linear functors by it is an
equivalence.

## Main results

* `InfinityCat.IsMonoidalFunctor.exists_isInducedModuleMap_underlying`
* `InfinityCat.IsMonoidalFunctor.exists_isInducedModuleMap_isEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A B B' M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}
  {q' : B' ⟶ NDelta.{u} 1} {g : A ⟶ B} {g' : A ⟶ B'} {v : B ⟶ B'} {r : M ⟶ A}

namespace IsMonoidalFunctor

open leftModuleOfFunctor in
/-- **A monoidal equivalence induces an equivalence of modules**: a linear functor that is an
equivalence on underlying infinity-categories. -/
theorem exists_isInducedModuleMap_underlying (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hq' : IsDeltaMonoidal 1 q') (hg : IsMonoidalFunctor p q g)
    (hv : IsMonoidalFunctor q q' v) (hve : IsEquivalence v) (hgv : g ≫ v = g') :
    ∃ (S : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q' g')
      (hl : IsLinearFunctor p (toAlgebra q g) (toAlgebra q' g') S),
      IsInducedModuleMap q q' g g' v S ∧ IsEquivalence hl.underlying := by
  subst hgv
  have hpc := hp.isCoCartesianFibration
  have hqc := hq.isCoCartesianFibration
  have hqc' := hq'.isCoCartesianFibration
  have hg' : IsMonoidalFunctor p q' (g ≫ v) :=
    ⟨hg.comp_proj hv, fun e he => hv.2 _ (hg.2 e he)⟩
  obtain ⟨S, hS, hSa⟩ := hv.exists_moduleMap g
  have hl := isLinearFunctor_moduleMap hS hSa hv hg hpc hqc hqc'
  have := hqc.1
  have := hqc'.1
  have := quasicategory_nDelta_one.{u}
  have hfib : IsEquivalence (fibreMap v hv.1 (NDelta.corolla 1)) :=
    (hve.isEquivalenceOver hqc hqc' hv.1).isEquivalence_fibreMap _
  refine ⟨S, hl, ⟨hS, hSa⟩, (isEquivalence_fibreSource hp hq' hg').of_comp_right ?_⟩
  rw [underlying_moduleMap_fibreSource hSa hv hg hl]
  exact (isEquivalence_fibreSource hp hq hg).comp hfib

open leftModuleOfFunctor in
/-- **Following linear functors by the map induced by a monoidal equivalence is an
equivalence.** -/
theorem exists_isInducedModuleMap_isEquivalence (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hq' : IsDeltaMonoidal 1 q') (hg : IsMonoidalFunctor p q g)
    (hv : IsMonoidalFunctor q q' v) (hve : IsEquivalence v) (hgv : g ≫ v = g')
    (hM : IsCoCartesianFibration (r ≫ p)) :
    ∃ (S : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q' g')
      (c : (cocontinuousLinearFunctors.{w} p r (toAlgebra q g) : SSet.{u}) ⟶
        cocontinuousLinearFunctors.{w} p r (toAlgebra q' g')),
      IsInducedModuleMap q q' g g' v S ∧ IsEquivalence c ∧
        c ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom M).map S := by
  obtain ⟨S, hl, hS, hu⟩ := exists_isInducedModuleMap_underlying hp hq hq' hg hv hve hgv
  obtain ⟨hT, hT', -⟩ := id hu
  have hg' : IsMonoidalFunctor p q' g' :=
    hgv ▸ ⟨hg.comp_proj hv, fun e he => hv.2 _ (hg.2 e he)⟩
  exact ⟨S, cocontinuousPostcomposition hl hu.preservesSmallColimits, hS,
    hl.isEquivalence_cocontinuousPostcomposition (hg.isLeftTensored_module hp hq)
      (hg'.isLeftTensored_module hp hq') hu hM hu.preservesSmallColimits, rfl⟩

end IsMonoidalFunctor

end InfinityCat
