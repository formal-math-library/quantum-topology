import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Basic
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.InfinityCat.ModuleExteriorProduct
import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.FunctorModule.Map
import Canon.Lemmas.InfinityCat.LeftModuleConservative

/-!
# Functoriality of modules of symmetric monoidal functors

A symmetric monoidal functor `h : B ⟶ T` under `V` is a linear functor from `B`, as a module over
`V`, to `T`, and `fB : V ⟶ B` is one from `V`, as a module over itself, to `B`.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.4.

## Main results

* `InfinityCat.functorModule.exists_underlying_square_map`,
  `InfinityCat.functorModule.exists_underlying_square_ofSelf`: on underlying infinity-categories
  they are the functors.
* `InfinityCat.functorModule.isCocontinuousModuleFunctor_map`,
  `InfinityCat.functorModule.isCocontinuousModuleFunctor_ofSelf`: they are colimit-preserving and
  linear when the symmetric monoidal functors preserve colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V B T : SSet.{u}} {q : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}}
  {fB : V ⟶ B} {fT : V ⟶ T} {h : B ⟶ T}

namespace functorModule

variable (hh : IsSymMonFunctor qB qT h) (e : fB ≫ h = fT) (hf : IsSymMonFunctor q qB fB)

/-- The underlying infinity-category of `B` as a module over `V` is that of `B`. -/
theorem exists_isEquivalence_underlying (hV : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal qB)
    (hfB : IsSymMonFunctor q qB fB) :
    ∃ S : (fibre (toBase qB fB) (NMarked.pt 0) : SSet.{u}) ⟶ underlying qB,
      IsEquivalence S ∧ S ≫ (underlying qB).ι =
        (fibre (toBase qB fB) (NMarked.pt 0)).ι ≫ pullback.fst _ _ ≫
          selfModule.arrow qB ≫ arrowEnd B 0 := by
  obtain ⟨S, hS, hSι⟩ := selfModule.exists_isEquivalence_underlying hB
  refine ⟨fibreMap (pullback.fst _ _) rfl _ ≫ S,
    ((selfModule.isCommutativeModule hB).isEquivalence_fibreMap_restrictAlong hV hfB).comp hS, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hSι).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfModule.arrow qB ≫ arrowEnd B 0)
    (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _))

/-- A map that is, read through equivalences, one that preserves colimits preserves them. -/
theorem preservesSmallColimits_of_square {X Y X' Y' : SSet.{u}} [Quasicategory Y] {S : X ⟶ X'}
    (hS : IsEquivalence S) {S' : Y ⟶ Y'} (hS' : IsEquivalence S') {G : X' ⟶ Y'}
    (hG : SSet.PreservesSmallColimits.{w} G) {F : X ⟶ Y} (e : F ≫ S' = S ≫ G) :
    SSet.PreservesSmallColimits.{w} F := by
  have : Quasicategory X := hS.1
  have : Quasicategory X' := hS.2.1
  have : Quasicategory Y' := hS'.2.1
  exact preservesSmallColimits_of_comp_isEquivalence hS'
    (e ▸ PresentableObj.preservesSmallColimits_comp hS.preservesSmallColimits hG)

/-- The map of modules corresponds to the functor on underlying infinity-categories. -/
theorem exists_underlying_square_map (hV : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal qB)
    (hT : IsSymmetricMonoidal qT) (hfB : IsSymMonFunctor q qB fB)
    (hfT : IsSymMonFunctor q qT fT) :
    ∃ (S : (fibre (toBase qB fB) (NMarked.pt 0) : SSet.{u}) ⟶ underlying qB)
      (S' : (fibre (toBase qT fT) (NMarked.pt 0) : SSet.{u}) ⟶ underlying qT),
      IsEquivalence S ∧ IsEquivalence S' ∧
        fibreMap (map hh e) (map_toBase hh e) _ ≫ S' =
          S ≫ fibreMap h hh.1 (NFin.pt.{u} 1) := by
  obtain ⟨S, hS, hSι⟩ := exists_isEquivalence_underlying hV hB hfB
  obtain ⟨S', hS', hSι'⟩ := exists_isEquivalence_underlying hV hT hfT
  refine ⟨S, S', hS, hS', (cancel_mono (underlying qT).ι).1 ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hSι').trans ?_)
  refine Eq.trans ?_ ((congrArg (S ≫ ·) (show fibreMap h hh.1 (NFin.pt.{u} 1) ≫ (underlying qT).ι =
    (underlying qB).ι ≫ h from Subcomplex.lift_ι _ _)).symm.trans (Category.assoc _ _ _).symm)
  rw [fibreMap, Subcomplex.lift_ι_assoc, reassoc_of% hSι]
  simp only [map, pullback.lift_fst_assoc, Category.assoc, selfModule.map_arrow_assoc,
    map_arrowEnd]

/-- The map out of `V` corresponds to the functor on underlying infinity-categories. -/
theorem exists_underlying_square_ofSelf (hV : IsSymmetricMonoidal q)
    (hB : IsSymmetricMonoidal qB) :
    ∃ (S : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ underlying q)
      (S' : (fibre (toBase qB fB) (NMarked.pt 0) : SSet.{u}) ⟶ underlying qB),
      IsEquivalence S ∧ IsEquivalence S' ∧
        fibreMap (ofSelf hf) (ofSelf_toBase hf) _ ≫ S' =
          S ≫ fibreMap fB hf.1 (NFin.pt.{u} 1) := by
  obtain ⟨S, hS, hSι⟩ := selfModule.exists_isEquivalence_underlying hV
  obtain ⟨S', hS', hSι'⟩ := exists_isEquivalence_underlying hV hB hf
  refine ⟨S, S', hS, hS', (cancel_mono (underlying qB).ι).1 ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hSι').trans ?_)
  refine Eq.trans ?_ ((congrArg (S ≫ ·) (show fibreMap fB hf.1 (NFin.pt.{u} 1) ≫ (underlying qB).ι =
    (underlying q).ι ≫ fB from Subcomplex.lift_ι _ _)).symm.trans (Category.assoc _ _ _).symm)
  rw [fibreMap, Subcomplex.lift_ι_assoc, reassoc_of% hSι]
  simp only [ofSelf, pullback.lift_fst_assoc, Category.assoc, selfModule.map_arrow_assoc,
    map_arrowEnd]

/-- A colimit-preserving symmetric monoidal functor under `V` is a colimit-preserving linear
functor of modules over `V`. -/
theorem isCocontinuousModuleFunctor_map (hV : IsSymmetricMonoidal q)
    (hB : IsSymmetricMonoidal qB) (hT : IsSymmetricMonoidal qT) (hfB : IsSymMonFunctor q qB fB)
    (hfT : IsSymMonFunctor q qT fT)
    (hh₁ : SSet.PreservesSmallColimits.{w} (fibreMap h hh.1 (NFin.pt.{u} 1))) :
    IsCocontinuousModuleFunctor.{w} (toBase qB fB) (toAlgebra qB fB) (toBase qT fT)
      (toAlgebra qT fT) (map hh e) := by
  refine ⟨map_toAlgebra hh e, map_toBase hh e,
    fun x hx => isCoCartesianEdge_map hh e hV hB hT hfB hfT hx, ?_⟩
  obtain ⟨S, S', hS, hS', sq⟩ := exists_underlying_square_map hh e hV hB hT hfB hfT
  have : Quasicategory (fibre (toBase qT fT) (NMarked.pt 0) : SSet.{u}) := hS'.1
  exact preservesSmallColimits_of_square hS hS' hh₁ sq

/-- A colimit-preserving symmetric monoidal functor out of `V` is a colimit-preserving linear
functor from `V` as a module over itself. -/
theorem isCocontinuousModuleFunctor_ofSelf (hV : IsSymmetricMonoidal q)
    (hB : IsSymmetricMonoidal qB)
    (hf₁ : SSet.PreservesSmallColimits.{w} (fibreMap fB hf.1 (NFin.pt.{u} 1))) :
    IsCocontinuousModuleFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q)
      (toBase qB fB) (toAlgebra qB fB) (ofSelf hf) := by
  refine ⟨ofSelf_toAlgebra hf, ofSelf_toBase hf,
    fun x hx => isCoCartesianEdge_ofSelf hf hV hB hx, ?_⟩
  obtain ⟨S, S', hS, hS', sq⟩ := exists_underlying_square_ofSelf hf hV hB
  have : Quasicategory (fibre (toBase qB fB) (NMarked.pt 0) : SSet.{u}) := hS'.1
  exact preservesSmallColimits_of_square hS hS' hf₁ sq

end functorModule

end InfinityCat
