import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.InfinityCat.BilinearDomain.Basic
import Canon.Lemmas.InfinityCat.CocontinuousYoneda
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.FurtherNotions.ModuleTensor.ToFibre

/-!
# Linear functors between tensor products of modules

A colimit-preserving linear functor from a tensor product of two modules that takes its functor of
pairs to that of another tensor product is an equivalence.

## Main results

* `InfinityCat.IsModuleTensorProduct.isEquivalence_fibreMap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V N M T T' : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}
  {sT' : T' ⟶ NMarked.{u} Unit} {rT' : T' ⟶ V}

/-- **A linear functor between tensor products of the same modules**, compatible with the functors
of pairs, is an equivalence. -/
theorem IsModuleTensorProduct.isEquivalence_fibreMap {P : modulePairs sN rN sM rM ⟶ T}
    (hP : IsModuleTensorProduct.{w} q sN rN sM rM sT rT P) {F : T ⟶ T'}
    (hF : IsCocontinuousModuleFunctor.{w} sT rT sT' rT' F)
    (hPF : IsModuleTensorProduct.{w} q sN rN sM rM sT' rT' (P ≫ F)) :
    IsEquivalence (fibreMap F hF.2.1 (NMarked.pt 0)) := by
  obtain ⟨-, _, _, hT, -, Q, ⟨j, G, ⟨h₁, h₂, h₃⟩, hG⟩, hb, hu⟩ := hP
  obtain ⟨-, _, _, hT', -, Q', ⟨j', G', ⟨h₁', h₂', h₃'⟩, hG'⟩, hb', hu'⟩ := hPF
  obtain ⟨-, hs, hc, hl⟩ := hF
  obtain rfl : j = j' := bilinearDomain.hom_ext (h₂.trans h₂'.symm) (h₁.trans h₁'.symm)
    (h₃.trans h₃'.symm)
  have := hT.1.isCoCartesianFibration.1
  have := hT'.1.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sT' (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have hQ := FurtherNotions.IsTransportToFibre.comp_right ⟨G, hG⟩ F hs hc
  have e : AreNaturallyEquivalent (Q ≫ fibreMap F hs (NMarked.pt 0)) Q' :=
    hQ.areNaturallyEquivalent hT'.1.isCoCartesianFibration ⟨G', hG'⟩
      (by rw [Category.assoc]; exact AreNaturallyEquivalentOver.refl _ _)
  obtain ⟨R, hR, hRe⟩ := hu (fibre sT (NMarked.pt 0)) inferInstance
    (FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK =>
      hT.hasColimitsOfShape_fibre hK)
  obtain ⟨S, hS, hSe⟩ := hu' (fibre sT (NMarked.pt 0)) inferInstance
    (FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK =>
      hT.hasColimitsOfShape_fibre hK)
  obtain ⟨S', hS', hSe'⟩ := hu' (fibre sT' (NMarked.pt 0)) inferInstance
    (FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK =>
      hT'.hasColimitsOfShape_fibre hK)
  obtain ⟨ψ, hψ, eψ⟩ := CocontinuousRestriction.exists_factor hS hSe (G := Q)
    ((vertex_mem_fullSubcomplex_iff _).2
      (show IsBalancedCocontinuous.{w} _ _ _ _ by rwa [Equiv.symm_apply_apply]))
  refine ⟨inferInstance, inferInstance, ψ, ?_, ?_⟩
  · refine CocontinuousRestriction.areNaturallyEquivalent hR hRe
      (PresentableObj.preservesSmallColimits_id _)
      (PresentableObj.preservesSmallColimits_comp hl hψ) ?_
    rw [Category.comp_id, ← Category.assoc]
    exact ((e.comp_right ψ).trans eψ).symm
  · refine CocontinuousRestriction.areNaturallyEquivalent hS' hSe'
      (PresentableObj.preservesSmallColimits_comp hψ hl)
      (PresentableObj.preservesSmallColimits_id _) ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (eψ.comp_right _).trans e

end InfinityCat
