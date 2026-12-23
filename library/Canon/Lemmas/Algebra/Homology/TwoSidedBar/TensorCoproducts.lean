/-
The tensor product with a bimodule preserves coproducts.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Coproducts
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues

/-!
# The tensor product with a bimodule preserves coproducts

The tensor product with a bimodule is a quotient of a sum of tensor products, so the images of the
summands of a coproduct span it.

## Main results

* the instance of `PreservesColimitsOfShape (Discrete J) (tensorWith K)`.
-/

universe v

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

/-- A functor to modules over a linear category preserves a coproduct if its values do. -/
theorem preservesColimit_of_valueAt {A : Type*} [Category A] {J : Type*} [Category J]
    {F : J ⥤ A} (G : A ⥤ RightModule k D)
    (h : ∀ B, PreservesColimit F (G ⋙ valueAt k B)) : PreservesColimit F G :=
  have : PreservesColimit F (G ⋙ (IsLinearCopresheaf k D).ι) :=
    preservesColimit_of_evaluation _ _ h
  preservesColimit_of_reflects_of_preserves G (IsLinearCopresheaf k D).ι

variable (K : PreBimodule k C D) [IsLinearBimodule K]

/-- The tensor product with a bimodule preserves coproducts. -/
instance (J : Type) : PreservesColimitsOfShape (Discrete J) (tensorWith K) := by
  refine ⟨fun {F} => ?_⟩
  suffices h : ∀ X : J → RightModule k C, PreservesColimit (Discrete.functor X) (tensorWith K) from
    @preservesColimit_of_iso_diagram _ _ _ _ _ _ (Discrete.functor (fun j => F.obj ⟨j⟩)) F _
      Discrete.natIsoFunctor.symm (h _)
  intro X
  refine preservesColimit_of_valueAt _ fun B => ?_
  refine Functor.preservesColimit_of_iSup_range_eq_top _ X (eq_top_iff.2 fun t ht => ?_)
  clear ht
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((valueAt k B).map ((tensorProj K).app (∐ X)))).1 inferInstance t
  have hz : z ∈ ⨆ j, LinearMap.range ((bimoduleSum K ⋙ valueAt k B).map (Sigma.ι X j)).hom :=
    (Functor.iSup_range_map_sigmaι_eq_top (bimoduleSum K ⋙ valueAt k B) X).symm ▸ Submodule.mem_top
  induction hz using Submodule.iSup_induction' with
  | mem j z hz =>
    obtain ⟨y, rfl⟩ := hz
    exact Submodule.mem_iSup_of_mem j ⟨(valueAt k B).map ((tensorProj K).app (X j)) y,
      (congr($(congrArg (valueAt k B).map ((tensorProj K).naturality (Sigma.ι X j))) y)).symm⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

end CategoryTheory.Linear.RightModule

end
