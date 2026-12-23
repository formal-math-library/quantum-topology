/-
Composites of derived tensor products with bimodules.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Coproducts
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues
import Canon.Lemmas.Algebra.Homology.TotalisationQuasiIso
import Canon.Lemmas.Algebra.Homology.TotalisationDerivedComposite

/-!
# Composites of derived tensor products with bimodules

A natural quasi-isomorphism from the bar complex of `K` followed by the totalised bar complex of
`L` to the bar complex of `N` makes the composite of the derived tensor products with `K` and `L`
the derived tensor product with `N`, compatibly with shifts.
## Main results

* `CategoryTheory.Linear.RightModule.derivedBarCompIso`
-/

universe v

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  {E : Type v} [SmallCategory E] [Preadditive E] [Linear k E]

variable (K : PreBimodule k C D) [IsLinearBimodule K] (L : PreBimodule k D E) [IsLinearBimodule L]
  (N : PreBimodule k C E) [IsLinearBimodule N]

instance : CochainComplex.MapsQuasiIsos (totalisation (bar K)) :=
  ⟨fun f _ => quasiIso_totalisation_bar K f⟩

/-- Totalised bar complexes keep monomorphisms of complexes. -/
instance : (totalisation (bar K)).PreservesMonomorphisms where
  preserves {M M'} f _ := by
    refine @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun n => ?_
    refine ((jointlyReflectIsomorphisms_valueAt
      (k := k) (D := D)).jointlyReflectMonomorphisms.mono_iff
      (((totalisation (bar K)).map f).f n)).2 fun B => ?_
    let Φ := bar K ⋙ (valueAt k B).mapHomologicalComplex (up ℤ)
    let e₀ := totalisationMapIso (valueAt k B) (bar K)
    have e : Arrow.mk ((valueAt k B).map (((totalisation (bar K)).map f).f n)) ≅
        Arrow.mk (((totalisation Φ).map f).f n) :=
      Arrow.isoMk (HomologicalComplex.Hom.isoApp (e₀.symm.app M) n)
        (HomologicalComplex.Hom.isoApp (e₀.symm.app M') n)
        (HomologicalComplex.congr_hom (e₀.inv.naturality f) n).symm
    refine ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e).2
      ((ModuleCat.mono_iff_injective _).2 (totalMap_injective _ (fun p q => ?_) n))
    exact (ModuleCat.mono_iff_injective _).1 (inferInstanceAs
      (Mono ((valueAt k B).map ((HomologicalComplex.eval _ (up ℤ) q).map
        ((bar K).map (f.f p))))))

instance : (bar K ⋙ totalisation (bar L)).PreservesMonomorphisms where
  preserves f _ :=
    Functor.PreservesMonomorphisms.preserves (F := totalisation (bar L)) ((bar K).map f)

variable {K L N}

/-- A natural quasi-isomorphism of composed bar complexes, on all complexes. -/
theorem quasiIso_totalisationMap_bar_comp (θ : bar K ⋙ totalisation (bar L) ⟶ bar N)
    (h : ∀ M, QuasiIso (θ.app M)) (M : CochainComplex (RightModule k C) ℤ) :
    QuasiIso ((totalisationMap θ).app M) :=
  quasiIso_totalisationMap_app_of_jointlyReflect jointlyReflectIsomorphisms_valueAt θ h M

variable [HasDerivedCategory (RightModule k C)] [HasDerivedCategory (RightModule k D)]
  [HasDerivedCategory (RightModule k E)]

/-- **Composites of derived tensor products with bimodules are derived tensor products.** -/
def derivedBarCompIso (θ : bar K ⋙ totalisation (bar L) ⟶ bar N)
    (h : ∀ M, QuasiIso (θ.app M)) :
    derivedTotalisation (bar K) (isInvertedBy_totalisation_bar K) ⋙
        derivedTotalisation (bar L) (isInvertedBy_totalisation_bar L) ≅
      derivedTotalisation (bar N) (isInvertedBy_totalisation_bar N) :=
  derivedTotalisationCompIso _ _ _ θ (quasiIso_totalisationMap_bar_comp θ h)

end CategoryTheory.Linear.RightModule
