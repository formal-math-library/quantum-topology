import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.LineComparison
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.LineTheorem
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.WeylEquivalence
import Canon.InfinityCat.DerivedCategory.Proofs
import Canon.Lemmas.InfinityCat.DerivedCategory.Proofs.RingGenerators

/-!
# The derived infinity-category of the Weyl algebra and crystals on the line

A map out of the derived infinity-category that extends the sections of connections is one out of
a localisation of all complexes that extends the crystals, so it is an equivalence.

## Main results

* `DerivedGeometry.DeRhamLine.isEquivalence_of_derivedOfFibrant`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat
  CobordismGeneral.Localisation

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]
  {L₀ : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ lineSections k}
  {E₀ : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶ lineSections k}

/-- **A map out of the derived infinity-category of Weyl modules that extends the sections of
connections is an equivalence.** -/
theorem isEquivalence_of_derivedOfFibrant
    (hinv : ∀ e, nerveEdges (weylQuasiIsos k) e → (lineSections k).IsInvertibleEdge (L₀.app _ e))
    (hL₀s : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
      (nerveMap (toWeylComplex k) ≫ L₀ ≫ (InfinityCat.underlying _).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k))
    (hE₀L : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
        (finitePointsMap k ▷ InfinityCat.NFin.{u + 1}))
      (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E₀ ≫
        (InfinityCat.underlying _).ι)
      (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L₀ ≫
        (InfinityCat.underlying _).ι)) :
    InfinityCat.IsEquivalence E₀ := by
  obtain ⟨L₁, hL₁, -, hS⟩ := exists_localisation_comparison hinv hL₀s hE₀L
  obtain ⟨hD, -, hp, hst, -⟩ := derivedInfinityCategory_localization_and_tStructure_proved.{u}
    (ModuleCat.{u} (WeylAlgebra k (Fin 1)))
  have := DerivedHo.locallySmall_hoFunctor_moduleCat (R := WeylAlgebra k (Fin 1))
  exact isEquivalence_of_singleSections hL₁ hS hst hp.1

end DerivedGeometry.DeRhamLine

end
