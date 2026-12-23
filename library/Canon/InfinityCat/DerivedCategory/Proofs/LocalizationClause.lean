import Canon.InfinityCat.DerivedCategory.Proofs.Rectification
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# The derived infinity-category as the localisation of chain complexes

For a Grothendieck abelian category the derived infinity-category is the localisation of the
nerve of all chain complexes at quasi-isomorphisms, by a map that restricts on fibrant complexes
to their inclusion up to natural equivalence.

## Main results

* `InfinityCat.exists_isLocalization_derivedInfinityCategory`
-/

universe w v u

open CategoryTheory Simplicial SSet

namespace InfinityCat

/-- The derived infinity-category is the localisation of all chain complexes at
quasi-isomorphisms, compatibly with the inclusion of the fibrant ones. -/
theorem exists_isLocalization_derivedInfinityCategory (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] :
    ∃ L : nerve (ChainComplex A ℤ) ⟶ derivedInfinityCategory A,
      IsLocalization L {e | QuasiIso (e : ComposableArrows (ChainComplex A ℤ) 1).hom} ∧
        AreNaturallyEquivalentOver (stdSimplex.isTerminalObj₀.from (derivedInfinityCategory A))
          (nerveMap (IsFibrantComplex A).ι ≫ L) (derivedOfFibrant A) := by
  obtain ⟨L, hL, hι⟩ :=
    exists_isLocalization_chainComplex.{w} A (isLocalizationAt_derivedOfFibrant A)
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (derivedInfinityCategory A)) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  obtain ⟨h, h₀, h₁, hh⟩ := CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
    (CobordismGeneral.Localisation.natEquiv_symm hι)
  exact ⟨L, hL, areNaturallyEquivalentOver_of_transformation h h₀ h₁
    (stdSimplex.isTerminalObj₀.hom_ext _ _) hh⟩

end InfinityCat
