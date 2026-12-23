import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassifyingFunctor
import Canon.Lemmas.ComplementaryLemmas.Spectral.MonoidOfAlgebra
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitGenerator
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.UnitsDiagram
import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointValues
import Canon.Lemmas.InfinityCat.SectionsSmall.Algebras
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Models.FurtherTheory.EnvelopingAlgebra.Modules

/-!
# `E∞`-rings from their modules

Every symmetric monoidal ∞-category of modules gives an `E∞`-ring in the sense of `AlgebrasOver`:
the mapping spaces of its commutative algebras, the functor `Ω^∞` and the functor `GL₁` exist. The
modules over a commutative ring, or over a simplicial commutative algebra, are an example.

## Main results

* `ComplementaryLemmas.CartierDuality.exists_algebrasOver`: the `E∞`-ring of a category of modules.
* `ComplementaryLemmas.CartierDuality.exists_isModuleCategory`: modules over simplicial algebras.
-/

universe w

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial InfinityCat SSet AlgebraicGeometry.Spectral InfinityFoundations
  SimplicialDifferential DerivedGeometry DerivedGeometry.SimplicialModuleTuple FurtherTheory
  FurtherTheory.SimplicialModules

namespace ComplementaryLemmas.CartierDuality

/-- **Every symmetric monoidal ∞-category of modules gives an `E∞`-ring** with the mapping spaces
of its algebras, the functor `Ω^∞` and the functor `GL₁`. -/
theorem exists_algebrasOver {V : SymmetricMonoidalInfinityCategory.{w + 1}}
    (hV : IsModuleCategory.{w} V) : ∃ C : AlgebrasOver.{w}, C.modules = V := by
  have hq := V.isSymmetricMonoidal
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras V.proj : SSet.{w + 1}) :=
    quasicategory_commutativeAlgebras
  have : Quasicategory NFin.{w + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{w + 1}))
  have : Quasicategory V.total := quasicategory_of_innerFibration V.proj
  have hs := hasSmallFillers_of_locallySmall hV.1.1.1.2.2.1
  obtain ⟨m, hm⟩ := LeftFibration.exists_isClassifiedBySpaces_twistedDiagonal
    (hasSmallFillers_commutativeAlgebras hs)
  obtain ⟨e, he⟩ := LeftFibration.exists_isClassifiedBySpaces_forget
    (hasSmallFillers_symmetricMonoidal_total hs)
    ((evalVertex V.total (NFin.pt 0)).app _ (unitAlgebra V).1)
  obtain ⟨U, j, hj⟩ := SpecialFunctor.exists_unitsDiagram (M := algebraMonoid V.proj e)
    (isSegalCommMonoid_commutativeAlgebras he (fun n => ComposableArrows.ext₀ rfl)
      fun n i => ComposableArrows.ext₁ rfl rfl
        (((Category.id_comp _).trans (Category.comp_id _)).symm))
  exact ⟨⟨V, hV, m, hm, e, he, U, j, fun B X => (hj B).1.bijOn ((hj B).2 X)⟩, rfl⟩

/-- **A real example**: the modules over a commutative ring `R`, or over any simplicial commutative
algebra, are the modules over an `E∞`-ring. -/
theorem exists_isModuleCategory {k : Type w} [CommRing k]
    (A : SimplicialObject (CommAlgCat.{w} k)) : ∃ h : IsSymmetricMonoidal (algebraModulesProj A),
      IsModuleCategory.{w} ⟨_, algebraModulesProj A, h⟩ := by
  obtain ⟨hA, hV⟩ := exists_isPresentablyStableSymmetricMonoidal_algebraModules A
  obtain ⟨hqc, e, hl, hz⟩ := exists_isLocalizationAt_member A
  let D : SSet.QCat.{w + 1} := ⟨(underlying (algebraModulesProj A) : SSet.{w + 1}), hqc⟩
  have hj := isLocalizationAt_nerveMap_fibreResolution_comp A hl
  obtain ⟨-, -, hdet⟩ := factorsFiniteSums_unit_and_detects (D := D) hj
  obtain ⟨i⟩ := nonempty_iso_fibreResolution_unit A hl
  have hu := hz.isUnitObject hA
  refine ⟨hA, hV, _, hu, isCompactGenerator_of_detects hV.2 hV.1.1.2
    (((compactlyGenerated_algebraModules A).2 _).2
      (Operators.isDualisable_of_isUnitObject (C := ⟨_, algebraModulesProj A, hA⟩) hu))
    fun X hX => hdet X fun n y hy => ?_⟩
  exact hX n y (hy.of_iso hV.2 i (Iso.refl _))

end ComplementaryLemmas.CartierDuality
