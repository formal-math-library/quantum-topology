import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassifyingFunctor
import Canon.Lemmas.ComplementaryLemmas.Spectral.MonoidOfAlgebra
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.UnitsDiagram
import Canon.Lemmas.InfinityCat.SectionsSmall.Algebras
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Every module category gives an `E∞`-ring

* `ComplementaryLemmas.CartierDuality.exists_algebrasOver`: for the modules over an `E∞`-ring the mapping
  spaces of the algebras, the functor `Ω^∞` and the functor `GL₁` exist.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat AlgebraicGeometry.Spectral

namespace ComplementaryLemmas.CartierDuality

/-- A symmetric monoidal `∞`-category of modules belongs to an `E∞`-ring. -/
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

end ComplementaryLemmas.CartierDuality
