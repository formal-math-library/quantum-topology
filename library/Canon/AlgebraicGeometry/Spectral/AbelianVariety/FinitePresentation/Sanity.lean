import Canon.AlgebraicGeometry.Spectral.AbelianVariety.FinitePresentation
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ClassifiedStages
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ZeroGroup
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.ConstantValues
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Lifting
import Canon.Lemmas.ComplementaryLemmas.Spectral.ConstantVariety
import Canon.Lemmas.ComplementaryLemmas.Spectral.LateIntegers
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.ConstantFunctor

/-!
# The lattice `abLatticeInt` and the integers
-/

namespace ComplementaryLemmas.GoodModule

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial SSet InfinityCat
open ComplementaryLemmas.Spectral

universe u

/-- The lattice of the definition is `ℤ`. -/
theorem abLatticeInt_addEquiv_int : Nonempty ((AbLattice.int.{u}.obj : Type u) ≃+ ℤ) :=
  ⟨AddEquiv.ulift⟩

end ComplementaryLemmas.GoodModule
