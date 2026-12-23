import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Indiscrete
import Canon.Lemmas.FoundationalLemmas.Hopkins.PowerEquiv
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeLSpectrum

/-!
# Indiscrete topologies
-/

universe u

open CategoryTheory CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open FoundationalLemmas.SphereLSpectrum (ofTwisted twistedHomStructure_ι)

noncomputable section

namespace ComplementaryLemmas.LinearSmash.Indiscrete

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} (M : Fin 2 → LSpectrum 𝕃)

section Integers

open CofreeMonoid (algebra mulFamily mulFamily_val action_ι)

variable {M}

/-- The cofree spectrum of the integers has indiscrete levels. -/
instance indiscreteTopology_algebra (V) : IndiscreteTopology ((algebra ℤ 𝕃).A.obj.space V) :=
  ⟨rfl⟩

/-- The same for `𝕃`-spectra equal to it. -/
theorem indiscreteTopology_of_eq (hM : ∀ i, M i = algebra ℤ 𝕃) (i V) :
    IndiscreteTopology ((M i).A.obj.space V) :=
  hM i ▸ indiscreteTopology_algebra V

end Integers

end ComplementaryLemmas.LinearSmash.Indiscrete
