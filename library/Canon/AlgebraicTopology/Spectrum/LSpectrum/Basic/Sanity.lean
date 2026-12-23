import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Algebras
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Cofree
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.GeneratedPower
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.FreeAlgebra
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Structure
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Tested
import Canon.Lemmas.FoundationalLemmas.Hopkins.PowerEquiv
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Existence
import Canon.Lemmas.ComplementaryLemmas.ZeroSpectra.OneSpectrum

namespace AdditionalLemmas.LSmash

universe u v

open CategoryTheory CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))}

/-- The unit map `λ_S : S ∧_𝕃 S → S` of a smash structure is not the zero map. -/
theorem exists_unitMap_sphere_ne_base (L : LSmashStructure 𝕃) :
    ∃ (V : (IndexingSet.univ : IndexingSet U))
      (x : ((L.smash.obj L.sphere).obj L.sphere).A.obj.space V),
      (L.unitMap.app L.sphere).f.hom.map V x ≠ L.sphere.A.obj.base V := by
  obtain ⟨V, x, y, h⟩ := L.smash_sphere_nontrivial
  by_cases hx : (L.unitMap.app L.sphere).f.hom.map V x = L.sphere.A.obj.base V
  · exact ⟨V, y, fun hy => h (hx.trans hy.symm)⟩
  · exact ⟨V, x, hx⟩

/-- The sphere of a smash structure is not the zero spectrum. -/
theorem exists_nontrivial_sphere (L : LSmashStructure 𝕃) :
    ∃ V : (IndexingSet.univ : IndexingSet U), Nontrivial (L.sphere.A.obj.space V) :=
  let ⟨V, _, _, h⟩ := L.smash_sphere_nontrivial
  ⟨V, _, _, h⟩

/-- `S ∧_𝕃 S` is not the zero spectrum. -/
theorem exists_nontrivial_smash_sphere (L : LSmashStructure 𝕃) :
    ∃ V : (IndexingSet.univ : IndexingSet U),
      Nontrivial (((L.smash.obj L.sphere).obj L.sphere).A.obj.space V) :=
  let ⟨V, x, y, h⟩ := L.smash_sphere_nontrivial
  ⟨V, x, y, fun e => h (congrArg _ e)⟩

end AdditionalLemmas.LSmash
