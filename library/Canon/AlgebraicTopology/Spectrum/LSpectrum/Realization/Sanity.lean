import Canon.AlgebraicTopology.Spectrum.LSpectrum.Realization
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Existence
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Unique
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Twisted

/-!
# Tests: the action of the linear isometries on the sphere spectrum

On the sphere spectrum `Σ^∞ S⁰` the isometries act by `(v, x) ↦ (g v, x)`.
-/

namespace CoordinateFree.RealizationSanity

universe u v

open CategoryTheory OnePoint FoundationalLemmas
open IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The sphere spectrum `Σ^∞ S⁰` is an algebra over `𝕃`, on which every isometry `g` acts by
`(v, x) ↦ (g v, x)`. -/
theorem exists_sphere_action (𝕃 : LinearIsometriesMonad.{u, u} U) (E : SuspensionSpectrum.{u, 0, u}
    (IndexingSet.univ : IndexingSet U) (∞ : OnePoint (EuclideanSpace ℝ (Fin 0)))) :
    ∃ a : 𝕃.toMonad.obj E.spectrum ⟶ E.spectrum, 𝕃.toMonad.η.app _ ≫ a = 𝟙 _ ∧
      𝕃.toMonad.μ.app _ ≫ a = 𝕃.toMonad.map a ≫ a ∧ ∀ g V (v : V.1) x,
        a.hom.map (mapIsometry g.toLinearIsometry V)
            (((𝕃.ι E.spectrum).hom g).map V (E.unit.map V (OnePoint.some v, x))) =
          E.unit.map (mapIsometry g.toLinearIsometry V)
            (OnePoint.some ⟨g.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩, x) :=
  have h := SphereLSpectrum.sphereTwisted_unit E
  let M := SphereLSpectrum.algebraOfTwisted 𝕃 (SphereLSpectrum.sphereTwisted E) h
  ⟨M.a, M.unit, M.assoc, SphereLSpectrum.act_algebraOfTwisted 𝕃 (SphereLSpectrum.sphereTwisted E) h⟩

end CoordinateFree.RealizationSanity
