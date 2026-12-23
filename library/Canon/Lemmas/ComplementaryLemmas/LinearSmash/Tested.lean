import Canon.Lemmas.ComplementaryLemmas.LinearSmash.PointSystem
import Canon.Lemmas.FoundationalLemmas.Hopkins.OrbitSpace
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Maps
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Sphere
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Structure
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.FunctionObject
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Tensor
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.TestedMonad

/-!
# Tested points
-/

universe u

open CategoryTheory CoordinateFree

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (𝕃 : LinearIsometriesMonad.{u, u} U) (e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U)

/-- The points of a tested `𝕃`-spectrum. -/
abbrev testedPoints : (testedMonad 𝕃).Algebra ⥤ PointSystem U := toLSpectrum 𝕃 ⋙ points 𝕃

variable [IsUniverse U]

omit [IsUniverse U] in
instance : (testedPoints 𝕃).Faithful where
  map_injective h := (toLSpectrum 𝕃).map_injective (points_map_injective h)

instance : (testedPoints 𝕃).Full where
  map_surjective {M N} φ := by
    have := nontrivial_of_isUniverse U
    obtain ⟨f, hf⟩ := exists_points_map_eq M.A.property.2 φ
    obtain ⟨f, rfl⟩ := (toLSpectrum 𝕃).map_surjective f
    exact ⟨f, hf⟩

end ComplementaryLemmas.LinearSmash
