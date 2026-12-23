import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Families
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Operadic

/-!
# Maps of `𝕃`-spectra
-/

universe u

open CategoryTheory CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} {M N P : LSpectrum 𝕃}

/-- A map of spectra that commutes with the isometries is a map of `𝕃`-spectra. -/
def homOfAct (f : M.A ⟶ N.A) (h : ∀ k V x,
    f.hom.map _ (LSpectrum.act M k V x) = LSpectrum.act N k V (f.hom.map V x)) : M ⟶ N where
  f := f
  h := SphereLSpectrum.monad_hom_ext 𝕃 fun k V x =>
    (congrArg (N.a.hom.map _) (𝕃.map_ι f k V x)).trans (h k V x).symm

variable {e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U}

end ComplementaryLemmas.LinearSmash
