import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Comparison
import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Homotopy
import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Minimal

/-!
# Tests for the homotopy colimit of orthogonal spectra
-/

noncomputable section

namespace ComplementaryLemmas.SpectrumHocolimSanity

universe u

open CategoryTheory Limits spectrumHocolim

section Category

variable {J : Type u} [SmallCategory J] (D : J ⥤ OrthogonalSpectrum.{u})

/-- Level `n` is the reduced homotopy colimit of the spaces `D(j)ₙ`: the realization of the
simplicial replacement of this diagram of spaces, with the part over the base points collapsed. -/
theorem isPushout_realization (n : ℕ) : IsPushout
    (SimplicialObject.geometricRealization.map (replacementMap (basePoints D n)))
    (TopCat.ofHom (Y := PUnit.{u + 1}) ⟨fun _ => PUnit.unit, continuous_const⟩) (comparison D n)
    (TopCat.ofHom ⟨fun _ => (spectrumHocolim D).base n, continuous_const⟩) :=
  isPushout_comparison D n

/-- Over a category with a terminal object `e` the homotopy colimit is homotopy equivalent to the
value at `e`. -/
theorem exists_homotopyEquiv_terminal {e : J} (he : IsTerminal e) :
    ∃ r : spectrumHocolim D ⟶ D.obj e, inclusion D e ≫ r = 𝟙 (D.obj e) ∧
      ∃ H : stdSimplex ℝ (Fin 2) → (spectrumHocolim D ⟶ spectrumHocolim D),
        (∀ n, Continuous fun p : stdSimplex ℝ (Fin 2) × (spectrumHocolim D).X n =>
          (H p.1).f n p.2) ∧
        H (stdSimplex.vertex 0) = 𝟙 (spectrumHocolim D) ∧
        H (stdSimplex.vertex 1) = r ≫ inclusion D e :=
  inclusion_homotopyEquiv he

end Category

/-- Over a point the homotopy colimit is the value of the diagram. -/
theorem nonempty_iso_of_subsingleton {J : Type u} [PartialOrder J] [Subsingleton J]
    (D : J ⥤ OrthogonalSpectrum.{u}) (j : J) : Nonempty (D.obj j ≅ spectrumHocolim D) :=
  have := isIso_inclusion (D := D) j
  ⟨asIso (inclusion D j)⟩

/-- The homotopy colimit of `X → Y` is not the colimit `Y`: it holds the points of `X` besides those
of `Y`. For `X` nontrivial and `Y` a point no map of spectra from it to `Y` is injective. -/
theorem not_injective_of_arrow (D : Fin 2 ⥤ OrthogonalSpectrum.{0}) (n : ℕ)
    [Nontrivial ((D.obj 0).X n)] [Subsingleton ((D.obj 1).X n)] (f : spectrumHocolim D ⟶ D.obj 1) :
    ¬ Function.Injective (f.f n) := fun h =>
  not_subsingleton ((D.obj 0).X n)
    (h.comp (inclusion_injective (D := D) (j := (0 : Fin 2)) isMin_bot n)).subsingleton

end ComplementaryLemmas.SpectrumHocolimSanity

end
