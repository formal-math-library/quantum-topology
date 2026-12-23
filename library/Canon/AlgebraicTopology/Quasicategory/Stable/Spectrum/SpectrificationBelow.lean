import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum

/-!
# Spectrification below a level

Let `Q_n ⊆ ℤ × ℤ` consist of all points off the diagonal and the diagonal points `(i, i)` with
`i ≥ n`. The localization `L_n` forgets the diagonal entries below `n` of a prespectrum object and
rebuilds them by right Kan extension along `N(Q_n) ⟶ N(ℤ × ℤ)`.

## Main definitions

* `SSet.IsLocalizationBelow n L`: `L` is the functor `L_n` on prespectrum objects.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace SSet

variable (C : SSet.{u})

/-- The map `L : PSp(C) ⟶ PSp(C)` is the **localization** `L_n`, followed by the inclusion of
its image (the spectra below `n`): on `Q_n` it changes nothing,
on objects and on all higher simplices, and the diagram of each `L X` is, with the identity as
counit, the right Kan extension along `N(Q_n) ⟶ N(ℤ × ℤ)` of the restriction of the diagram
of `X`.

See more: groth-short-course p.65
See more: groth-short-course p.65
Convention: the extension is normalised to agree strictly with its input on Q_n, so L_n is a section of restriction after restriction; false unless C is a quasi-category, and C is not assumed pointed or finitely (co)complete, the source's regime in which L_n exists. -/
def IsLocalizationBelow (n : ℤ)
    (L : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})) : Prop :=
  Quasicategory C ∧ L ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
      (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C ∧
    ∀ X, IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex X.1)
      (homOfVertex (L.app _ X).1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex X.1)

end SSet
