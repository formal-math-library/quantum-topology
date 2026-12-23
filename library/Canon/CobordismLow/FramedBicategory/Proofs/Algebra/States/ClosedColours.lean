import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ClosedUnique
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ClosedUniqueData
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.EvidentPastings

/-!
# Coloured uniqueness at the coloured models of fully dual data

The swallowtail of fully dual data makes the pastings of closed sentences without coevaluations
and with distinct colours act on plain circles alone, by shuffles, in the coloured models that the
data give.

## Main results

* `CobordismLow.FreeFramed.exists_shuffle_eval₂_colourModel`.
-/

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
open Canon.Bord2.Oriented (Point)

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {ι : Type}

/-- In the coloured model of fully dual data pastings of sentences without coevaluations act on
plain circles by shuffles. -/
theorem exists_shuffle_eval₂_colourModel [Finite ι]
    (kind : ι → Bool) (D : FullyDualData M) (g : Sentence (ColouredElbow ι) .unit .unit)
    (hg : IsCoevFree g) (hn : (sentenceColours g).Nodup) (k : ℕ)
    (θ : (colouredCusps ι).Paragraph (.comp g (powSentence plainCircle k))
      (.comp g (powSentence plainCircle k))) :
    ∃ σ : endoPow ((colourModel kind D).evalHom (plainCircle (ι := ι))) k ≅
        endoPow ((colourModel kind D).evalHom (plainCircle (ι := ι))) k,
      IsShuffle _ σ ∧
        HEq ((colourModel kind D).eval₂ θ) ((colourModel kind D).evalHom g ◁ σ.hom) :=
  exists_shuffle_eval₂_of_isCoevFree (colourData kind D) D.zigzagCoevIso_whiskerLeft
    (hom₂_colourData kind D).1 (hom₂_colourData kind D).2.1 (hom₂_colourData kind D).2.2.1
    (hom₂_colourData kind D).2.2.2 hg hn θ

end CobordismLow.FreeFramed
