import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PastingGenerated
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.WordRotations

/-!
# Pastings between chains in the charts of the free pair

The loops of words of coloured twists lie syntactically over the loops of words of twists and have
the colours of their words. With two further colours of the left adjoint every chain rotates by a
rotation of its circle. So if pastings of coloured sentences without coevaluations act on plain
circles alone by shuffles, pastings between chains are composites of circle operations.

## Main results

* `CobordismLow.FreeFramed.pastingsGenerated`: pastings between chains are composites of circle
  operations in the charts of the free pair.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2.Oriented (Point plusWord minusWord)

variable {ι : Type} (kind : ι → Bool)

/-- The twist of a colour lies over the twist of its kind. -/
theorem forgetColours_kindTwist (x : ι) :
    forgetColours (a := plusWord) (b := plusWord) kind (kindTwist kind x) =
      IntPowers.letter rightTwist leftTwist (kind x) := by
  have h : ∀ b, kind x = b →
      forgetColours (a := .unit) (b := .tensor plusWord minusWord) kind (.of (.ins x)) =
        Sentence.of (cond b Elbow.evRight Elbow.evLeft) := by
    intro b hb
    subst hb
    rfl
  unfold kindTwist
  cases hb : kind x
  · exact congrArg (fun f => Sentence.comp (.comp (.comp (.rightUnitor plusWord)
      (.tensor (.id plusWord) (.comp f (.braiding plusWord minusWord))))
        (.assocInv plusWord minusWord plusWord))
      (.comp (.tensor (.of Elbow.ev) (.id plusWord)) (.leftUnitor plusWord))) (h false hb)
  · refine Eq.trans ?_ (congrArg (fun f => Sentence.comp (.comp (.leftUnitorInv plusWord)
      (.tensor f (.id plusWord))) foldPlus) (h true hb))
    rfl

/-- A word of twists of colours lies over the word of their kinds. -/
theorem forgetColours_colourWord : ∀ w : List ι,
    forgetColours (a := plusWord) (b := plusWord) kind (endWord (kindTwist kind) w) =
      IntPowers.word rightTwist leftTwist (w.map kind)
  | [] => rfl
  | x :: w => congrArg₂ Sentence.comp (forgetColours_kindTwist kind x) (forgetColours_colourWord w)

/-- The loop of a word of colours lies over the loop of the word of their kinds. -/
theorem forgetColours_kindLoop (w : List ι) :
    forgetColours (a := .unit) (b := .unit) kind (kindLoop kind w) = wordLoop (w.map kind) :=
  congrArg (fun f => Sentence.comp (.of Elbow.coev)
    (.comp (.tensor f (.id minusWord)) (.of Elbow.ev))) (forgetColours_colourWord kind w)

/-- The colour of the twist of a colour is that colour. -/
theorem sentenceColours_kindTwist (x : ι) :
    sentenceColours (a := plusWord) (b := plusWord) (kindTwist kind x) = [x] := by
  unfold kindTwist
  cases kind x <;> rfl

/-- The colours of the loop of a word are the word. -/
theorem sentenceColours_kindLoop (w : List ι) :
    sentenceColours (a := .unit) (b := .unit) (kindLoop kind w) = w := by
  have h : ∀ w : List ι,
      sentenceColours (a := plusWord) (b := plusWord) (endWord (kindTwist kind) w) = w := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih => exact congrArg₂ List.append (sentenceColours_kindTwist kind x) ih
  change [] ++ ((sentenceColours (a := plusWord) (b := plusWord)
    (endWord (kindTwist kind) w) ++ []) ++ []) = w
  simp [h w]

variable
  (full : ∀ q : ℤ, universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _)
  (turn : ∀ a b : ℤ,
    universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show a + 1 + (1 - a) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (b + 1) (a + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - a) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show a + 1 + (1 - a) = 2 by ring) =
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show b + 1 + (1 - b) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (-a + 1) (b + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - b) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show b + 1 + (1 - b) = 2 by ring))

/-- If pastings of coloured sentences without coevaluations act on plain circles alone by
shuffles, pastings between chains are composites of circle operations. -/
theorem pastingsGenerated
    (hC : ∀ (ι : Type) [Fintype ι] (kind : ι → Bool) (g : Sentence (ColouredElbow ι) .unit .unit),
      IsCoevFree g → (sentenceColours g).Nodup → ∀ (k : ℕ) (θ : (colouredCusps ι).Paragraph
        (.comp g (powSentence plainCircle k)) (.comp g (powSentence plainCircle k))),
        ∃ σ : endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k ≅
            endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k,
          IsShuffle _ σ ∧ HEq ((colourModel kind universalData).eval₂ θ)
            ((colourModel kind universalData).evalHom g ◁ σ.hom)) :
    PastingsGenerated (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      freeComparison := by
  intro ws ws' π hπ
  obtain ⟨n, k, ls, rfl, hls⟩ := exists_colouring ws
  let kind : Fin n ⊕ Bool → Bool := Sum.elim k fun _ => false
  refine generated_of_colouring (forgetColours_kindLoop kind) (kindLoopIso kind)
    (sentenceColours_kindLoop kind) (fun k g hg hn θ => hC _ kind g hg hn k θ)
    (fun a b => ?_) hls π hπ
  obtain ⟨e, m, he⟩ := exists_chainCircle_rotation full turn kind
    (fun _ _ => ⟨.inr false, .inr true, by simp, rfl, rfl⟩)
    (fun g hg hn θ => hC _ kind g hg hn 0 θ) a b
  exact ⟨e, m, degree_map_append_comm kind a b, (Iso.inv_comp_eq _).2 he⟩

end CobordismLow.FreeFramed
