/-
Coherence paragraphs, cusp inversions and Morse equations from the relations of the computad.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Relations

/-!
# First consequences of the relations of the oriented computad

In cell data in which the relations of `Bordism.bordTwoOrientedComputad` hold the cusps are
inverse and the Morse equations hold. Pastings of coherence cells between translated sentences
are values of coherence paragraphs, which is how the other relations are instantiated.

## Main results

* `Canon.Bridge.OrientedDictionary.exists_coherence`: pastings of coherence cells as paragraphs.
* `Canon.Bridge.OrientedDictionary.RelationsHold.cusp_inverse`,
  `Canon.Bridge.OrientedDictionary.RelationsHold.morse`.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Oriented
open Bordism (BordTwoOrientedGen₁ BordTwoOrientedGen₂ BordTwoOrientedRel)
open Bordism.BordTwoOriented (pt dual cap cup zigzag gen lowerCup upperCup lowerCap upperCap
  lastSlot onLast loop loopRev cosaddleAt saddleRevAt)

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {D : CellData M}

/-- A pasting of coherence cells between translated sentences is the translation of a coherence
paragraph, with its value. -/
theorem exists_coherence {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} {Φ : sentence f ⟶ sentence g}
    (hΦ : IsPastingOf (noGenerators computad.freePresentation) Φ) (D : CellData M) :
    ∃ p : Paragraph @BordTwoOrientedGen₂ f g, p.IsCoherence ∧
      D.interpretation.eval₂ (paragraph p) = evalCell (freeModel D.interpretation) Φ := by
  obtain ⟨p, hp, rfl⟩ := exists_isCoherence (P' := computad.freePresentation) (o₀ := point)
    (h₁ := elbow) (h₂ := cell) bijective_word bijective_sentence hΦ
  exact ⟨p, hp, rfl⟩

/-- The value of a concatenation. -/
theorem eval₂_append {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g h : BinarySentence BordTwoOrientedGen₁ a b} (q : Paragraph @BordTwoOrientedGen₂ g h)
    (p : Paragraph @BordTwoOrientedGen₂ f g) :
    D.interpretation.eval₂ (paragraph (q.append p)) =
      D.interpretation.eval₂ (paragraph p) ≫ D.interpretation.eval₂ (paragraph q) :=
  toParagraph_append (P' := computad.freePresentation) point elbow cell D.interpretation q p

section Inversions

/-- Isomorphisms around a pair of inverse arrows are removed. -/
theorem inverse_of_conj {C : Type*} [Category C] {x y z : C} (i : z ≅ x) (p : x ⟶ y) (q : y ⟶ x) :
    ((i.hom ≫ p) ≫ q ≫ i.inv = 𝟙 z → p ≫ q = 𝟙 x) ∧
      ((q ≫ i.inv) ≫ i.hom ≫ p = 𝟙 y → q ≫ p = 𝟙 y) ∧
      ((i.hom ≫ p ≫ 𝟙 y) ≫ (𝟙 y ≫ q ≫ i.inv) = 𝟙 z → p ≫ q = 𝟙 x) ∧
      ((𝟙 y ≫ q ≫ i.inv) ≫ (i.hom ≫ p ≫ 𝟙 y) = 𝟙 y → q ≫ p = 𝟙 y) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← cancel_epi i.hom, ← cancel_mono i.inv]
    simpa using h
  · simpa using h
  · rw [← cancel_epi i.hom, ← cancel_mono i.inv]
    simpa using h
  · simpa using h

/-- The cusps are inverse. -/
theorem RelationsHold.cusp_inverse (h : RelationsHold D) :
    (D.cuspPlus.hom ≫ D.cuspPlus.inv = 𝟙 _ ∧ D.cuspPlus.inv ≫ D.cuspPlus.hom = 𝟙 _) ∧
      D.cuspMinus.hom ≫ D.cuspMinus.inv = 𝟙 _ ∧ D.cuspMinus.inv ≫ D.cuspMinus.hom = 𝟙 _ := by
  have a := fun s => (eval₂_append (D := D) _ _).symm.trans
    (h _ _ (.inr (.inr (.inr (.invCusp s)))))
  have b := fun s => (eval₂_append (D := D) _ _).symm.trans
    (h _ _ (.inr (.inr (.inr (.cuspInv s)))))
  have e := eval₂_cell_cusp D
  have ap := a true; have bp := b true; have am := a false; have bm := b false
  change D.interpretation.eval₂ (cell (.cusp true)) ≫
    D.interpretation.eval₂ (cell (.cuspInv true)) = 𝟙 _ at ap
  change D.interpretation.eval₂ (cell (.cuspInv true)) ≫
    D.interpretation.eval₂ (cell (.cusp true)) = 𝟙 _ at bp
  change D.interpretation.eval₂ (cell (.cusp false)) ≫
    D.interpretation.eval₂ (cell (.cuspInv false)) = 𝟙 _ at am
  change D.interpretation.eval₂ (cell (.cuspInv false)) ≫
    D.interpretation.eval₂ (cell (.cusp false)) = 𝟙 _ at bm
  rw [e.1, e.2.1] at ap bp
  rw [e.2.2.1, e.2.2.2] at am bm
  exact ⟨⟨(inverse_of_conj _ _ _).1 ap, (inverse_of_conj _ _ _).2.1 bp⟩,
    (inverse_of_conj _ _ _).2.2.1 ((inverse_of_conj _ _ _).1 am),
    (inverse_of_conj _ _ _).2.2.2 ((inverse_of_conj _ _ _).2.1 bm)⟩

end Inversions

section Morse

/-- The Morse equations hold. -/
theorem RelationsHold.morse (h : RelationsHold D) :
    (D.elbowCells.cupSaddle = 𝟙 D.coev ∧ D.elbowCells.cupSaddleEv = 𝟙 D.ev) ∧
      D.elbowCells.saddleCap = 𝟙 D.coev ∧ D.elbowCells.saddleCapEv = 𝟙 D.ev := by
  let c := D.coev
  let e := D.ev
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h' : ((((λ_ c).inv ≫ (D.cup ▷ c ≫ (c ≫ e) ◁ 𝟙 c)) ≫ (α_ c e c).hom) ≫
        (𝟙 c ▷ (e ≫ c) ≫ c ◁ D.saddle.hom)) ≫ (ρ_ c).hom = 𝟙 c :=
      h _ _ (.inl .birthSaddle)
    simpa [ElbowCells.cupSaddle, bicategoricalComp, c, e] using h'
  · have h' : ((((ρ_ e).inv ≫ (𝟙 e ▷ 𝟙 _ ≫ e ◁ D.cup)) ≫ (α_ e c e).inv) ≫
        (D.saddle.hom ▷ e ≫ 𝟙 _ ◁ 𝟙 e)) ≫ (λ_ e).hom = 𝟙 e :=
      h _ _ (.inl .saddleBirth)
    simpa [ElbowCells.cupSaddleEv, bicategoricalComp, c, e] using h'
  · have h' : ((((ρ_ c).inv ≫ (𝟙 c ▷ 𝟙 _ ≫ c ◁ D.saddle.inv)) ≫ (α_ c e c).inv) ≫
        (D.cap ▷ c ≫ 𝟙 _ ◁ 𝟙 c)) ≫ (λ_ c).hom = 𝟙 c :=
      h _ _ (.inl .deathCosaddle)
    simpa [ElbowCells.saddleCap, bicategoricalComp, c, e] using h'
  · have h' : ((((λ_ e).inv ≫ (D.saddle.inv ▷ e ≫ (e ≫ c) ◁ 𝟙 e)) ≫ (α_ e c e).hom) ≫
        (𝟙 e ▷ (c ≫ e) ≫ e ◁ D.cap)) ≫ (ρ_ e).hom = 𝟙 e :=
      h _ _ (.inl .cosaddleDeath)
    simpa [ElbowCells.saddleCapEv, bicategoricalComp, c, e] using h'

end Morse

end Canon.Bridge.OrientedDictionary
