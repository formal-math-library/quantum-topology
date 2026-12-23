/-
The reversed cusp flips between unfolds, up to conjugation by cusps.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Reduced.Flips

/-!
# The reversed flips on coevaluations

In the reduced presentation the piece of either reversed cusp flip from one strand to three that
separates elbows is conjugate, by cusps and coherence cells, to the piece that joins them.

## Main results

* `Canon.Bord2.Oriented.Reduced.isConjugate_flipCoevRev_pos`,
  `Canon.Bord2.Oriented.Reduced.isConjugate_flipCoevRev_neg`.
-/

namespace Canon.Bord2.Oriented.Reduced

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

section Pieces

variable {a b : reducedPresentation.Free}

/-- A 2-morphism of a pair beside a point, after an unfold on the right. -/
abbrev rightCoevPiece (c' : unit ⟶ tensorObj b a) {u v : tensorObj a b ⟶ tensorObj a b}
    (η : u ⟶ v) :=
  ElbowCells.unfoldRight c' ◁ tensorHom₂ η (𝟙 (𝟙 a))

/-- A 2-morphism of a pair behind a point, after an unfold on the left. -/
abbrev leftCoevPiece (c : unit ⟶ tensorObj a b) {u v : tensorObj b a ⟶ tensorObj b a}
    (η : u ⟶ v) :=
  (ElbowCells.unfoldLeft c ≫ (SymmetricMonoidalBicategoryData.associator a b a).hom) ◁
    (tensorHom₂ (𝟙 (𝟙 a)) η ▷ (SymmetricMonoidalBicategoryData.associator a b a).inv)

end Pieces

/-- The cells of the reduced presentation satisfy all cusp flips. -/
theorem presentedCells_cuspFlip {x y : reducedPresentation.Free} {k l : x ⟶ y} {η θ : k ⟶ l}
    (h : presentedCells.CuspFlip η θ) : η = θ :=
  isReduced_reducedData.isCoherent.cuspFlip_eq h

/-- By the reversed flip between unfolds at the positive point the two pieces are conjugate. -/
theorem isConjugate_flipCoevRev_pos :
    IsConjugate cusps
      (rightCoevPiece (a := posPt) (b := negPt) (coevHom ≫ braiding posPt negPt)
        presentedCells.saddle.inv)
      (leftCoevPiece (a := posPt) (b := negPt) coevHom presentedCells.saddle'.hom) := by
  have h : IsConjugate cusps presentedCells.flipCoevSaddleCuspRev
      presentedCells.flipCoevCuspSaddleRev :=
    (IsConjugate.of_eq (presentedCells_cuspFlip .flipCoevRev)).symm
  simp only [ElbowCells.flipCoevCuspSaddleRev, ElbowCells.flipCoevSaddleCuspRev, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom, tensorIso_inv,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h
  iterate 2 replace h := (isConjugate_pasting_comp (by repeat' constructor) _).symm.trans h
  replace h := (isConjugate_comp_pasting (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.1.1.1
      | constructor) _).symm.trans h
  iterate 22 replace h := h.trans (isConjugate_pasting_comp (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.1.2.2
      | constructor) _)
  exact h.trans (isConjugate_comp_pasting (by repeat' constructor) _)

/-- By the reversed flip between unfolds at the negative point the two pieces are conjugate. -/
theorem isConjugate_flipCoevRev_neg :
    IsConjugate cusps
      (rightCoevPiece (a := negPt) (b := posPt) coevHom presentedCells.saddle'.inv)
      (leftCoevPiece (a := negPt) (b := posPt) (coevHom ≫ braiding posPt negPt)
        presentedCells.saddle.hom) := by
  have h : IsConjugate cusps presentedCells.turn.flipCoevSaddleCuspRev
      presentedCells.turn.flipCoevCuspSaddleRev :=
    (IsConjugate.of_eq (presentedCells_cuspFlip .flipCoevTurnedRev)).symm
  simp only [ElbowCells.flipCoevCuspSaddleRev, ElbowCells.flipCoevSaddleCuspRev, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom, tensorIso_inv,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h
  iterate 2 replace h := (isConjugate_pasting_comp (by repeat' constructor) _).symm.trans h
  replace h := (isConjugate_comp_pasting (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.2.2.1
      | constructor) _).symm.trans h
  iterate 22 replace h := h.trans (isConjugate_pasting_comp (by
    repeat' first
      | with_reducible exact isPastingOf_allCusps.2.1.2
      | constructor) _)
  exact h.trans (isConjugate_comp_pasting (by repeat' constructor) _)

end Canon.Bord2.Oriented.Reduced
