/-
The value of two layers seen from the front.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.LoopExchange
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.RunValues

/-!
# The value of a picture of two layers

A diagram that shows two layers round the strands of a region has as value, on the letters of the
sweep, the two loops at rest between the weights of the gaps about some morphism of the block,
whichever layer is outside.

## Main results

* `FurtherProofs.Orbifold.exists_leafValue_of_layerPicture`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open DefectTQFT.BookPicture (signedIso)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {k : Type w} [Field k] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}
  (D : SpecialOrbifoldDatum k θ) {g : ℕ} (sl : Fin g → V)

/-- **Pieces of one slab have one value.** -/
theorem planarValue_eq_of_isPiece (hθ : TensorCat.IsRibbon θ) {A B X Y : Boundary V}
    {E : Diagram A B} {a b : ℝ} {P Q : Diagram X Y} (hP : IsPiece P E a b) (hQ : IsPiece Q E a b)
    (hX : X.IsCentred) (hY : Y.IsCentred) :
    planarValue hθ P hX hY = planarValue hθ Q hX hY := by
  have e : P.figure = Q.figure := by
    rw [IsPiece] at hP hQ
    exact Figure.toSurface_injective (hP.trans hQ.symm)
  simp only [planarValue, presentedVal_eq_of_figure_eq hθ hX hY e]

/-- **The value of two layers seen from the front** is that of the two loops at rest. -/
theorem exists_leafValue_of_layerPicture (hθ : TensorCat.IsRibbon θ) {A : Boundary V}
    (hA : A.IsCentred) (E : Diagram A A)
    (hw : A.colWord = (regionOrder g).map (regionFactor D.T sl)) {i : Fin 2} {z : Fin 4 → ℝ}
    {X : Fin 4 → Boundary V} (h : IsLayerPicture D sl E i z X) :
    ∃ M : restBlock D (fun s => ((sl s)ᘁ : V)) ⟶ restBlock D (fun s => ((sl s)ᘁ : V)),
      ∀ eA : A.colWord.map signedObj = (regionWord D.T sl).map sweepObj,
        (Boundary.evalObjIso A ≪≫ signedIso sweepObj eA).inv ≫ E.presentedVal hθ hA hA ≫
            (Boundary.evalObjIso A ≪≫ signedIso sweepObj eA).hom =
          (restWord D sl).hom ≫
            ((blockWeight D (fun s => ((sl s)ᘁ : V)) 0 ≪≫
                blockWeight D (fun s => ((sl s)ᘁ : V)) 1).hom ≫
              restLoop D (fun s => ((sl s)ᘁ : V)) 0
                (restLoop D (fun s => ((sl s)ᘁ : V)) 1 M) ≫
              (blockWeight D (fun s => ((sl s)ᘁ : V)) 0 ≪≫
                blockWeight D (fun s => ((sl s)ᘁ : V)) 1).inv) ≫ (restWord D sl).inv := by
  classical
  set S := fun s => ((sl s)ᘁ : V)
  have hout := fun p hp => h.outer_word p hp
  have hin := fun p hp => h.inner_word p hp
  obtain ⟨W₀, s₀, r₀⟩ := h.outer_below
  obtain ⟨W₁, s₁, r₁⟩ := h.inner_below
  obtain ⟨W₃, s₃, r₃⟩ := h.inner_above
  obtain ⟨W₄, s₄, r₄⟩ := h.outer_above
  obtain ⟨L, R, lo, hi, hlo, hlh, hhi, hLw, hRw, hXs, hYs, hLX, hLY, hRX, hRY, hlines⟩ := h.middle
  have h₂ : ∃ f : listObj signedObj ((regionOrder g).map (regionFactor D.T sl)) ⟶
      listObj signedObj ((regionOrder g).map (regionFactor D.T sl)),
      ∀ P : Diagram (X 1) (X 2), IsPiece P E (z 1) (z 2) →
        planarValue hθ P (h.centred 1) (h.centred 2) =
          (castIso signedObj (hin 1 (Or.inl rfl))).hom ≫
            blockOp signedObj [(D.T, true)] (blockOp signedObj [(D.T, true)] f [(D.T, false)])
              [(D.T, false)] ≫ (castIso signedObj (hin 2 (Or.inr rfl)).symm).hom := by
    by_cases hP : ∃ P : Diagram (X 1) (X 2), IsPiece P E (z 1) (z 2)
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨f, hf⟩ := exists_middleValue hθ (h.centred 1) (h.centred 2) (hin 1 (Or.inl rfl))
        (hin 2 (Or.inr rfl)) hLw hRw hlo hlh hhi hXs hYs hLX hLY hRX hRY P (hlines P hP).1
        (hlines P hP).2
      exact ⟨f, fun Q hQ => (planarValue_eq_of_isPiece hθ hQ hP _ _).trans hf⟩
    · exact ⟨𝟙 _, fun P hP' => absurd ⟨P, hP'⟩ hP⟩
  have hne : i ≠ i.rev := by fin_cases i <;> decide
  obtain ⟨M, hM⟩ := exists_sweepValue_layerRuns hθ D sl hne hA hA E hw hw h.mono h.pos h.lt_one
    h.centred h.cut ⟨hout 0 (Or.inl rfl), hout 3 (Or.inr rfl)⟩
    ⟨hin 1 (Or.inl rfl), hin 2 (Or.inr rfl)⟩
    (fun P hP => by
      rw [r₀.planarValue_eq (hθ := hθ) hP hA (h.centred 0) (hw.trans (by simp))
        (Eq.trans (by simp) (hout 0 (Or.inl rfl)).symm), blockOp_nil_nil]
      simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc])
    (fun P hP => r₁.planarValue_eq (hθ := hθ) hP (h.centred 0) (h.centred 1)
      (hout 0 (Or.inl rfl)) (hin 1 (Or.inl rfl)).symm) h₂
    (fun P hP => r₃.planarValue_eq (hθ := hθ) hP (h.centred 2) (h.centred 3)
      (hin 2 (Or.inr rfl)) (hout 3 (Or.inr rfl)).symm)
    (fun P hP => by
      rw [r₄.planarValue_eq (hθ := hθ) hP (h.centred 3) hA
        ((hout 3 (Or.inr rfl)).trans (by simp)) (Eq.trans (by simp) hw.symm), blockOp_nil_nil]
      simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc])
  refine ⟨M, fun eA => (hM eA eA).trans ?_⟩
  fin_cases i
  · rfl
  · have hU : blockWeight D S 1 ≪≫ blockWeight D S 0 = blockWeight D S 0 ≪≫ blockWeight D S 1 :=
      Iso.ext (blockWeight_comm D S)
    change (restWord D sl).hom ≫ ((blockWeight D S 1 ≪≫ blockWeight D S 0).hom ≫
      restLoop D S 1 (restLoop D S 0 M) ≫ (blockWeight D S 1 ≪≫ blockWeight D S 0).inv) ≫ _ = _
    rw [hU, restLoop_comm D hθ S M]

end FurtherProofs.Orbifold

end
