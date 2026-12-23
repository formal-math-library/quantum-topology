import Canon.CobordismGeneral.Values.Proofs.Exchange.Cuts
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberPieces
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeReading

/-!
# The second handle of the exchange over the corner

At the parameter minus one the middle rows of the member of the exchange over the cuts `0`, `1`
and `3` are the second handle, and a refinement of its target at the upper strip of the last time
cuts them at zero.  Over the last two of the three objects these are the box and the triangle of
the corner of the box of the exchange.

## Main results

* `CobordismGeneral.Values.imageAt_forgetEdge_handle_eq_cornerBox`: the box.
* `CobordismGeneral.Values.mapPoint_forgetEdge_cut_eq_cornerTop`: the triangle.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Generation
open CobordismGeneral.Exchange
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} (hk : c + 2 ≤ j + 3) (hc : c ≤ j + 1) {Z : Local.Diagram (j + 3)}
  (f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Z) {P : Type} [TopologicalSpace P] [T2Space P]
  {σ : C(P, ℝ)} {hσ : ∀ p, |σ p| ≤ 1} (p : P) (hp : σ p = -1)
  (hW : IsTripleSegal (diagramTriple (lastThree j ⋙ Z)))
  {o₁ o₂ o₃ : Objects (diagramTriple (lastThree j ⋙ Z))}

omit [T2Space P] in
/-- The objects at the cuts of the last two of three. -/
theorem object_word_sndMap {S : Sheet (exchangeObjects hc
      (⟨coordinateTuple hk, coordinateTuple_mem hk⟩ : FramingSpace (c + 2) (j + 3))) P 3 3 1}
    (hmk : ∀ i, (exchangeObjects hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩).object f
      (S.word ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i)) = ![o₁, o₂, o₃] i) (i : Fin 2) :
    (exchangeObjects hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩).object f
      (S.word ((ChainShape.Hom.index (pairShape hW o₁ o₂ o₃).sndMap ≫
        SimplexCategory.δ (2 : Fin 4)).toOrderHom i)) = ![o₂, o₃] i := by
  fin_cases i
  exacts [hmk 1, hmk 2]

/-- The cuts of the last two of three at the ends of the second handle. -/
theorem index_sndMap_comp_δ :
    (ChainShape.Hom.index (pairShape hW o₁ o₂ o₃).sndMap ≫
        SimplexCategory.δ (2 : Fin 4)).toOrderHom 0 = 1 ∧
      (ChainShape.Hom.index (pairShape hW o₁ o₂ o₃).sndMap ≫
        SimplexCategory.δ (2 : Fin 4)).toOrderHom 1 = 3 :=
  ⟨rfl, rfl⟩

include hp in
/-- **The second handle is the box of the corner.** -/
theorem imageAt_forgetEdge_handle_eq_cornerBox
    (h : (exchangeSheet hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩ exchangeRows σ hσ).IsPiece
      (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 1 2) (𝟙 ⦋1⦌))
    (hmk : ∀ i, (exchangeObjects hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩).object f
      ((exchangeSheet hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩ exchangeRows σ hσ).word
        ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i)) = ![o₁, o₂, o₃] i) :
    imageAt (forgetEdge o₂ o₃)
        (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
          (pairShape hW o₁ o₂ o₃).sndMap) (Sheet.point f h p hmk)) =
      cornerBox ((mapSpace.precomp
          (toEdge j (cubeAll Local.pairCorner (j + 1) ≫ exchangeCorner hk hc))
          (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f)))) := by
  have h' := h.comp (ChainShape.Hom.index (pairShape hW o₁ o₂ o₃).sndMap) (𝟙 _) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h'
  have hmk' := object_word_sndMap hk hc f hW hmk
  refine (congrArg (imageAt (forgetEdge o₂ o₃))
    (Sheet.imageAt_point f h p hmk (pairShape hW o₁ o₂ o₃).sndMap h' hmk')).trans ?_
  exact imageAt_forgetEdge_point_eq_cellValue hk hc f hσ (index_sndMap_comp_δ hW)
    (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> norm_num [exchangeRows, cutRows, Strips.four] <;> exact ⟨rfl, rfl⟩)
    h' p hp hmk' _ (fun i ↦ by fin_cases i <;> rfl) _

include hp in
/-- **The cut of its target is the triangle of the corner.** -/
theorem mapPoint_forgetEdge_cut_eq_cornerTop
    (h : (exchangeSheet hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩ cutRows σ hσ).IsPiece
      (SimplexCategory.δ (2 : Fin 4))
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (hmk : ∀ i, (exchangeObjects hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩).object f
      ((exchangeSheet hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩ cutRows σ hσ).word
        ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i)) = ![o₁, o₂, o₃] i) :
    Bridge.mapPoint (forgetEdge o₂ o₃)
        (Bridge.mapPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
          (pairShape hW o₁ o₂ o₃).sndMap) (Sheet.point f h p hmk)) =
      cornerTop ((mapSpace.precomp
          (toEdge j (cubeAll Local.pairCorner (j + 1) ≫ exchangeCorner hk hc))
          (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f)))) := by
  have h' := h.comp (ChainShape.Hom.index (pairShape hW o₁ o₂ o₃).sndMap) (𝟙 _) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h'
  have hmk' := object_word_sndMap hk hc f hW hmk
  refine (congrArg (Bridge.mapPoint (forgetEdge o₂ o₃))
    (Sheet.imageAt_point f h p hmk (pairShape hW o₁ o₂ o₃).sndMap h' hmk')).trans ?_
  refine imageAt_forgetEdge_point_eq_cellValue hk hc f hσ (index_sndMap_comp_δ hW)
    (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (fun i ↦ by fin_cases i <;> decide) (fun _ ↦ ⟨rfl, rfl⟩)
    h' p hp hmk' _ (fun i ↦ by fin_cases i; rfl) _

end CobordismGeneral.Values
