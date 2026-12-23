import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberSlides
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeWords

/-!
# The letters of the members of the exchange

The member at `1` has two letters back and forth between the objects above and below the window:
its lowest row between the ends of the first direction, and its highest row between the cuts.
They give word points, with these as letters up to components.

## Main definitions

* `CobordismGeneral.Exchange.exchangeMark`: the two objects.
* `CobordismGeneral.Exchange.letterLeft`, `letterRight`: the letters.
* `CobordismGeneral.Exchange.HasExchangeLetters`: word points with these letters.

## Main results

* `CobordismGeneral.Exchange.exists_hasExchangeLetters`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree)

noncomputable section

namespace CobordismGeneral.Exchange

/-- A part given by compositions with an admissible one is admissible. -/
theorem Sheet.IsPiece.of_comp {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
    {Q : CriticalData (j + 2 + 1) → Prop} {ι : Type} {O : ObjectModels j c Q ι} {A G E : ℕ}
    {S : Sheet O P A G E} {a a' b b' e e' : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌}
    {k : ⦋e⦌ ⟶ ⦋E⦌} {f₁ : ⦋a'⦌ ⟶ ⦋A⦌} {g₁ : ⦋b'⦌ ⟶ ⦋G⦌} {k₁ : ⦋e'⦌ ⟶ ⦋E⦌}
    (h : S.IsPiece f g k) (f' : ⦋a'⦌ ⟶ ⦋a⦌) (g' : ⦋b'⦌ ⟶ ⦋b⦌) (k' : ⦋e'⦌ ⟶ ⦋e⦌)
    (ef : f' ≫ f = f₁) (eg : g' ≫ g = g₁) (ek : k' ≫ k = k₁) : S.IsPiece f₁ g₁ k₁ :=
  ef ▸ eg ▸ ek ▸ h.comp f' g' k'

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}
  (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0) {Z : Local.Diagram (j + 3)}
  (yv : (criticalSub (n := j + 2) (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z)

variable (hc B₀) in
/-- The two objects of the exchange, `false` below the window and `true` above it. -/
abbrev exchangeMark : Bool → Objects (diagramTriple (lastThree j ⋙ Z)) :=
  fun s ↦ (exchangeObjects hc B₀).object yv s

/-- The parameter one is allowed. -/
theorem abs_one_le : |(1 : ℝ)| ≤ 1 := by simp

/-- The parameter minus one is allowed. -/
theorem abs_neg_one_le : |(-1 : ℝ)| ≤ 1 := by simp

section

include hB

/-- The lowest row of the member at `1` between the ends of the first direction. -/
theorem isPiece_letterLeft :
    (memberSheet hc B₀ 1 abs_one_le).IsPiece (between (m := 3) 0 3)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  (isPiece_member_whole hB (Or.inl rfl)).of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)

/-- The highest row of the member at `1` between the two cuts. -/
theorem isPiece_letterRight :
    (memberSheet hc B₀ 1 abs_one_le).IsPiece (between (m := 3) 1 2)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  (isPiece_member_after hB (Or.inl rfl)).of_comp (between (m := 3) 1 2)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.comp_id _)
    (by decide) (Category.comp_id _)

/-- **The letter from the object above to the object below.** -/
def letterLeft :
    levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
      (edgeShape (exchangeMark hc B₀ yv true) (exchangeMark hc B₀ yv false))) 0 :=
  Sheet.point yv (isPiece_letterLeft hB) PUnit.unit fun i ↦ by fin_cases i <;> rfl

/-- **The letter from the object below to the object above.** -/
def letterRight :
    levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
      (edgeShape (exchangeMark hc B₀ yv false) (exchangeMark hc B₀ yv true))) 0 :=
  Sheet.point yv (isPiece_letterRight hB) PUnit.unit fun i ↦ by fin_cases i <;> rfl

end

variable (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Z)))

/-- Word points over the two objects with the two letters in their components. -/
def HasExchangeLetters
    (T : WordPoints (diagramTriple (lastThree j ⋙ Z)) (exchangeMark hc B₀ yv)) : Prop :=
  ∀ (hf : IsAlternating false true 1) (hh : IsAlternating true false 1),
    SSet.π₀.mk ((T.wordSystem (isTripleSegal_diagramTriple hZ)).word 1 hf).mark =
        SSet.π₀.mk (letterRight hB yv) ∧
      SSet.π₀.mk ((T.wordSystem (isTripleSegal_diagramTriple hZ)).word 1 hh).mark =
        SSet.π₀.mk (letterLeft hB yv)

/-- **The word points of the exchange.** -/
theorem exists_hasExchangeLetters (hF : Canon.IsInjectivelyFibrant (lastThree j ⋙ Z)) :
    ∃ T : WordPoints (diagramTriple (lastThree j ⋙ Z)) (exchangeMark hc B₀ yv),
      HasExchangeLetters hB yv hZ T := by
  have hF₁ : Canon.IsInjectivelyFibrant
      ((Functor.curry.obj (lastThree j ⋙ Z)).obj (1 : ℕ)) :=
    hF.sectR (D := HigherCat.SegalGamma) (1 : ℕ)
  obtain ⟨T, hT⟩ := exists_wordPoints hF₁ (hZ.2 (1 : ℕ)).1.1 (exchangeMark hc B₀ yv)
    (Bool.rec (letterRight hB yv) (letterLeft hB yv))
  exact ⟨T, fun hf hh ↦ ⟨hT false hf, hT true hh⟩⟩

end CobordismGeneral.Exchange
