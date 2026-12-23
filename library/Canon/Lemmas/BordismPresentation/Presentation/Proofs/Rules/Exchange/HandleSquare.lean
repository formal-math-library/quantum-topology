/-
A square of four handles from equations of their cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleValues
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquaresOp

/-!
# Squares from cells

Four handles of index one with known cells, two after one another on each side, with the circles
exchanged, are a square with one value forwards and backwards, with sides which pass each other, as
soon as the cells satisfy the four equations of a square.

## Main results

* `BordismPresentation.StandardPiece.hasSquareOver_of_cells`: the square.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)

variable {J : BuildInput} {hI : J.IsCircleInput} {hA : J.data.IsAnomalyFree}
  {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hA) φ ρ} {cover exists_translate natural}

variable {K L L' M : List ℕ}
  {x₁ : standardSurface (builtModel hA) K ⟶ standardSurface (builtModel hA) L}
  {x₂ : standardSurface (builtModel hA) L ⟶ standardSurface (builtModel hA) M}
  {y₁ : standardSurface (builtModel hA) K ⟶ standardSurface (builtModel hA) L'}
  {y₂ : standardSurface (builtModel hA) L' ⟶ standardSurface (builtModel hA) M}
  {α₁ : C(Circle, (standardSurface (builtModel hA) L).carrier)}
  {α₂ a b β₂ : C(Circle, (standardSurface (builtModel hA) M).carrier)}
  {β₁ : C(Circle, (standardSurface (builtModel hA) L').carrier)}
  {z₁ z₁'} {z₂ z₂'} {w₁ w₁'} {w₂ w₂'}

/-- An equation of morphisms read between isomorphic objects. -/
theorem comp_eq_of_conj {D : Type*} [Category D] {A A₀ B B₀ B' B₁ C C₀ : D} (i : A ≅ A₀)
    (j : B ≅ B₀) (j' : B' ≅ B₁) (k : C ≅ C₀) {e₁ : A ⟶ B} {e₂ : B ⟶ C} {f₁ : A ⟶ B'}
    {f₂ : B' ⟶ C} {u₁ u₂ v₁ v₂} (h₁ : i.inv ≫ e₁ ≫ j.hom = u₁) (h₂ : j.inv ≫ e₂ ≫ k.hom = u₂)
    (k₁ : i.inv ≫ f₁ ≫ j'.hom = v₁) (k₂ : j'.inv ≫ f₂ ≫ k.hom = v₂) (h : u₁ ≫ u₂ = v₁ ≫ v₂) :
    e₁ ≫ e₂ = f₁ ≫ f₂ := by
  subst h₁ h₂ k₁ k₂
  simp only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi] at h
  simpa only [← Category.assoc, cancel_mono] using h

/-- **A square from equations of cells.** -/
theorem hasSquareOver_of_cells (hx₁ : IsHandleValue hI hι H x₁ α₁ z₁ z₁')
    (hx₂ : IsHandleValue hI hι H x₂ α₂ z₂ z₂') (hy₁ : IsHandleValue hI hι H y₁ β₁ w₁ w₁')
    (hy₂ : IsHandleValue hI hι H y₂ β₂ w₂ w₂') (hzw : z₁ ≫ z₂ = w₁ ≫ w₂)
    (hzw' : z₂' ≫ z₁' = w₂' ≫ w₁') (hm : z₂ ≫ w₂' = z₁' ≫ w₁) (hm' : w₂ ≫ z₂' = w₁' ≫ z₁)
    (ha : SameCircle a α₂) (hb : SameCircle b β₂) (cA : Carried x₂ (some α₁) (some b))
    (cB : Carried y₂ (some β₁) (some a)) (hab : Apart (some a) (some b))
    {p q : Bool → (standardSurface (builtModel hA) K).carrier} (hp : StandsOn x₁ α₁ p)
    (hq : StandsOn y₁ β₁ q) :
    HasSquareOver (builtPieces hI hι H cover exists_translate natural) p q := by
  let S := builtPieces hI hι H cover exists_translate natural
  have eq {A B B' C : List ℕ} {u₁ : closed (dataOfModel φ) A ⟶ closed (dataOfModel φ) B}
      {u₂ : closed (dataOfModel φ) B ⟶ closed (dataOfModel φ) C}
      {v₁ : closed (dataOfModel φ) A ⟶ closed (dataOfModel φ) B'}
      {v₂ : closed (dataOfModel φ) B' ⟶ closed (dataOfModel φ) C} (h : u₁ ≫ u₂ = v₁ ≫ v₂) :
      ofClosed φ u₁ ≫ ofClosed φ u₂ = ofClosed φ v₁ ≫ ofClosed φ v₂ :=
    (ofClosed_comp φ _ _).symm.trans ((congrArg (ofClosed φ) h).trans (ofClosed_comp φ _ _))
  have eX : y₁ ≫ y₂ = x₁ ≫ x₂ := IsModelValue.eq H (hy₁.isModelValue.comp hy₂.isModelValue)
    ((eq hzw) ▸ hx₁.isModelValue.comp hx₂.isModelValue)
  let A : Side (x₁ ≫ x₂) a b := ⟨_, x₁, x₂, α₁, α₂, hx₁.isBelt, hx₂.isBelt, rfl, ha, cA⟩
  let B : Side (x₁ ≫ x₂) b a := ⟨_, y₁, y₂, β₁, β₂, hy₁.isBelt, hy₂.isBelt, eX, hb, cB⟩
  refine ⟨_, _, a, b, A, B, hab, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hp, hq⟩
  · exact comp_eq_of_conj (S.standardIso K) (S.standardIso L) (S.standardIso L') (S.standardIso M)
      hx₁.el_eq.1 hx₂.el_eq.1 hy₁.el_eq.1 hy₂.el_eq.1 (eq hzw)
  · show S.op.el _ ≫ S.op.el _ = S.op.el _ ≫ S.op.el _
    rw [S.el_op_one, S.el_op_one, S.el_op_one, S.el_op_one]
    refine (op_comp).symm.trans ((congrArg Quiver.Hom.op ?_).trans op_comp)
    exact (comp_eq_of_conj (S.standardIso M) (S.standardIso L)
      (S.standardIso L') (S.standardIso K) hx₂.el_eq.2 hx₁.el_eq.2 hy₂.el_eq.2 hy₁.el_eq.2
        (eq hzw'))
  · exact IsModelValue.eq H (hx₂.isModelValue.comp hy₂.isModelValue_reverse)
      ((eq hm).symm ▸ hx₁.isModelValue_reverse.comp hy₁.isModelValue)
  · exact comp_eq_of_conj (S.standardIso L) (S.standardIso M) (S.standardIso K) (S.standardIso L')
      hx₂.el_eq.1 hy₂.el_eq.2 hx₁.el_eq.2 hy₁.el_eq.1 (eq hm)
  · exact IsModelValue.eq H (hy₂.isModelValue.comp hx₂.isModelValue_reverse)
      ((eq hm').symm ▸ hy₁.isModelValue_reverse.comp hx₁.isModelValue)
  · exact comp_eq_of_conj (S.standardIso L') (S.standardIso M) (S.standardIso K) (S.standardIso L)
      hy₂.el_eq.1 hx₂.el_eq.2 hy₁.el_eq.2 hx₁.el_eq.1 (eq hm')

end BordismPresentation.StandardPiece
