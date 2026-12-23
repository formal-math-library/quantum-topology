/-
Classes followed by one standard birth determine the classes.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.StandardBirthSquares

/-!
# Births cancel for the standard pieces

A standard birth into a surface which is not empty is undone by the join of the new sphere with
the component behind it, so classes followed by one birth determine the classes.

## Main results

* `BordismPresentation.StandardPiece.cancelsBirths`: births cancel after classes.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open StandardAction (IsComponentAction componentMod)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {J : BuildInput} (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree) {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction (builtModel hA) φ ρ) {cover exists_translate natural}

include H in
/-- A birth beside a component followed by their join is the identity class. -/
theorem cls_birth_comp_join (b : ℕ) (hs : List ℕ) :
    Cell.cls (builtModel hA) (.birth (b :: hs)) ≫ Cell.cls (builtModel hA) (.join 0 b hs) =
      𝟙 (standardSurface (builtModel hA) (b :: hs)) := by
  refine (IsModelValue.eq H ((isModelValue_cls (.birth (b :: hs))).comp
    (isModelValue_cls (.join 0 b hs))) ?_).trans (Hom.ofDiffeo_refl _)
  have hid : ∀ {A : List ℕ} (x : standardSurface (builtModel hA) A ⟶
      standardSurface (builtModel hA) A) (hx : diffeoClasses 2 x), x = 𝟙 _ →
      StandardAction.map H x hx = 𝟙 _ := by
    intro A x hx e
    subst e
    exact StandardAction.map_id H A
  refine Eq.mp (congrArg (IsModelValue _ _ _) ?_) (isModelValue_ofDiffeo H
    (Diffeomorph.refl (𝓡 2) (standardSurface (builtModel hA) (b :: hs)).carrier ∞)
    (preserves_refl _))
  exact (hid _ _ (Hom.ofDiffeo_refl _)).trans (paragraph_birth_join φ b hs).symm

include hI hι H in
/-- **Classes followed by one birth determine the classes.** -/
theorem cancelsBirths : CancelsBirths := by
  intro L M P x x' y hy hne e
  obtain ⟨c, f, hf, g, hg, t⟩ := exists_translate_pieceOf hI hA hι (Piece.zero hy)
  obtain ⟨hs, rfl⟩ : ∃ hs, c = .birth hs := by
    have h := t.index_eq
    cases c <;> simp [pieceOf, Piece.index] at h
    exact ⟨_, rfl⟩
  cases hs with
  | nil =>
    exact isEmpty_closedStandard_nil.elim
      ((surfaceEquiv (closedValue (builtModel hA) [])).symm (f.symm hne.some))
  | cons b hs =>
    let F := ClosedOrientedManifold.isoOfDiffeo f hf
    have hy' : y = F.inv ≫ Cell.cls (builtModel hA) (.birth (b :: hs)) ≫ Hom.ofDiffeo g hg :=
      (F.inv_comp_eq.2 t.comm).symm
    have key : ∀ {A B C : ClosedOrientedManifold 2} {u : A ⟶ B} {v : B ⟶ A}, u ≫ v = 𝟙 A →
        ∀ (G : B ≅ C) {a a' : L ⟶ A}, a ≫ u ≫ G.hom = a' ≫ u ≫ G.hom → a = a' := by
      intro A B C u v huv G a a' h
      simpa [huv] using congrArg (fun z => z ≫ G.inv ≫ v) h
    rw [hy'] at e
    exact (cancel_mono F.inv).1 (key (cls_birth_comp_join hA H b hs)
      (ClosedOrientedManifold.isoOfDiffeo g hg)
      ((Category.assoc _ _ _).trans (e.trans (Category.assoc _ _ _).symm)))

end BordismPresentation.StandardPiece
