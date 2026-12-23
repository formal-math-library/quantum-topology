/-
Pins of the columns of families of members.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CellFillers
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Members with pins of their columns

Members with values at the cells of a bisimplicial space and pins of the columns of their values
form a Kan complex. Where the degeneracy of members and that of values at the objects are weak
equivalences, so is the degeneracy of pinned members.

## Main results

* `FusionFieldTheory.Extension.isWeakEquivalence_pullback_map`: base changes of fibrations along
  a weak equivalence of cospans.
* `FusionFieldTheory.Extension.isWeakEquivalence_pinned_degeneracy`: pins of degenerate columns.
* `FusionFieldTheory.Extension.isWeakEquivalence_pinnedColumns`,
  `isWeakEquivalence_pinnedSides`: **degeneracies of pinned members**.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra HigherCat HigherCat.Bridge SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Extension

section Pullback

variable {A B E A' B' E' : SSet.{u}} {f : A ⟶ B} {p : E ⟶ B} {f' : A' ⟶ B'} {p' : E' ⟶ B'}
  [Fibration p]

/-- A base change of a fibration to a Kan complex is a Kan complex. -/
theorem kanComplex_pullback [SSet.KanComplex A] : SSet.KanComplex (pullback p f) :=
  have := fibration_of_isPullback (IsPullback.of_hasPullback p f)
  isFibrant_of_fibration (pullback.snd p f)

/-- **Base changes of fibrations along a weak equivalence of cospans** are weakly equivalent. -/
theorem isWeakEquivalence_pullback_map [Fibration p'] [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex E] [SSet.KanComplex A'] [SSet.KanComplex B'] [SSet.KanComplex E'] {α : A ⟶ A'}
    {β : B ⟶ B'} {ε : E ⟶ E'} (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β)
    (hε : IsWeakEquivalence ε) (hp : p ≫ β = ε ≫ p') (hf : f ≫ β = α ≫ f') :
    IsWeakEquivalence (pullback.map p f p' f' ε α β hp hf) := by
  have h := isWeakEquivalence_hoPullback_lift_of_isPullback (IsPullback.of_hasPullback p f)
  have h' := isWeakEquivalence_hoPullback_lift_of_isPullback (IsPullback.of_hasPullback p' f')
  refine h'.of_comp_right ?_
  rw [hoPullback.comp_lift, hoPullback.lift_congr _ (pullback.lift_snd _ _ _)
    (pullback.lift_fst _ _ _), ← hoPullback.lift_map (α := α) (β := ε) (γ := β) _ hf hp]
  exact h.comp (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα hε hβ hf hp)

end Pullback

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))

include hrows in
/-- **Pins of degenerate columns**: the levels of pinned objects are equivalent by degeneracy. -/
theorem isWeakEquivalence_pinned_degeneracy {c b : SimplexCategoryᵒᵖ} (θ : c ⟶ b) :
    HigherCat.IsWeakEquivalence ((pinned Y _⦋0⦌).map θ) := by
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_pinnedMark hrows b) ?_
  have h := (pinnedMark Y).naturality θ
  rw [h]
  exact (isWeakEquivalence_pinnedMark hrows c).comp (isWeakEquivalence_id _)

section Members

variable {b : ℕ}

/-- A simplicial set of members, with values at the columns of level `b`, and pins of these. -/
abbrev PinnedColumns {D : SSet.{0}} (N : D ⟶ (Y _⦋0⦌) _⦋b⦌) : SSet.{0} :=
  pullback (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌)) N

variable {D D₀ : SSet.{0}} {N : D ⟶ (Y _⦋0⦌) _⦋b⦌} {N₀ : D₀ ⟶ (Y _⦋0⦌) _⦋0⦌} {s : D₀ ⟶ D}

/-- The degeneracy of pinned columns. -/
def pinnedDegeneracy (hs : N₀ ≫ (Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op = s ≫ N) :
    PinnedColumns N₀ ⟶ PinnedColumns N :=
  pullback.map _ _ _ _ ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op) s
    ((Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op)
    (((pinnedι Y).app (op ⦋0⦌)).naturality _).symm hs

include hrows in
/-- **The degeneracy of pinned columns is a weak equivalence** where those of members and of
values are. -/
theorem isWeakEquivalence_pinnedColumns [SSet.KanComplex D] [SSet.KanComplex D₀]
    (hD : HigherCat.IsWeakEquivalence s)
    (hY : HigherCat.IsWeakEquivalence ((Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op))
    (hs : N₀ ≫ (Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op = s ≫ N) :
    HigherCat.IsWeakEquivalence (pinnedDegeneracy hs) := by
  have := fun n : SimplexCategoryᵒᵖ => (hrows (op ⦋0⦌)).kanComplex_obj n
  have := fun n : SimplexCategoryᵒᵖ => (isSegalSpace_pinned_row hrows (op ⦋0⦌)).kanComplex_obj n
  have := fibration_pinnedι_app hrows (op ⦋0⦌) (op ⦋b⦌)
  have := fibration_pinnedι_app hrows (op ⦋0⦌) (op ⦋0⦌)
  exact isWeakEquivalence_pullback_map hD hY (isWeakEquivalence_pinned_degeneracy hrows _)
    (((pinnedι Y).app (op ⦋0⦌)).naturality _).symm hs

variable (Y b) in
/-- The map forgetting the pins of two columns. -/
abbrev sidesι : ((pinned Y _⦋0⦌) _⦋b⦌) ⊗ ((pinned Y _⦋0⦌) _⦋b⦌) ⟶
    ((Y _⦋0⦌) _⦋b⦌) ⊗ ((Y _⦋0⦌) _⦋b⦌) :=
  ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌) ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌)

/-- Members with values at two columns, and pins of both. -/
abbrev PinnedSides {D : SSet.{0}} (C₀ C₁ : D ⟶ (Y _⦋0⦌) _⦋b⦌) : SSet.{0} :=
  pullback (sidesι Y b) (lift C₀ C₁)

variable {C₀ C₁ : D ⟶ (Y _⦋0⦌) _⦋b⦌} {E₀ E₁ : D₀ ⟶ (Y _⦋0⦌) _⦋0⦌}

/-- The degeneracy of pinned sides. -/
def sidesDegeneracy (h₀ : E₀ ≫ (Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op = s ≫ C₀)
    (h₁ : E₁ ≫ (Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op = s ≫ C₁) :
    PinnedSides E₀ E₁ ⟶ PinnedSides C₀ C₁ :=
  pullback.map _ _ _ _
    ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op ⊗ₘ
      (pinned Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op) s
    ((Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op ⊗ₘ
      (Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op)
    (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← ((pinnedι Y).app (op ⦋0⦌)).naturality])
    (by rw [lift_map, comp_lift, h₀, h₁])

include hrows in
/-- **The degeneracy of pinned sides is a weak equivalence** where those of members and of values
are. -/
theorem isWeakEquivalence_pinnedSides [SSet.KanComplex D] [SSet.KanComplex D₀]
    (hD : HigherCat.IsWeakEquivalence s)
    (hY : HigherCat.IsWeakEquivalence ((Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op))
    (h₀ : E₀ ≫ (Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op = s ≫ C₀)
    (h₁ : E₁ ≫ (Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op = s ≫ C₁) :
    HigherCat.IsWeakEquivalence (sidesDegeneracy h₀ h₁) := by
  have := fun n : SimplexCategoryᵒᵖ => (hrows (op ⦋0⦌)).kanComplex_obj n
  have := fun n : SimplexCategoryᵒᵖ => (isSegalSpace_pinned_row hrows (op ⦋0⦌)).kanComplex_obj n
  have := fun n : SimplexCategoryᵒᵖ => kanComplex_tensor ((Y _⦋0⦌).obj n) ((Y _⦋0⦌).obj n)
  have := fun n : SimplexCategoryᵒᵖ =>
    kanComplex_tensor ((pinned Y _⦋0⦌).obj n) ((pinned Y _⦋0⦌).obj n)
  have h := fun n : SimplexCategoryᵒᵖ => fibration_pinnedι_app hrows (op ⦋0⦌) n
  have := fun n : SimplexCategoryᵒᵖ => @fibration_tensorHom _ _ _ _
    (((pinnedι Y).app (op ⦋0⦌)).app n) (((pinnedι Y).app (op ⦋0⦌)).app n) (h n) (h n)
  exact isWeakEquivalence_pullback_map hD (isWeakEquivalence_tensorHom_of_kanComplex hY hY)
    (isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_pinned_degeneracy hrows _)
      (isWeakEquivalence_pinned_degeneracy hrows _))
    (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← ((pinnedι Y).app (op ⦋0⦌)).naturality])
    (by rw [lift_map, comp_lift, h₀, h₁])

end Members

end FusionFieldTheory.Extension
