import Canon.Bridge.Proofs.CGP.SlicedInverse
import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.StackFigures

/-!
# Figures of words

A straight word is moved, slice after slice from the top, to a graph that shows the figure of the
expression of the word, as soon as straight slices can be moved to their figures: a move in one
slab keeps what is shown in the others. The Reshetikhin–Turaev value of that expression is the
value of the word.

## Main results

* `RibbonSkein.OtherBridge.exists_showsFigure_word`.
* `RibbonSkein.OtherBridge.eval_wordExpression`.
-/

universe w v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle TangleEnd
  RibbonCategory)
open Canon.Skein (IsPositiveEmbedding columnBox columnBox_subset)
open RibbonDiagramB.OtherBridge (sliceExpression wordExpression nest)

section Word

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A straight word is moved to the figure of its expression.** -/
theorem exists_showsFigure_word (hφ : IsPositiveEmbedding o φ)
    (hslice : ∀ {a b : ℝ} {x : SlicedTangle.Slice V (CouponColour V)}
      {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}, a < b →
      IsStraightSlice φ T x a b → CouponsShown φ T (columnBox a b) →
        ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure) :
    ∀ {s t : List (TangleEnd V)} (w : List (SlicedTangle.Slice V (CouponColour V)))
      (h : SlicedTangle.IsPath s w t) {a b : ℝ}, a < b →
      ∀ {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M},
        IsStraightWord φ T w s a b → CouponsShown φ T (columnBox a b) →
        ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (wordExpression w h).figure
  | s, t, [], h, a, b, hab, T, hT, _ => by
    obtain rfl : s = t := h
    exact ⟨T, IsMovedIn.refl, IsNestRow.showsFigure hT hφ hab _⟩
  | _, t, x :: w, h, a, b, hab, T, hT, hc => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨-, hrow, hx, hw⟩ := hT
    obtain ⟨T₁, h₁, hD⟩ := exists_showsFigure_word hφ hslice w h' (by linarith) hw
      (hc.mono (columnBox_subset (by linarith) le_rfl))
    obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn (wordExpression w h')
    obtain ⟨S', hS'⟩ := RibbonDiagramB.isDrawn (sliceExpression x)
    rw [← hD'] at hD
    obtain ⟨T₂, h₂, hrow₂, hS, hD₂⟩ := exists_showsFigure_cons (F := S') hφ (a := a)
      (m := (a + b) / 2) (q := (a + 3 * b) / 4) (b := b) (by linarith) (by linarith) (by linarith)
      (fun T' h e => hS'.symm ▸ hslice (by linarith) (hx.congr e) (h.couponsShown
        (hc.mono (columnBox_subset (by linarith) (by linarith))))) hrow hx h₁ hD
    rw [hS'] at hS
    rw [hD'] at hD₂
    exact ⟨T₂, h₂, (hrow₂.showsFigure hφ (by linarith) _).stack rfl hab.le
      (hS.stack (by ring) (by linarith) hD₂)⟩

end Word

section Value

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V]

open RibbonDiagramB.OtherBridge (lineIso evalFunctor line_nest)

/-- The value of the expression of a word is the value of the word between fixed isomorphisms. -/
theorem eval_wordExpression (θ : 𝟭 V ≅ 𝟭 V)
    (hθ : ∀ X : V, θ.hom.app X = (RibbonCategory.twist X).hom) {s t : List (TangleEnd V)}
    (d : SlicedTangle V (CouponColour V) s t) :
    RibbonDiagramB.eval θ (wordExpression d.slices d.isPath) =
      ((lineIso (nest s)).inv ≫ eqToHom (congrArg evalFunctor.obj (line_nest s))) ≫
        d.eval id (fun _ _ f => f) ≫
          eqToHom (congrArg evalFunctor.obj (line_nest t)).symm ≫ (lineIso (nest t)).hom := by
  rw [← cancel_epi (lineIso (nest s)).hom,
    ← RibbonDiagramB.OtherBridge.evaluation_map_sliced θ hθ,
    RibbonDiagramB.OtherBridge.sliced_wordExpression, evalFunctor.map_comp, evalFunctor.map_comp,
    eqToHom_map, eqToHom_map]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

end Value

end RibbonSkein.OtherBridge
