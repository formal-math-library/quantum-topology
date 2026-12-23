import Canon.BMW.TangleAlgebra
import Canon.Lemmas.BMW.TangleEval.Invariance
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Matrices for the Kauffman tangle algebra

For `λ = 11`, `δ = 10` and `z = 8` in `ℤ/19`, the parameters of the Kauffman bracket at `A = 2`,
the state sums of diagrams satisfy Kauffman's local relations, so they give a representation of the
Kauffman tangle algebra by matrices.

## Main definitions

* `TangleEval.matrixRep`: the representation.
-/

open Diagram KauffmanTangleAlgebra

noncomputable section

namespace TangleEval

variable {n : ℕ}

/-- The unit `11` of `ℤ/19`. -/
def eleven : Kˣ := ⟨11, 7, by decide, by decide⟩

/-- The matrices of diagrams that agree outside a region satisfy a linear relation between the state
sums of their parts in the region. -/
theorem wordMatrix_inContext {u v L₁ L₂ L₃ L₄ : List (List Elementary)} {l r k h : ℕ} (c d : K)
    (hne : L₁ ≠ []) (h₁ : IsSliced L₁ k h) (h₂ : IsSliced L₂ k h) (h₃ : IsSliced L₃ k h)
    (h₄ : IsSliced L₄ k h) (hw : IsSliced (inContext u v l r L₁) n n)
    (e : ∀ x ∈ states h, ∀ y ∈ states k,
      wordW L₁ x y - d * wordW L₂ x y = c * (wordW L₃ x y - d * wordW L₄ x y)) :
    wordMatrix n (inContext u v l r L₁) - d • wordMatrix n (inContext u v l r L₂) =
      c • (wordMatrix n (inContext u v l r L₃) - d • wordMatrix n (inContext u v l r L₄)) := by
  have hu := (isSliced_split hne h₁ hw).1
  funext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, wordMatrix, inContext,
    wordW_context hu h₁ List.length_ofFn, wordW_context hu h₂ List.length_ofFn,
    wordW_context hu h₃ List.length_ofFn, wordW_context hu h₄ List.length_ofFn, ← sumStates_sub,
    ← sumStates_mul_left]
  exact sumStates_congr fun a _ => sumStates_congr fun m hm => sumStates_congr fun b _ =>
    sumStates_congr fun m' hm' => by
      linear_combination (wordW u (List.ofFn p) (a ++ m ++ b) *
        wordW v (a ++ m' ++ b) (List.ofFn q)) * e m (mem_states hm) m' (mem_states hm')

/-- The state sums satisfy Kauffman's relations. -/
theorem lift_toMatrix_eq {x y : MonoidAlgebra K (StripTangle n)} (h : Rel K eleven 10 8 n x y) :
    MonoidAlgebra.lift K _ _ (toMatrix n) x = MonoidAlgebra.lift K _ _ (toMatrix n) y := by
  have hd : ∀ {w : List (List Elementary)} (h : IsSliced w n n),
      MonoidAlgebra.lift K _ _ (toMatrix n) (diagram K h) = wordMatrix n w :=
    fun h => MonoidAlgebra.lift_of _ _
  obtain ⟨u, v, l, r, ⟨h, _, _, _, rfl, rfl⟩ | ⟨h, _, rfl, rfl⟩ | ⟨h, _, rfl, rfl⟩ |
    ⟨h, _, rfl, rfl⟩⟩ := h <;> simp only [map_sub, map_smul, hd]
  · simpa using wordMatrix_inContext (k := 2) (h := 2) 8 1 (by simp) (by decide) (by decide)
      (by decide) (by decide) h (L₂ := [[.crossNeg]]) (L₃ := [[.min], [.max]]) (L₄ := [[.id, .id]])
      (by decide +kernel)
  · simpa using wordMatrix_inContext (k := 0) (h := 2) _ 0 (by simp) (by decide) (by decide)
      (by decide) (by decide) h (L₂ := [[.min]]) (L₃ := [[.min]]) (L₄ := [[.min]])
      (by decide +kernel)
  · simpa using wordMatrix_inContext (k := 0) (h := 2) _ 0 (by simp) (by decide) (by decide)
      (by decide) (by decide) h (L₂ := [[.min]]) (L₃ := [[.min]]) (L₄ := [[.min]])
      (by decide +kernel)
  · simpa using wordMatrix_inContext (k := 0) (h := 0) 10 0 (by simp) (by decide) (by decide)
      (by decide) (by decide) h (L₂ := []) (L₃ := []) (L₄ := []) (by decide +kernel)

/-- **The representation by state sums** of the Kauffman tangle algebra. -/
def matrixRep (n : ℕ) :
    KauffmanTangleAlgebra K eleven 10 8 n →ₐ[K] Matrix (Fin n → Bool) (Fin n → Bool) K :=
  RingQuot.liftAlgHom K ⟨MonoidAlgebra.lift K _ _ (toMatrix n), fun _ _ h => lift_toMatrix_eq h⟩

theorem matrixRep_mk {w : List (List Elementary)} (h : IsSliced w n n) :
    matrixRep n (mk eleven 10 8 (StripTangle.mk w h)) = wordMatrix n w :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MonoidAlgebra.lift_of _ _)

end TangleEval
