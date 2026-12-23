/-
Homotopies across the cells of the complex of cut systems.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Canon.Surface.CutSystem.MoveGraph

/-!
# Homotopies across cells

Two sides of a triangle, a square or a pentagon of cut systems are homotopic.

## Main results

* `Surface.CutSystem.IsTriangle.walkHomotopic`
* `Surface.CutSystem.IsSquare.walkHomotopic`
* `Surface.CutSystem.IsPentagon.walkHomotopic`
-/

namespace Surface.CutSystem

open SimpleGraph

variable {X : Type*} [TopologicalSpace X] {g : ℕ} {s t u v : CutSystem X g}

/-- Two sides of a triangle are homotopic to the third. -/
theorem IsTriangle.walkHomotopic (h : IsTriangle s t u) (h₁ : (moveGraph X g).Adj s t)
    (h₂ : (moveGraph X g).Adj t u) (h₃ : (moveGraph X g).Adj s u) :
    WalkHomotopic (cells X g) (.cons h₁ (.cons h₂ .nil)) (.cons h₃ .nil) := by
  have hc : Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃.symm .nil)) ∈ cells X g s :=
    .inl ⟨t, u, h, rfl⟩
  exact .of_append_reverse_nil (WalkHomotopic.of_mem hc)

/-- Two sides of a square are homotopic to the two others. -/
theorem IsSquare.walkHomotopic (h : IsSquare s t u v) (h₁ : (moveGraph X g).Adj s t)
    (h₂ : (moveGraph X g).Adj t u) (h₃ : (moveGraph X g).Adj s v)
    (h₄ : (moveGraph X g).Adj v u) :
    WalkHomotopic (cells X g) (.cons h₁ (.cons h₂ .nil)) (.cons h₃ (.cons h₄ .nil)) := by
  have hc : Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₄.symm (Walk.cons h₃.symm .nil))) ∈
      cells X g s := .inr (.inl ⟨t, u, v, h, rfl⟩)
  exact .of_append_reverse_nil (WalkHomotopic.of_mem hc)

/-- Three sides of a pentagon are homotopic to the two others. -/
theorem IsPentagon.walkHomotopic {w : Fin 5 → CutSystem X g} (h : IsPentagon w)
    (h₀ : (moveGraph X g).Adj (w 0) (w 1)) (h₁ : (moveGraph X g).Adj (w 1) (w 2))
    (h₂ : (moveGraph X g).Adj (w 2) (w 3)) (h₃ : (moveGraph X g).Adj (w 0) (w 4))
    (h₄ : (moveGraph X g).Adj (w 4) (w 3)) :
    WalkHomotopic (cells X g) (.cons h₀ (.cons h₁ (.cons h₂ .nil)))
      (.cons h₃ (.cons h₄ .nil)) := by
  have hs : (Walk.cons h₀ (.cons h₁ (.cons h₂ (.cons h₄.symm (.cons h₃.symm .nil))))).support =
      List.ofFn w ++ [w 0] := by simp [List.ofFn_succ]
  have hc : Walk.cons h₀ (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₄.symm (Walk.cons h₃.symm .nil))))
      ∈ cells X g (w 0) := .inr (.inr ⟨w, h, rfl, hs⟩)
  exact .of_append_reverse_nil (WalkHomotopic.of_mem hc)

end Surface.CutSystem
