import Canon.InfinityCat.EdgeSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Tests for simplicial subsets cut out by edges

* `mem_zero_iff`: a vertex is a member exactly when its degenerate edge is.
* `mem_one_iff`: an edge is a member exactly when it and the degenerate edges at its ends are.
* `edgeSubcomplex_univ`: with all edges it is everything.
* `step_mem_iff`: in the nerve of `ℕ` cut out by the steps of even length, the edge from `a` to
  `b` is a member exactly when `b - a` is even.
-/

namespace InfinityCat.EdgeSubcomplexSanity

open CategoryTheory Simplicial Opposite

universe u

variable {X : SSet.{u}} {P : Set (X _⦋1⦌)}

/-- A vertex is a member exactly when its degenerate edge is in `P`. -/
theorem mem_zero_iff (x : X _⦋0⦌) :
    x ∈ (edgeSubcomplex X P).obj (op ⦋0⦌) ↔ X.σ 0 x ∈ P := by
  refine ⟨fun h ↦ h (SimplexCategory.σ 0), fun h e ↦ ?_⟩
  obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
  exact h

/-- An edge is a member exactly when it and the degenerate edges at its two ends are in `P`. -/
theorem mem_one_iff (f : X _⦋1⦌) :
    f ∈ (edgeSubcomplex X P).obj (op ⦋1⦌) ↔
      f ∈ P ∧ X.σ 0 (X.δ 1 f) ∈ P ∧ X.σ 0 (X.δ 0 f) ∈ P := by
  have h : ∀ e : ⦋1⦌ ⟶ ⦋1⦌, e = 𝟙 _ ∨ e = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
      e = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
    intro e
    have he := e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rcases Fin.exists_fin_two.1 ⟨e.toOrderHom 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.1 ⟨e.toOrderHom 1, rfl⟩ with h1 | h1
    · exact Or.inr (Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
        fin_cases i <;> first | exact h0 | exact h1))))
    · exact Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
        fin_cases i <;> first | exact h0 | exact h1)))
    · exfalso
      rw [h0, h1] at he
      exact absurd he (by decide)
    · exact Or.inr (Or.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
        fin_cases i <;> first | exact h0 | exact h1))))
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have h₁ := hf (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1)
    have h₀ := hf (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0)
    have hid := hf (𝟙 _)
    rw [op_comp, Functor.map_comp_apply] at h₁ h₀
    rw [op_id, Functor.map_id_apply] at hid
    exact ⟨hid, h₁, h₀⟩
  · rintro ⟨h', h₁, h₀⟩ e
    rcases h e with rfl | rfl | rfl
    · rwa [op_id, Functor.map_id_apply]
    · rwa [op_comp, Functor.map_comp_apply]
    · rwa [op_comp, Functor.map_comp_apply]

/-- With all edges the simplicial subset is everything. -/
theorem edgeSubcomplex_univ : edgeSubcomplex X Set.univ = ⊤ := by
  ext d x
  exact iff_of_true (fun _ ↦ trivial) trivial

/-- The even steps in the nerve of the natural numbers. -/
def evenSteps : Set ((nerve ℕ) _⦋1⦌) :=
  {e | Even (ComposableArrows.right (F := e) - ComposableArrows.left (F := e))}

/-- In the nerve of `ℕ` cut out by the even steps the edge from `a` to `b` is a member exactly
when `b - a` is even. -/
theorem step_mem_iff (a b : ℕ) (h : a ≤ b) :
    (show (nerve ℕ) _⦋1⦌ from ComposableArrows.mk₁ (homOfLE h)) ∈
      (edgeSubcomplex (nerve ℕ) evenSteps).obj (op ⦋1⦌) ↔ Even (b - a) := by
  rw [mem_one_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, ?_⟩⟩
  · change Even (a - a)
    simp
  · change Even (b - b)
    simp

end InfinityCat.EdgeSubcomplexSanity
