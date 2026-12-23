import Canon.CategoryTheory.Presentable.DGCategory.Postnikov

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

section Postnikov

variable {X : SSet.{u}} {t : X.TStructure} {q : nerve (ULift.{u} ℕ∞ᵒᵈ) ⟶ X}

/-- A tower whose stages all lie in `C^{≥0}`, with legs whose fibres lie in `C^{≤-n-1}`, is a
Postnikov tower: stage `n` need only lie in `C^{≥-n}`, cohomologically indexed. -/
theorem TStructure.isPostnikovTower_of_ge_zero
    (h : ∀ n : ℕ, t.ge 0 (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨OrderDual.toDual (n : ℕ∞)⟩)) ∧
      ∃ s : cube 2 ⟶ X, IsCartesianCube s ∧ IsZeroObject X (cubeCorner s {1}) ∧
        squareEdge s = q.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE
          (show (⟨OrderDual.toDual ⊤⟩ : ULift.{u} ℕ∞ᵒᵈ) ≤ ⟨OrderDual.toDual (n : ℕ∞)⟩ from
            (le_top : (n : ℕ∞) ≤ ⊤)))) ∧
        t.le (-n - 1) (cubeCorner s ∅)) :
    t.IsPostnikovTower q :=
  fun n ↦ ⟨t.ge_mono (by omega) (h n).1, (h n).2⟩

/-- The fibre `τ^{≤-n-1} x` of the leg `x → q(n)` of a Postnikov tower is left orthogonal to the
stage `q(n) = τ^{≥-n} x`: `Map(τ^{≤-n-1} x, q(n))` is contractible. -/
theorem TStructure.IsPostnikovTower.exists_fiber_orthogonal (h : t.IsPostnikovTower q) (n : ℕ) :
    ∃ s : cube 2 ⟶ X, IsCartesianCube s ∧ IsZeroObject X (cubeCorner s {1}) ∧
      squareEdge s = q.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE
        (show (⟨OrderDual.toDual ⊤⟩ : ULift.{u} ℕ∞ᵒᵈ) ≤ ⟨OrderDual.toDual (n : ℕ∞)⟩ from
          (le_top : (n : ℕ∞) ≤ ⊤)))) ∧
      trivialFibrations (toUnit (homSpace X (cubeCorner s ∅)
        (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨OrderDual.toDual (n : ℕ∞)⟩)))) := by
  obtain ⟨hge, s, hs, hz, he, hle⟩ := h n
  refine ⟨s, hs, hz, he, t.orthogonal hle ?_⟩
  rwa [show -(n : ℤ) - 1 + 1 = -n by ring]

/-- Convergence passes to a t-structure `t'` with smaller `C'^{≥n} ⊆ C^{≥n}` and
`C'^{≤n} ⊆ C^{≤n}`: every `t'`-Postnikov tower is a `t`-Postnikov tower. -/
theorem TStructure.HasConvergentPostnikovTowers.mono {t' : X.TStructure}
    (hge : ∀ n x, t'.ge n x → t.ge n x) (hle : ∀ n x, t'.le n x → t.le n x)
    (h : t.HasConvergentPostnikovTowers) : t'.HasConvergentPostnikovTowers := by
  intro q hq
  refine h q fun n ↦ ?_
  obtain ⟨hg, s, hs, hz, he, hl⟩ := hq n
  exact ⟨hge _ _ hg, s, hs, hz, he, hle _ _ hl⟩

/-- Degenerate case: on an ∞-category with no objects (the empty simplicial set, which carries a
t-structure), every t-structure has convergent Postnikov towers. -/
theorem TStructure.hasConvergentPostnikovTowers_of_isEmpty (hX : IsEmpty (X _⦋0⦌))
    (t : X.TStructure) : t.HasConvergentPostnikovTowers := fun q _ ↦
  (hX.false (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨OrderDual.toDual (0 : ℕ∞)⟩))).elim

end Postnikov

end SSet
