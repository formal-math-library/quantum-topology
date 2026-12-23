import Canon.CategoryTheory.Endofunctor.Coalgebra.Sanity

section
universe u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SimplicialCategory
noncomputable section
namespace SSet.Endofunctor.CoalgebraSanity

/-- The square `Δ¹ × Δ¹` as the triangles `013` and `023` of `Δ³`, `(s, t) ↦ s + 2 t`.

See more: Nikolaus–Scholze, On topological cyclic homology, Construction II.5.2.
Catalogue: ht-con-the-endofunctor-f-on-coalgebras-and-the-transformation-id-f. -/
def squareIncl : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[3] where
  app _ := ↾fun p => stdSimplex.objMk
    ⟨fun i => ⟨(stdSimplex.asOrderHom p.1 i).val + 2 * (stdSimplex.asOrderHom p.2 i).val, by
      have := (stdSimplex.asOrderHom p.1 i).isLt
      have := (stdSimplex.asOrderHom p.2 i).isLt
      change _ < 3 + 1
      omega⟩, fun _ _ h => Fin.mk_le_mk.2 (Nat.add_le_add
        ((stdSimplex.asOrderHom p.1).monotone h)
        (Nat.mul_le_mul_left 2 ((stdSimplex.asOrderHom p.2).monotone h)))⟩
  naturality _ _ _ := rfl

end SSet.Endofunctor.CoalgebraSanity
end
end

section
universe u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SimplicialCategory
noncomputable section
namespace SSet.Endofunctor.CoalgebraSanity

/-- The collapse `(s, t) ↦ s + t` is the degeneracy `σ¹ : Δ³ ⟶ Δ²` restricted to the square
`013 ∪ 023` of `Δ³`, a composite of a degeneracy map as the source says.
See more: Nikolaus–Scholze, On topological cyclic homology, Construction II.5.2.
Catalogue: ht-con-the-endofunctor-f-on-coalgebras-and-the-transformation-id-f. -/
theorem squareIncl_σ_one : squareIncl.{u} ≫ stdSimplex.σ 1 = squareCollapse := by
  ext ⟨⟨d⟩⟩ ⟨p, q⟩ i
  have hp := (stdSimplex.asOrderHom p i).isLt
  have hq := (stdSimplex.asOrderHom q i).isLt
  change ((Fin.predAbove (1 : Fin 3) ⟨(stdSimplex.asOrderHom p i).val +
    2 * (stdSimplex.asOrderHom q i).val, by omega⟩ : Fin 3) : ℕ) =
      (stdSimplex.asOrderHom p i).val + (stdSimplex.asOrderHom q i).val
  have key (a b : Fin 2) (h : a.val + 2 * b.val < 3 + 1) :
      ((Fin.predAbove (1 : Fin 3) ⟨a.val + 2 * b.val, h⟩ : Fin 3) : ℕ) = a.val + b.val := by
    fin_cases a <;> fin_cases b <;> rfl
  exact key _ _ _

/-- For every `μ`, the 3-simplex `s¹(comp)` on `X, F X, F X, F² X` has as faces `012` and `123`
the two printed 2-simplices `X → F X = F X` (`s¹ φ`) and `F X = F X → F² X` (`s⁰ (F φ)`), glued
along the identity edge `F X = F X`, and restricts on the square `013 ∪ 023` to the square of
`μ_(X, φ)`.
See more: Nikolaus–Scholze, On topological cyclic homology, Construction II.5.2.
Catalogue: ht-con-the-endofunctor-f-on-coalgebras-and-the-transformation-id-f. -/
theorem unit_printed_faces {C : SSet.{u}} {F : C ⟶ C} (μ : CoalgebraUnit F) :
    (μ.comp ≫ (pre (stdSimplex.σ 1)).app C) ≫ (pre (stdSimplex.δ 3)).app C =
        (inserter.arrow _ _ : coalgebras F ⟶ _) ≫ (pre (stdSimplex.σ 1)).app C ∧
      (μ.comp ≫ (pre (stdSimplex.σ 1)).app C) ≫ (pre (stdSimplex.δ 0)).app C =
        (inserter.arrow _ _ : coalgebras F ⟶ _) ≫ (ihom Δ[1]).map F ≫
          (pre (stdSimplex.σ 0)).app C ∧
      uncurry (uncurry (μ.app ≫ (ihom Δ[1]).map (inserter.arrow _ _))) =
        (α_ _ _ _).inv ≫ squareIncl ▷ _ ≫ uncurry (μ.comp ≫ (pre (stdSimplex.σ 1)).app C) := by
  have e3 : stdSimplex.{u}.δ (3 : Fin 4) ≫ stdSimplex.{u}.σ (1 : Fin 3) =
      stdSimplex.{u}.σ (1 : Fin 2) ≫ stdSimplex.{u}.δ (2 : Fin 3) := by
    decide
  have e0 : stdSimplex.{u}.δ (0 : Fin 4) ≫ stdSimplex.{u}.σ (1 : Fin 3) =
      stdSimplex.{u}.σ (0 : Fin 2) ≫ stdSimplex.{u}.δ (0 : Fin 3) := by
    decide
  have p3 : (pre (stdSimplex.σ (1 : Fin 3))).app C ≫ (pre (stdSimplex.δ (3 : Fin 4))).app C =
      (pre (stdSimplex.δ (2 : Fin 3))).app C ≫ (pre (stdSimplex.σ (1 : Fin 2))).app C := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, e3]
  have p0 : (pre (stdSimplex.σ (1 : Fin 3))).app C ≫ (pre (stdSimplex.δ (0 : Fin 4))).app C =
      (pre (stdSimplex.δ (0 : Fin 3))).app C ≫ (pre (stdSimplex.σ (0 : Fin 2))).app C := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, e0]
  refine ⟨?_, ?_, ?_⟩
  · rw [Category.assoc, p3, ← Category.assoc, μ.comp_δ₂]
    rfl
  · rw [Category.assoc, p0, ← Category.assoc, μ.comp_δ₀]
    exact Category.assoc _ _ _
  · rw [μ.app_comp, uncurry_pre_app, ← comp_whiskerRight_assoc, squareIncl_σ_one]

end SSet.Endofunctor.CoalgebraSanity
end
end
