/-
The algebra of solutions of a linear equation in a family.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Linear

/-!
# Solutions of a linear equation in a family

If the cokernel coordinates of `c` vanish, the solutions of `D u = c` over the algebras above `B`
form an affine space on the kernel of `D`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

namespace LinearSolver

variable {k : Type u} [Field k] {U V : Type u} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] {D : U →ₗ[k] V} {n h : ℕ}

/-- The universal solution over a family. -/
theorem exists_universal_solution (S : LinearSolver D n h) (B : CommAlgCat.{u} k)
    (c : B ⊗[k] V) (hc : ∀ i, coord (S.cokerCoord i) c = 0) :
    ∃ (B' : CommAlgCat.{u} k) (q : B ⟶ B') (y : Fin n → B') (u : B' ⊗[k] U),
      IsFreeExtension q y ∧ q.hom.toRingHom.FinitePresentation ∧
      D.lTensor B' u = tensorMap V q c ∧
      ∀ (C : CommAlgCat.{u} k) (f : B ⟶ C) (w : C ⊗[k] U), D.lTensor C w = tensorMap V f c →
        ∃! g : B' ⟶ C, q ≫ g = f ∧ tensorMap U g u = w := by
  obtain ⟨B', q, y, hfree, hfp⟩ := exists_isFreeExtension B n
  refine ⟨B', q, y, S.solution (tensorMap V q c) y, hfree, hfp,
    S.map_solution _ (fun i ↦ by rw [coord_tensorMap, hc, map_zero]) y, fun C f w hw ↦ ?_⟩
  obtain ⟨g, ⟨hgq, hgy⟩, huniq⟩ := hfree C f (fun i ↦ coord (S.kerCoord i) w)
  refine ⟨g, ⟨hgq, ?_⟩, fun g' hg' ↦ huniq g' ⟨hg'.1, fun i ↦ ?_⟩⟩
  · rw [S.tensorMap_solution, ← tensorMap_comp, hgq, funext hgy, ← S.eq_solution hw]
  · simp only [← hg'.2, coord_tensorMap, S.coord_solution]

end LinearSolver

end BunUnipotent
