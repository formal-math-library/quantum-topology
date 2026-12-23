import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Faces
import Canon.Lemmas.Bordism.Higher.IntervalNotKan
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Points on two faces of an extended simplex

Points of two faces with the same image in the simplex are the same or come from one point of a
simplex that maps into both faces with the same composite.

## Main results

* `CobordismSingularities.Extend.exists_common_preimage`.
-/

open CategoryTheory Simplicial HigherBord

namespace CobordismSingularities.Extend

/-- **Points with one image in two faces** are equal in one face, or come from a common simplex. -/
theorem exists_common_preimage {l : ℕ} {a b : Fin (l + 2)} {x x' : ExtSimplex l}
    (h : ExtSimplex.map (Fin.succAbove a) x = ExtSimplex.map (Fin.succAbove b) x') :
    a = b ∧ x = x' ∨ ∃ (r : ℕ) (f g : ⦋r⦌ ⟶ ⦋l⦌) (y : ExtSimplex r),
      f ≫ SimplexCategory.δ a = g ≫ SimplexCategory.δ b ∧
      ExtSimplex.map f.toOrderHom y = x ∧ ExtSimplex.map g.toOrderHom y = x' := by
  by_cases hab : a = b
  · subst hab
    refine Or.inl ⟨rfl, Subtype.ext (funext fun v => ?_)⟩
    rw [← (map_succAbove_apply a x).2 v, h, (map_succAbove_apply a x').2]
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
  have hx : x.1 b' = 0 := by
    rw [← (map_succAbove_apply a x).2 b', h, hb', (map_succAbove_apply b x').1]
  cases l with
  | zero =>
    have := x.2
    rw [Fin.sum_univ_one] at this
    rw [Fin.fin_one_eq_zero b', this] at hx
    exact absurd hx one_ne_zero
  | succ l =>
    obtain ⟨y, hy⟩ := ExtSimplex.exists_map_succAbove b' x hx
    have hne : ∀ v, a.succAbove (b'.succAbove v) ≠ b := fun v he =>
      Fin.succAbove_ne b' v (Fin.succAbove_right_injective (he.trans hb'.symm))
    choose g hg using fun v => Fin.exists_succAbove_eq (hne v)
    have hmono : Monotone g := fun v w hvw => by
      rw [← (Fin.strictMono_succAbove b).le_iff_le, hg, hg]
      exact (Fin.strictMono_succAbove a).monotone ((Fin.strictMono_succAbove b').monotone hvw)
    refine Or.inr ⟨l, SimplexCategory.δ b', SimplexCategory.Hom.mk ⟨g, hmono⟩, y, ?_, hy, ?_⟩
    · ext v : 3
      exact (hg v).symm
    · refine Subtype.ext (funext fun v => ?_)
      rw [← (map_succAbove_apply b x').2 v, ← h, ← hy, ← ExtSimplex.map_comp,
        ← (map_succAbove_apply b _).2 v, ← ExtSimplex.map_comp]
      exact congrArg (fun f => (ExtSimplex.map f y).1 (b.succAbove v)) (funext hg)

end CobordismSingularities.Extend
