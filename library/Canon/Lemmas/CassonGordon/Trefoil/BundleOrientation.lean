/-
The orientation of the torus bundle.
-/
import Canon.Lemmas.CassonGordon.Trefoil.FlatQuotients
import Canon.Lemmas.Manifold.FlatTorusMatrix
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.OpenGluing

/-!
# The orientation of the torus bundle

The action on the 3-torus preserves the standard orientation, which therefore descends.

## Main results

* `Knot.CassonGordon.Hex.preservesAt_deck₃`.
* `Knot.CassonGordon.Hex.exists_orientation_bundle`.
-/

open scoped Manifold ContDiff Matrix
open Function
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj latticeMap matrixMap addDiffeo matrixDiffeo)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The matrix of the turn of the fibre. -/
def turnFibre : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![0, -1, 0; 1, -1, 0; 0, 0, 1], by decide⟩

theorem matrixMap_turnFibre (p : FlatTorus 3) :
    matrixMap turnFibre.1 p = join₃ (turn (fibre (d := 1) p)) (p 2) := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective p
  rw [fibre_proj₃, turn_proj, Manifold.FlatTorus.matrixMap_proj]
  funext i
  fin_cases i <;>
    simp [join₃, pick, proj, Manifold.FlatTorus.latticeMap_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, turnFibre, turnMatrix]

theorem preservesAt_deck₃ (g : Deck) (p : FlatTorus 3) :
    (Manifold.FlatTorus.orientation 3).PreservesAt (Manifold.FlatTorus.orientation 3)
      (deck₃ g) p := by
  have h : ∀ k : ℕ, ∀ p : FlatTorus 3,
      (Manifold.FlatTorus.orientation 3).PreservesAt (Manifold.FlatTorus.orientation 3)
        (matrixMap turnFibre.1)^[k] p ∧
      MDifferentiableAt (𝓡 3) (𝓡 3) (matrixMap turnFibre.1)^[k] p ∧
      (matrixMap turnFibre.1)^[k] p = join₃ (turn^[k] (fibre (d := 1) p)) (p 2) := fun k => by
    induction k with
    | zero => exact fun p => ⟨Manifold.Orientation.preservesAt_id _ p, mdifferentiableAt_id,
        by simp⟩
    | succ k ih =>
      intro p
      refine ⟨?_, ?_, ?_⟩
      · rw [iterate_succ']
        exact (Manifold.FlatTorus.preserves_matrixDiffeo turnFibre _).comp (ih p).1
          ((matrixDiffeo turnFibre).mdifferentiable (by simp) _) (ih p).2.1
      · rw [iterate_succ']
        exact MDifferentiableAt.comp (g := matrixMap turnFibre.1) p
          ((matrixDiffeo turnFibre).mdifferentiable (by simp) _) (ih p).2.1
      · rw [iterate_succ_apply', (ih p).2.2, matrixMap_turnFibre, fibre_join₃, join₃_time,
          iterate_succ_apply']
  have he : deck₃ g = addDiffeo (join₃ (g.1.val • cusp) ((g.2.val : ℝ) / 3 : ℝ)) ∘
      (matrixMap turnFibre.1)^[g.2.val] := by
    funext q
    rw [comp_apply, Manifold.FlatTorus.addDiffeo_apply, (h _ q).2.2, deck₃, deck]
    funext i
    fin_cases i
    · exact add_comm _ _
    · exact add_comm _ _
    · exact add_comm _ _
  rw [he]
  exact (Manifold.FlatTorus.preserves_addDiffeo _ _).comp (h _ p).1
    ((addDiffeo _).mdifferentiable (by simp) _) (h _ p).2.1

/-- **The orientation of the bundle**: descended from the standard one of the 3-torus. -/
theorem exists_orientation_bundle : ∃ oN : Manifold.Orientation (𝓡 3) Bundle,
    (Manifold.FlatTorus.orientation 3).Preserves oN toBundle := by
  refine (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
    isLocalDiffeomorph_toBundle Quotient.mk_surjective ?_).exists
  intro p p' e
  obtain ⟨g, hg⟩ := toBundle_eq_iff.1 e.symm
  exact ⟨deck₃ g, hg, Filter.Eventually.of_forall fun z => toBundle_eq_iff.2 ⟨g, rfl⟩,
    (contMDiff_deck₃ g).mdifferentiableAt (by simp), preservesAt_deck₃ g p⟩

end Knot.CassonGordon.Hex

end
