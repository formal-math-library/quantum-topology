/-
Orientations of the two actions of the group of order nine on the four-torus.
-/
import Canon.Lemmas.CassonGordon.Trefoil.FlatQuotients
import Canon.Lemmas.Manifold.FlatTorusMatrix

/-!
# The actions on the four-torus and the orientation

The action by turns of both pairs and the action by the translations `(j/3, 0, i/3, j/3)` both
preserve the standard orientation of the four-torus.

## Main definitions

* `Knot.CassonGordon.Hex.turnPair`: the matrix of the turn of both pairs.
* `Knot.CassonGordon.Hex.capAct`: the action by translations.

## Main results

* `Knot.CassonGordon.Hex.preservesAt_deck₄`, `Knot.CassonGordon.Hex.preservesAt_capAct`.
-/

open scoped Manifold ContDiff Matrix
open Function
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj latticeMap matrixMap addDiffeo matrixDiffeo)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The matrix of the turn of both pairs. -/
def turnPair : Matrix.SpecialLinearGroup (Fin 4) ℤ :=
  ⟨!![0, -1, 0, 0; 1, -1, 0, 0; 0, 0, 0, -1; 0, 0, 1, -1], by decide⟩

theorem matrixMap_turnPair (p : FlatTorus 4) :
    matrixMap turnPair.1 p = join₄ (turn (fibre (d := 2) p)) (turn (base p)) := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective p
  rw [fibre_proj₄, base_proj, turn_proj, turn_proj, Manifold.FlatTorus.matrixMap_proj]
  funext i
  fin_cases i <;>
    simp [join₄, pick, proj, Manifold.FlatTorus.latticeMap_apply, Fin.sum_univ_four,
      Fin.sum_univ_two, turnPair, turnMatrix]

theorem matrixMap_turnPair_iterate (k : ℕ) (p : FlatTorus 4) :
    (matrixMap turnPair.1)^[k] p =
      join₄ (turn^[k] (fibre (d := 2) p)) (turn^[k] (base p)) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [iterate_succ_apply', ih, matrixMap_turnPair, fibre_join₄, base_join₄]

theorem deck₄_eq (g : Deck) :
    deck₄ g = addDiffeo (join₄ (g.1.val • cusp) 0) ∘ (matrixMap turnPair.1)^[g.2.val] := by
  funext p
  rw [comp_apply, Manifold.FlatTorus.addDiffeo_apply, matrixMap_turnPair_iterate, deck₄, deck, deck,
    add_comm _ (g.1.val • cusp), show ((0 : ZMod 3), g.2).1.val • cusp = 0 from zero_nsmul _,
    add_zero]
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact (zero_add _).symm
  · exact (zero_add _).symm

theorem preservesAt_deck₄ (g : Deck) (p : FlatTorus 4) :
    (Manifold.FlatTorus.orientation 4).PreservesAt (Manifold.FlatTorus.orientation 4)
      (deck₄ g) p := by
  have h : ∀ k : ℕ, ∀ p : FlatTorus 4,
      (Manifold.FlatTorus.orientation 4).PreservesAt (Manifold.FlatTorus.orientation 4)
        (matrixMap turnPair.1)^[k] p ∧
      MDifferentiableAt (𝓡 4) (𝓡 4) (matrixMap turnPair.1)^[k] p := fun k => by
    induction k with
    | zero => exact fun p => ⟨Manifold.Orientation.preservesAt_id _ p, mdifferentiableAt_id⟩
    | succ k ih =>
      intro p
      rw [iterate_succ']
      have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (matrixMap turnPair.1)
          ((matrixMap turnPair.1)^[k] p) :=
        (matrixDiffeo turnPair).mdifferentiable (by simp) _
      exact ⟨(Manifold.FlatTorus.preserves_matrixDiffeo turnPair _).comp (ih p).1 hd (ih p).2,
        hd.comp p (ih p).2⟩
  rw [deck₄_eq]
  exact (Manifold.FlatTorus.preserves_addDiffeo _ _).comp (h _ p).1
    ((addDiffeo _).mdifferentiable (by simp) _) (h _ p).2

/-! ### The translations -/

/-- The vector of the translation of an element. -/
def capVector (g : Deck) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(g.2.val : ℝ) / 3, 0, (g.1.val : ℝ) / 3, (g.2.val : ℝ) / 3]

/-- **The action by translations.** -/
def capAct (g : Deck) (p : FlatTorus 4) : FlatTorus 4 := addDiffeo (proj (capVector g)) p

theorem capAct_zero (p : FlatTorus 4) : capAct 0 p = p := by
  have h : capVector 0 = 0 := by
    ext i
    fin_cases i <;> simp [capVector]
  rw [capAct, h, Manifold.FlatTorus.proj_zero, Manifold.FlatTorus.addDiffeo_apply, zero_add]

theorem capAct_capAct (g h : Deck) (p : FlatTorus 4) :
    capAct g (capAct h p) = capAct (g + h) p := by
  simp only [capAct, Manifold.FlatTorus.addDiffeo_apply, ← add_assoc,
    ← Manifold.FlatTorus.proj_add]
  congr 1
  rw [Manifold.FlatTorus.proj_eq_proj_iff]
  have key : ∀ a b : ZMod 3, ∃ n : ℤ,
      ((a + b).val : ℝ) / 3 - ((a.val : ℝ) / 3 + (b.val : ℝ) / 3) = n := fun a b => by
    refine ⟨-(((a.val + b.val) / 3 : ℕ) : ℤ), ?_⟩
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.mod_add_div (a.val + b.val) 3)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    rw [ZMod.val_add, Int.cast_neg, Int.cast_natCast]
    linarith
  intro i
  fin_cases i
  · simpa [capVector] using key g.2 h.2
  · exact ⟨0, by simp [capVector]⟩
  · simpa [capVector] using key g.1 h.1
  · simpa [capVector] using key g.2 h.2

theorem contMDiff_capAct (g : Deck) : ContMDiff (𝓡 4) (𝓡 4) ∞ (capAct g) :=
  (addDiffeo _).contMDiff

theorem preservesAt_capAct (g : Deck) (p : FlatTorus 4) :
    (Manifold.FlatTorus.orientation 4).PreservesAt (Manifold.FlatTorus.orientation 4)
      (capAct g) p :=
  Manifold.FlatTorus.preserves_addDiffeo _ p

end Knot.CassonGordon.Hex

end
