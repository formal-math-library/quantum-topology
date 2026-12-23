/-
The dual twist from the twist.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Curves
import Canon.Lemmas.BorderedFloer.LoopExchange.Diagram

/-!
# The dual twist from the twist

Exchanging the axes conjugates the twist along one axis into the twist along the other and
dualises the type D invariant, so the behaviour of the invariant under one twist gives that under
the other.

## Main results

* `BorderedFloer.LoopExchange.isHomotopyEquivalent_twistDual_of_twist`: the reduction.
-/

noncomputable section

namespace BorderedFloer.LoopExchange

open CurveTwist CurveClassification

/-- The dual of the dual is the structure. -/
theorem isHomotopyEquivalent_dual_dual {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) :
    (dual (dual N)).IsHomotopyEquivalent N := by
  refine CurveUniqueness.isHomotopyEquivalent_of_renaming (Equiv.refl _) (fun x => ?_)
    fun x y => ?_
  · show N.idem x = N.idem x + 1 + 1
    generalize N.idem x = i
    revert i
    decide
  · have key : dualMatrix (dualMatrix N.δ) = N.δ := by
      refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        rw [block_dualMatrix, block_dualMatrix, Matrix.transpose_transpose] <;> rfl
    exact (congrFun (congrFun key x) y).symm

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M}

/-- **If the twist of the torus twists `CFD`, the other twist twists it dually.** -/
theorem isHomotopyEquivalent_twistDual_of_twist
    (htwist : ∀ (φ : ℝ × ℝ → M) (T : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsCFD bd φ N →
          IsCFD bd (φ ∘ T.symm) N' → N'.IsHomotopyEquivalent (twist N))
    {φ : ℝ × ℝ → M} {T : ℝ × ℝ ≃ₜ ℝ × ℝ} (hT : IsTorusChange T)
    (hTlat : ∀ p, T (latticePoint p) = latticePoint (p.1 - p.2, p.2)) {n n' : ℕ}
    {N : TypeD (Fin n)} {N' : TypeD (Fin n')} (hN : IsCFD bd φ N)
    (hN' : IsCFD bd (φ ∘ T.symm) N') : N'.IsHomotopyEquivalent (twistDual N) := by
  let swap : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.prodComm ℝ ℝ
  let U := (swap.trans T).trans swap
  have hswap : ∀ x, swap x = x.swap := fun _ => rfl
  have hU : IsTorusChange U := by
    obtain ⟨h0, a, b, c, d, hdet, h⟩ := hT
    refine ⟨?_, d, c, b, a, by linear_combination hdet, fun x i j => ?_⟩
    · simp [U, hswap, h0]
    · have hx : (x + latticePoint (i, j)).swap = x.swap + latticePoint (j, i) := by
        simp [latticePoint]
      simp only [U, Homeomorph.trans_apply, hswap, hx, h]
      simp [latticePoint, add_comm]
  have hUlat : ∀ p, U (latticePoint p) = latticePoint (p.1, p.2 - p.1) := fun p => by
    have hp : (latticePoint p).swap = latticePoint p.swap := rfl
    simp only [U, Homeomorph.trans_apply, hswap, hp, hTlat]
    rfl
  have hcomp : (φ ∘ Prod.swap) ∘ U.symm = (φ ∘ T.symm) ∘ Prod.swap := by
    funext x
    simp [U, swap]
  have key := htwist (φ ∘ Prod.swap) U hU hUlat n n' _ _ (isCFD_comp_swap hN)
    (hcomp ▸ isCFD_comp_swap hN')
  exact CurveExistence.isHomotopyEquivalent_trans
    (CurveExistence.isHomotopyEquivalent_symm (isHomotopyEquivalent_dual_dual N'))
    (isHomotopyEquivalent_dual key)

end BorderedFloer.LoopExchange
