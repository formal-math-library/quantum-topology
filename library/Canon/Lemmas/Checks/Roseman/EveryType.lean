/-
Every type of Roseman move occurs.
-/
import Canon.Lemmas.Checks.Roseman.BranchThroughSheet
import Canon.Lemmas.Checks.Roseman.DoubleSaddle
import Canon.Lemmas.Checks.Roseman.Tetrahedral
import Canon.Lemmas.Checks.Roseman.TriplePair
import Canon.Lemmas.SurfaceKnot.TwoSpheres

/-!
# Every Roseman move occurs

## Main results

* `Checks.Roseman.exists_isRosemanMove`: every type of move is a move of surface-knots made of
  spheres.
-/

noncomputable section

open scoped Manifold ContDiff
open Set SurfaceKnot TwoSpheres

namespace Checks.Roseman

/-- **The double bubble occurs**: a sphere slides into another one. -/
theorem isRosemanMove_doubleBubble :
    ∃ K K' : SurfaceKnot Two, IsRosemanMove .doubleBubble K K' := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = -(3 / 2) := ⟨_, rfl⟩
  have hm : ∀ s, (pair z).moved (shear s) = pair (z + s) := fun s =>
    eq_pair rfl (shear_comp_pair s z)
  refine ⟨pair z, (pair z).moved (shear 1), shear, contDiff_shear contDiff_id, shear_zero,
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, rfl⟩, fun s hs hne => ?_, 0, ?_,
    fun y hy => ?_⟩
  · rw [hm]
    exact hasGenericProjection_pair (by linarith [hs.2]) fun e => hne (by linarith)
  · rw [funext hm]
    exact exists_contact (f := fun s => s) contDiff_id (by rw [hz]; norm_num) (by simp)
  · rw [hm]
    exact isGenericOver_pair (by rw [hz]; norm_num) (.inr hy)

/-- **Every Roseman move occurs.** -/
theorem exists_isRosemanMove (T : RosemanMoveType) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : IsManifold (𝓡 2) ∞ M) (_ : CompactSpace M) (_ : T2Space M) (K K' : SurfaceKnot M),
      IsRosemanMove T K K' := by
  cases T
  · exact ⟨_, _, _, _, _, _, _, _, isRosemanMove_branchBubble⟩
  · exact ⟨_, _, _, _, _, _, _, _, isRosemanMove_branchSaddle⟩
  · exact ⟨_, _, _, _, _, _, isRosemanMove_doubleBubble⟩
  · exact ⟨_, _, _, _, _, _, isRosemanMove_doubleSaddle⟩
  · exact ⟨_, _, _, _, _, _, isRosemanMove_triplePair⟩
  · exact ⟨_, _, _, _, _, _, isRosemanMove_branchThroughSheet⟩
  · exact ⟨_, _, _, _, _, _, isRosemanMove_tetrahedral⟩

end Checks.Roseman

end
