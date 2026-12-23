/-
The relation `4Tu` between the four surfaces made of a surface in the cylinder.
-/
import Canon.BarNatan.FourTubeRelation
import Canon.Lemmas.BarNatan.DiskCob3l.Forget

/-!
# The relation `4Tu` for surfaces in the cylinder

A surface in the cylinder meets a ball in four discs.  Two of the discs are cut out and replaced by
a tube inside the ball.  The relation `BarNatan.fourTubeRel` between abstract cobordisms holds
between the four surfaces that arise in this way from the pairs of discs `1, 2`, `3, 4`, `1, 3` and
`2, 4`.

## Main results

* `BarNatan.DiskCob3.fourTubeRel_abstract`
-/

open Metric Set Topology

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

/-- **The relation `4Tu` between the surfaces of the picture.**  Let a surface in the cylinder meet
a ball with the coordinates `e` in four discs, the boundaries of the blocks of the standard picture.
The surface with a tube in place of the discs `1` and `2`, plus that with a tube in place of the
discs `3` and `4`, is related by `4Tu` to the surface with a tube in place of the discs `1` and `3`,
plus that with a tube in place of the discs `2` and `4`. -/
theorem fourTubeRel_abstract {k : ℕ} {S S' : Smoothing (circlePoints k)} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism S S' C) {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e)
    (hball : e '' closedBall 0 4 ⊆ interior solidCylinder)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks))
    (h₁₂ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₂) C))
    (h₃₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₃₄) C))
    (h₁₃ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₃) C))
    (h₂₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₂₄) C)) :
    fourTubeRel (Cob3.freeMk (abstract h₁₂) + Cob3.freeMk (abstract h₃₄))
      (Cob3.freeMk (abstract h₁₃) + Cob3.freeMk (abstract h₂₄)) := by
  obtain ⟨D, e₁₂, e₃₄, e₁₃, e₂₄⟩ :=
    exists_abstract_eq_tube_comp hC he hball hdiscs h₁₂ h₃₄ h₁₃ h₂₄
  rw [e₁₂, e₃₄, e₁₃, e₂₄]
  exact AddSubgroup.subset_closure ⟨D, rfl⟩

end BarNatan.DiskCob3
