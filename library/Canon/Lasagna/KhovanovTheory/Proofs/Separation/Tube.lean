/-
The relation of a tube from the saddle relation beside a born annulus.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Saddle
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TubeSign

/-!
# The relation of a tube

A tube joining a new strand of a born annulus with an old strand of its direction can be turned so
that the two change places.  On the cables this is the saddle relation: the sum of the dots on
the two strands after the bare annulus is fixed by each braid of their exchange.

## Main results

* `Lasagna.HasSaddleRelation.tubeRelation`: the relation of a tube.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {F : Type} [Field F]
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {A : Theory.{0} F 2} {T : Knot.Tube L}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The relation of a tube.**  The saddle relation gives it with both coefficients `1`. -/
theorem HasSaddleRelation.tubeRelation (hsad : HasSaddleRelation A T x)
    (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : A.TubeRelation T k x := by
  intro side c hc σ hσ
  obtain ⟨i, c⟩ := c
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨β, E, hβ, hE, -⟩ := A.exists_braid_strandDot (T := T) σ
  refine ⟨1, 1, .inl one_ne_zero, β, E, hβ, hE, ?_⟩
  rw [one_smul, one_smul]
  exact hsad k ⟨0, c⟩ side β E (by rw [hc]; cases side <;> rfl) hE
    (by rw [hβ, hσ, Equiv.swap_comm])

end Lasagna

end
