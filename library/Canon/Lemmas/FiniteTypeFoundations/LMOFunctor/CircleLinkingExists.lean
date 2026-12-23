/-
Every framed tangle has a linking matrix of its circles.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedPresentation

/-!
# The linking matrix of the circles exists

Small pushes along the framing leave the linking numbers of the closed components of a framed
tangle constant, so that their linking matrix exists.

## Main results

* `FiniteTypeFoundations.exists_isCircleLinkingMatrix`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace FiniteTypeFoundations

open GaussLinking

/-- **The closed components of a framed tangle have a linking matrix.** -/
theorem exists_isCircleLinkingMatrix {a k : ℕ} (T : FramedTangleB a k) :
    ∃ M, IsCircleLinkingMatrix T M := by
  have key : ∀ i j, ∃ m : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      round (gaussLinking 1 (T.circle i)
        (fun t => T.circle j t + ε • T.circleFrame j t) / (4 * Real.pi)) = m := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨round (T.selfLinking i), (T.eventually_pushOffLinking_eq i).mono fun ε e => by
        rw [← e]; rfl⟩
    · exact ⟨_, (eventually_gaussLinking_push_eq T hij).mono fun ε e => by rw [e]⟩
  choose M hM using key
  obtain ⟨e, he, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun i => eventually_all.2 (hM i))
  exact ⟨M, e, he, fun ε hε i j => by rw [curveLinkingNumber_eq]; exact (hsub hε i j).symm⟩

end FiniteTypeFoundations

end
