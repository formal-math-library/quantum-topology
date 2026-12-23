/-
The components and parallels of a conjugated tube.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.DehnSurgery.ConjugateTube

/-!
# Components and parallels of conjugated tubes
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The tube conjugated on some components has the same components and the same parallels. -/
theorem corePair_conjOn (T : Tube L) (c : Fin n → Bool) (i : Fin n) :
    (T.conjOn c).corePair i = T.corePair i := by
  refine Link.ext fun j t => ?_
  have h := discConjIf_ofReal (c i) t ((j : ℕ) : ℝ)
  rw [Complex.ofReal_natCast] at h
  show T i (discConjIf (c i) (t, ((j : ℕ) : ℂ))) = T i (t, ((j : ℕ) : ℂ))
  rw [h]

end Knot.Tube
