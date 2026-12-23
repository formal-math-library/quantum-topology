/-
Surgery presentations of bottom-top tangles: existence and uniqueness.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Exists
import Canon.Lemmas.StatementNotions.Tubes.Unique

/-!
# Surgery presentations exist and determine the tangle

Every bottom-top tangle in a homology cube is, up to the margins of its tubes, got by surgery on a
framed tangle in the cube, and isotopic framed tangles present one tangle.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.exists_isSurgeryPresentation`
* `FiniteTypeFoundations.IsSurgeryPresentation.exists_homeomorph`
-/

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- **Every bottom-top tangle in a homology cube has a surgery presentation**, whose link has an
invertible linking matrix, after a change of the margins of its tubes that keeps the cobordism of
squares and the cobordisms presented. -/
theorem BottomTopTangle.exists_isSurgeryPresentation (B : BottomTopTangle g f)
    (hB : B.toCobordism.IsHomologyCube) :
    ∃ B' : BottomTopTangle g f, B'.toCobordism = B.toCobordism ∧
      (∀ M, B.Presents M → B'.Presents M) ∧
      ∃ (k : ℕ) (T : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ),
        IsSurgeryPresentation T B' ∧ IsCircleLinkingMatrix T Lk ∧ IsUnit Lk.det := by
  obtain ⟨B', hc, hP, k, T, Lk, hT, hLk, -, hdet⟩ := exists_unimodular_straightPresentation B hB
  exact ⟨B', hc, hP, k, T, Lk, ⟨hc ▸ hB, hT.isSurgeryPresentation⟩, hLk, hdet⟩

/-- **A surgery presentation determines the tangle**: what isotopic framed tangles present is
homeomorphic, with the parametrisation of the boundary and the tubes of the components. -/
theorem IsSurgeryPresentation.exists_homeomorph {T T' : FramedTangleB (g + f) k}
    {B B' : BottomTopTangle g f} (hT : T.FreeEndIsotopic T') (h : IsSurgeryPresentation T B)
    (h' : IsSurgeryPresentation T' B') :
    ∃ F : B.carrier ≃ₜ B'.carrier, (∀ q, F (B.param q) = B'.param q) ∧
      ∀ a p, ‖(p.2 : ℂ)‖ ≤ 1 → F (B.tube a p) = B'.tube a p :=
  StatementNotions.Tubes.exists_homeomorph_of_isSurgeryOn hT h.2 h'.2

end FiniteTypeFoundations

end
