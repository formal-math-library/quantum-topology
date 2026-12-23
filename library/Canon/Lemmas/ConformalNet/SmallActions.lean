import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.VonNeumann.TypeI

/-!
# The actions of small algebras on their standard forms

The left and the right action of a factor on a standard form commute only with the scalars.

## Main results

* `ConformalNet.SmallNets.exists_eq_smul_one_of_commute_actions`: the commutant of both actions.
-/

noncomputable section

namespace ConformalNet.SmallNets

open VonNeumannAlgebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- An operator that commutes with both actions of a factor on a standard form is a scalar. -/
theorem exists_eq_smul_one_of_commute_actions (S : StandardForm M) (hM : M.IsFactorB)
    {z : S.space →L[ℂ] S.space} (hl : ∀ x, S.rep x * z = z * S.rep x)
    (hr : ∀ y, (S.right y).unop * z = z * (S.right y).unop) :
    ∃ c : ℂ, z = c • (1 : S.space →L[ℂ] S.space) := by
  obtain ⟨x, rfl⟩ := S.mem_range_rep z (Set.mem_centralizer_iff.2 fun g hg => by
    obtain ⟨y, rfl⟩ := (S.mem_commutant g).1 hg
    exact hr y)
  obtain ⟨c, hc⟩ := hM x.1 x.2 (mem_commutant_iff.2 fun g hg => congrArg Subtype.val
    (S.rep_injective (by rw [map_mul, map_mul]; exact hl ⟨g, hg⟩) : ⟨g, hg⟩ * x = x * ⟨g, hg⟩))
  refine ⟨c, ?_⟩
  rw [show x = c • (1 : M.toStarSubalgebra) from Subtype.ext hc, map_smul, map_one]

/-- The image of a nonscalar element is not a scalar. -/
theorem rep_ne_smul_one (S : StandardForm M) {x : M.toStarSubalgebra}
    (hx : ∀ c : ℂ, x.1 ≠ c • (1 : H →L[ℂ] H)) (c : ℂ) :
    S.rep x ≠ c • (1 : S.space →L[ℂ] S.space) := fun h => hx c <| congrArg Subtype.val
  (S.rep_injective (h.trans (by rw [map_smul, map_one])) : x = c • (1 : M.toStarSubalgebra))

/-- The corner projection of `ℂ²` is not a scalar. -/
theorem first_ne_smul_one (c : ℂ) :
    Plane.first ≠ c • (1 : Plane.Space →L[ℂ] Plane.Space) := fun h => by
  have h0 := congrFun (congrFun (congrArg Plane.mat h) 0) 0
  have h1 := congrFun (congrFun (congrArg Plane.mat h) 1) 1
  simp [Plane.first, Plane.mat_smul] at h0 h1
  rw [← h1] at h0
  exact one_ne_zero h0

end ConformalNet.SmallNets

end
